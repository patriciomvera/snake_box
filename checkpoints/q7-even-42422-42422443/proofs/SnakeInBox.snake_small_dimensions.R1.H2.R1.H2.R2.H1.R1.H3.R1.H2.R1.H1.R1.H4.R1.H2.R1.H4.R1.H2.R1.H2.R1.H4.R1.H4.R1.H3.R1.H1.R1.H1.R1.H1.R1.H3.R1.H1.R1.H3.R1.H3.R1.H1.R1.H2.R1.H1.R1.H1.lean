import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s38707 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3326223) (lf 140747018862606) (lf 90119)) (node (lf 103915460010125) (lf 864793392365174842) (lf 8707908145663846449220) (lf 103915460010125)) (node (lf 1513271053890756686) (lf 109963243782196) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 8255283307) (lf 990895278289027123) (lf 8255283307) (lf 8255283307))) (node (node (lf 9961593105863866925062) (lf 3260747) (lf 120956614574106) (lf 9961593105863866925062)) (node (lf 1515687) (lf 123152819290179) (lf 1515687) (lf 1515687)) (node (lf 6376087579) (lf 1116998268758130752) (lf 6376087579) (lf 6376087579)) (node (lf 1007733) (lf 990868890009567240) (lf 1007733) (lf 1007733))) (node (node (lf 1946378253) (lf 3219847) (lf 130856782774366) (lf 1946378253)) (node (lf 11658900736126696718364) (lf 900818891721572376) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 1144037465621479582) (lf 130849266098184) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 8255135803) (lf 990899676335603720) (lf 8255135803) (lf 8255135803))) (node (node (lf 15235063971) (lf 1135014318951071772) (lf 8707800041680603316260) (lf 15235063971)) (node (lf 1859779) (lf 9297969746852769595420) (lf 1859779) (lf 1859779)) (node (lf 130307766132901) (lf 12013748250) (lf 130307766132901) (lf 130307766132901)) (node (lf 9408965512754617893054) (lf 8117306059743079727116) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1597575) (lf 3227941) (lf 9445471634152094990350) (lf 1597575)) (node (lf 16040452263) (lf 1008911878976176192) (lf 8560289158177139441734) (lf 16040452263)) (node (lf 5704933445) (lf 139651399909502) (lf 5704933445) (lf 5704933445)) (node (lf 1639378441399517284) (lf 1071964475467087940) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 14161240211) (lf 3244381) (lf 140748495257636) (lf 14161240211)) (node (lf 3825639449) (lf 1144039659006836836) (lf 3825639449) (lf 3825639449)) (node (lf 68725987057749) (lf 125357748256868) (lf 68725987057749) (lf 68725987057749)) (node (lf 1859763) (lf 1062927584632881160) (lf 1859763) (lf 1859763))) (node (node (lf 120958896808090) (lf 711652313336627224) (lf 1071941381091835930) (lf 120958896808090)) (node (lf 139100905971885) (lf 109961364242456) (lf 139100905971885) (lf 139100905971885)) (node (lf 70925010313297) (lf 882803942651101196) (lf 70925010313297) (lf 70925010313297)) (node (lf 70926889361469) (lf 1044956066809085960) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 125906229502117) (lf 878307491728326696) (lf 1062957271447273514) (lf 125906229502117)) (node (lf 12027664488512300269574) (lf 1144024266984898588) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 61029808365639) (lf 16577691740) (lf 61029808365639) (lf 61029808365639)) (node (lf 70926889525313) (lf 8117414146134136815628) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 4764803079) (lf 3375413) (lf 8117450176030667472910) (lf 4764803079)) (node (lf 1581225) (lf 125357748478052) (lf 9445732879214366670928) (lf 1581225)) (node (lf 6376054807) (lf 1135017068938100782) (lf 6376054807) (lf 6376054807)) (node (lf 69826572574767) (lf 1071971067906097203) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7895918115861830975622) (lf 3424615) (lf 127555966140476) (lf 7895918115861830975622)) (node (lf 16711622809) (lf 774704908015468568) (lf 16711622809) (lf 16711622809)) (node (lf 139103322218653) (lf 1117015860944175200) (lf 139103322218653) (lf 139103322218653)) (node (lf 16712114357) (lf 84665214124040) (lf 16712114357) (lf 16712114357))) (node (node (lf 86441664369572064459407374) (lf 1026927927625547800) (lf 8191291202118238208026) (lf 86441664369572064459407374)) (node (lf 4228243487) (lf 1035911484695953432) (lf 4228243487) (lf 4228243487)) (node (lf 140752589652176) (lf 1062947927746248716) (lf 140752589652176) (lf 140752589652176)) (node (lf 141304224719037) (lf 7674485122781442850828) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 15503581351) (lf 107215270019136) (lf 1071978764487606314) (lf 15503581351)) (node (lf 114362699792580) (lf 8264925058224903012382) (lf 114362699792580) (lf 114362699792580)) (node (lf 1908841) (lf 990876586591281178) (lf 1908841) (lf 1908841)) (node (lf 141304224555201) (lf 8117504218126684389388) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 106507) (lf 3522881) (lf 8191345238716696985614) (lf 106507)) (node (lf 103916265447589) (lf 1035944475614822484) (lf 8781713156148537688168) (lf 103916265447589)) (node (lf 8120885273) (lf 9371954894725486215220) (lf 8120885273) (lf 8120885273)) (node (lf 62129856946281) (lf 1112518865231642718) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 50029859676187) (lf 3482023) (lf 129755660517446) (lf 50029859676187)) (node (lf 1126004372998078618) (lf 8412471985918548705304) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 69825364418591) (lf 135803645329459) (lf 69825364418591) (lf 69825364418591)) (node (lf 8658034793) (lf 1062939679260966920) (lf 8658034793) (lf 8658034793))) (node (node (lf 6509813785) (lf 109961632899100) (lf 1071946878649974820) (lf 6509813785)) (node (lf 8657575993) (lf 8486258964412544385052) (lf 8657575993) (lf 8657575993)) (node (lf 64328745918501) (lf 891811142040076302) (lf 64328745918501) (lf 64328745918501)) (node (lf 70927023726655) (lf 129751768203276) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 15637749925) (lf 1026927929101942830) (lf 8781541999571487998020) (lf 15637749925)) (node (lf 128657491771530) (lf 7896161319033439420456) (lf 128657491771530) (lf 128657491771530)) (node (lf 128108608659625) (lf 1044925280483172388) (lf 128108608659625) (lf 128108608659625)) (node (lf 3178761) (lf 9445777877827245113356) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 286739) (lf 3162395) (lf 7305604285601620901902) (lf 286739)) (node (lf 1062952877763625100) (lf 954870335869190202) (lf 9445804930211334963268) (lf 1062952877763625100)) (node (lf 5839167571) (lf 109963646435386) (lf 5839167571) (lf 5839167571)) (node (lf 16040960235) (lf 891820483057057843) (lf 16040960235) (lf 16040960235))) (node (node (lf 11745353871) (lf 3211601) (lf 130852219371546) (lf 11745353871)) (node (lf 1466535) (lf 1135030260728823904) (lf 1466535) (lf 1466535)) (node (lf 14832853203) (lf 9372062987713613070400) (lf 14832853203) (lf 14832853203)) (node (lf 111830139851395718072385586) (lf 1071933684510195720) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 51129237069837) (lf 3441021) (lf 130857722298476) (lf 51129237069837)) (node (lf 139101174472891) (lf 7822257240352062128152) (lf 139101174472891) (lf 139101174472891)) (node (lf 53332690051153) (lf 140749501890568) (lf 53332690051153) (lf 53332690051153)) (node (lf 16980598971) (lf 1071964470836232200) (lf 16980598971) (lf 16980598971))) (node (node (lf 55528894308389) (lf 864777999202385950) (lf 8560289139485441769508) (lf 55528894308389)) (node (lf 178127595151426) (lf 837755300114546716) (lf 178127595151426) (lf 178127595151426)) (node (lf 134706081079493) (lf 1466410) (lf 134706081079493) (lf 134706081079493)) (node (lf 70927023841377) (lf 8781388846397831544844) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 1335443) (lf 3408169) (lf 990869989521440782) (lf 1335443)) (node (lf 131403384938639) (lf 1026927930309902400) (lf 8781695123058330501190) (lf 131403384938639)) (node (lf 7852433477) (lf 123156845953120) (lf 7852433477) (lf 7852433477)) (node (lf 139104127639725) (lf 936857586157355078) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 2080563219) (lf 3162463) (lf 13959299114) (lf 2080563219)) (node (lf 8120705081) (lf 1135033563021803622) (lf 8120705081) (lf 8120705081)) (node (lf 12839492374438441861204) (lf 1117019164847833190) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8389599349) (lf 11006148616) (lf 8389599349) (lf 8389599349))) (node (node (lf 1302559) (lf 864774700667502616) (lf 7674728324857902694426) (lf 1302559)) (node (lf 9298023808194401697964) (lf 7896161310237346398232) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 794705) (lf 891789700019830796) (lf 794705) (lf 794705)) (node (lf 114852675792889672658419772) (lf 1044957166320730120) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 8412490009117514285188) (lf 1008913530189774888) (lf 999907975236206634) (lf 8412490009117514285188)) (node (lf 118210990497927) (lf 1008892085954936860) (lf 118210990497927) (lf 118210990497927)) (node (lf 128108608643271) (lf 15839158380) (lf 128108608643271) (lf 128108608643271)) (node (lf 70926620958785) (lf 8191237151226128269324) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 11208351879) (lf 3359031) (lf 8781532962685419290638) (lf 11208351879)) (node (lf 483379) (lf 13422911600) (lf 8781713142954398154832) (lf 483379)) (node (lf 118211661586583) (lf 9371954891426951331886) (lf 118211661586583) (lf 118211661586583)) (node (lf 110620845065368920025317422) (lf 999920069864292403) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1677910025) (lf 3195245) (lf 108864805060676) (lf 1677910025)) (node (lf 33539064422427) (lf 8264843990133075312664) (lf 33539064422427) (lf 33539064422427)) (node (lf 1135030266232520860) (lf 9372063005305799114848) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 16443547861) (lf 936833390257324040) (lf 16443547861) (lf 16443547861))) (node (node (lf 122606218043535) (lf 1116999920173121560) (lf 8191345245313766752282) (lf 122606218043535)) (node (lf 12953575583) (lf 9298275989428408090648) (lf 12953575583) (lf 12953575583)) (node (lf 15772475619) (lf 1153019920293822476) (lf 15772475619) (lf 15772475619)) (node (lf 139104664527069) (lf 8707502790911056789516) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 57727112241161) (lf 125355869429860) (lf 7305793462074738245692) (lf 57727112241161)) (node (lf 127557309112516) (lf 1144024267119116318) (lf 127557309112516) (lf 127557309112516)) (node (lf 66528037642343) (lf 1062947928685772826) (lf 66528037642343) (lf 66528037642343)) (node (lf 9482770506747171569856) (lf 8781587004781436207116) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 1155211) (lf 3227973) (lf 9445723835731228196878) (lf 1155211)) (node (lf 9002857885867424759972) (lf 1144030866671910996) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8120967193) (lf 1144024268998164538) (lf 8120967193) (lf 8120967193)) (node (lf 62129856913489) (lf 1071984262045827123) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 85232590957989897477251082) (lf 3424627) (lf 122059750096976) (lf 85232590957989897477251082)) (node (lf 68723839311931) (lf 837764098891923480) (lf 68723839311931) (lf 68723839311931)) (node (lf 105785658228184424395685918) (lf 98415686025224) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 136905641238713) (lf 114354578341896) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 6510092313) (lf 963856091493089308) (lf 8117450188125295378468) (lf 6510092313)) (node (lf 12953559225) (lf 837764099160358940) (lf 12953559225) (lf 12953559225)) (node (lf 107598678076773038304280612) (lf 936826795805245454) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 141304358985967) (lf 693631311247785996) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 32438747488291) (lf 1144021519413788718) (lf 8560226106682844512324) (lf 32438747488291)) (node (lf 5436465167) (lf 9150548923247225389096) (lf 5436465167) (lf 5436465167)) (node (lf 136904835899593) (lf 103358119960618) (lf 136904835899593) (lf 136904835899593)) (node (lf 3293449) (lf 84671925010446) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1106053) (lf 3359007) (lf 738668407033200654) (lf 1106053)) (node (lf 34637770743823) (lf 1026927929907249210) (lf 8707800060372300988486) (lf 34637770743823)) (node (lf 14698586323) (lf 1008911881190768704) (lf 14698586323) (lf 14698586323)) (node (lf 16846282987) (lf 936856486645727300) (lf 16846282987) (lf 16846282987))) (node (node (lf 1712271) (lf 3342673) (lf 107763145932836) (lf 1712271)) (node (lf 2023615) (lf 1144037463741677664) (lf 2023615) (lf 2023615)) (node (lf 16846151899) (lf 1008923977697722454) (lf 16846151899) (lf 16846151899)) (node (lf 2007251) (lf 78068144259080) (lf 2007251) (lf 2007251))) (node (node (lf 6241624093) (lf 3441023) (lf 7674584209669826576410) (lf 6241624093)) (node (lf 139100906021037) (lf 9297996766251510611992) (lf 139100906021037) (lf 139100906021037)) (node (lf 8657838175) (lf 12013633548) (lf 8657838175) (lf 8657838175)) (node (lf 16846250171) (lf 1044943972181000200) (lf 16846250171) (lf 16846250171))) (node (node (lf 1315106070263537698) (lf 1008913529518686238) (lf 882808885621522474) (lf 1315106070263537698)) (node (lf 125908377182341) (lf 8265006121918684200988) (lf 125908377182341) (lf 125908377182341)) (node (lf 9003074085041039229124) (lf 16577495108) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 70927023808577) (lf 936825693676060684) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 11074117765) (lf 3162411) (lf 1152999578522697742) (lf 11074117765)) (node (lf 12953444525) (lf 1116998270033264704) (lf 8191345275000580702288) (lf 12953444525)) (node (lf 120960574963908) (lf 136350985551984) (lf 120960574963908) (lf 120960574963908)) (node (lf 138554371817644) (lf 1071965570347876403) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 10268893331) (lf 3318163) (lf 15838576682) (lf 10268893331)) (node (lf 12953526453) (lf 138547794247792) (lf 12953526453) (lf 12953526453)) (node (lf 12839492374438441811996) (lf 1144052857240010876) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 8389566565) (lf 13288128520) (lf 8389566565) (lf 8389566565))) (node (node (lf 6375596059) (lf 109964250251288) (lf 8707745992987516633114) (lf 6375596059)) (node (lf 9298023808193998979228) (lf 8265105198911463276568) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 141302345490653) (lf 990890333708189708) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304224768237) (lf 1062977062656868360) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 1368103) (lf 107213658914856) (lf 999913472794427434) (lf 1368103)) (node (lf 963880284776317062) (lf 1035913683719208988) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 131407143526599) (lf 15972884590) (lf 131407143526599) (lf 131407143526599)) (node (lf 141304359002361) (lf 9445615748240659480588) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 891803995751956615) (lf 3359035) (lf 8560181040999756775438) (lf 891803995751956615)) (node (lf 1532083) (lf 136352865214584) (lf 8707863122861712195676) (lf 1532083)) (node (lf 1108003719927611542) (lf 837768494254080052) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 131407411994799) (lf 1062970470351863900) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 3825410057) (lf 3342701) (lf 127556503011396) (lf 3825410057)) (node (lf 94905178124558541550665770) (lf 774706007527112728) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 69825498701911) (lf 1117018059967430756) (lf 69825498701911) (lf 69825498701911)) (node (lf 1040503) (lf 1062934181702746120) (lf 1040503) (lf 1040503))) (node (node (lf 999903581552459926) (lf 94568470110236) (lf 8707863086577828479002) (lf 999903581552459926)) (node (lf 17114325179) (lf 7822131141761518780444) (lf 17114325179) (lf 17114325179)) (node (lf 1876069) (lf 9530433550) (lf 1876069) (lf 1876069)) (node (lf 9445872513900345131228) (lf 9395585036) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10920724715757726105608) (lf 13087637616) (lf 9445615774628938547260) (lf 10920724715757726105608)) (node (lf 876611) (lf 6862999535715749363752) (lf 876611) (lf 876611)) (node (lf 62129454227497) (lf 90163376373796) (lf 62129454227497) (lf 62129454227497)) (node (lf 3162371) (lf 8707854071681992327180) (lf 3162371) (lf 3162371)))) (node (node (node (lf 147336437276682) (lf 3162439) (lf 8781695092272004923406) (lf 147336437276682)) (node (lf 466995) (lf 117660831318102) (lf 466995) (lf 466995)) (node (lf 1549304248956256280) (lf 1144024269400817728) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 70926084186193) (lf 9395339272) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 102815008792731) (lf 3252619) (lf 140751448047696) (lf 102815008792731)) (node (lf 35738221977629) (lf 1008900884732313624) (lf 35738221977629) (lf 35738221977629)) (node (lf 123710025162911) (lf 2023432) (lf 123710025162911) (lf 123710025162911)) (node (lf 1153058410315284664) (lf 129749620178952) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1297089473536049176) (lf 1008913529384468508) (lf 7674737337554715590692) (lf 1297089473536049176)) (node (lf 1597507) (lf 94568469889052) (lf 1597507) (lf 1597507)) (node (lf 130307766132963) (lf 1044913185855266830) (lf 130307766132963) (lf 130307766132963)) (node (lf 141304358756543) (lf 8117261023746805940236) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 10994736881380117200906) (lf 963877534721294388) (lf 8191345268403510935620) (lf 10994736881380117200906)) (node (lf 7449862223) (lf 8486529186987256873000) (lf 7449862223) (lf 7449862223)) (node (lf 1117020816129425608) (lf 120952453488682) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3244301) (lf 107761669537806) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1597573) (lf 3277089) (lf 7674584203072756809742) (lf 1597573)) (node (lf 11142328850567594852390) (lf 1144021520219095098) (lf 8560280150977884684358) (lf 11142328850567594852390)) (node (lf 14698569875) (lf 116561655726164) (lf 14698569875) (lf 14698569875)) (node (lf 68727060930661) (lf 1044942877702815812) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1812127763) (lf 3277145) (lf 122056797306916) (lf 1812127763)) (node (lf 9076653869361316282518) (lf 1117018061242564708) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 9224371956933029675162) (lf 1035951073020133472) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056419) (lf 936826793187459080) (lf 2056419) (lf 2056419))) (node (node (lf 121508719730843) (lf 13087637515) (lf 882790193923702810) (lf 121508719730843)) (node (lf 106115557073053) (lf 963880281621315608) (lf 106115557073053) (lf 106115557073053)) (node (lf 8657838175) (lf 693631316415168524) (lf 8657838175) (lf 8657838175)) (node (lf 70926889607277) (lf 999913472794427400) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 99517413531813) (lf 107213927809064) (lf 891820483057057834) (lf 99517413531813)) (node (lf 8412670170696942895236) (lf 1008916278163537948) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9003074083391570215076) (lf 13959618640) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 70926889590897) (lf 1071933684510441484) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 1105927) (lf 3359023) (lf 8560136005003482988558) (lf 1105927)) (node (lf 1581231) (lf 1144021520621748288) (lf 9445723872015111913552) (lf 1581231)) (node (lf 134155184283844) (lf 8265006131814288850990) (lf 134155184283844) (lf 134155184283844)) (node (lf 69826572574827) (lf 999913474472263760) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10671546515) (lf 3424613) (lf 108864268189756) (lf 10671546515)) (node (lf 12953526425) (lf 1135043458626453624) (lf 12953526425) (lf 12953526425)) (node (lf 121510733455517) (lf 9150593983432754987092) (lf 121510733455517) (lf 121510733455517)) (node (lf 7852433461) (lf 15570108424) (lf 7852433461) (lf 7852433461))) (node (node (lf 6375858207) (lf 1008889888743620632) (lf 8117459189826991996954) (lf 6375858207)) (node (lf 4362592287) (lf 9150593950447406153752) (lf 4362592287) (lf 4362592287)) (node (lf 123709958095056) (lf 1044912086343639052) (lf 123709958095056) (lf 123709958095056)) (node (lf 139105067180221) (lf 78074720927756) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 11745435815) (lf 107214062059566) (lf 999920069864292394) (lf 11745435815)) (node (lf 128106595147973) (lf 9298275991627431346204) (lf 128106595147973) (lf 128106595147973)) (node (lf 9076870068535266394278) (lf 846761396367941658) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 141304358969537) (lf 8560181039900245147660) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 145138219294726) (lf 3375425) (lf 8117504219226196017166) (lf 145138219294726)) (node (lf 64325524299813) (lf 963886881576763476) (lf 8781695135152958406748) (lf 64325524299813)) (node (lf 8120885333) (lf 1008916279774150708) (lf 8120885333) (lf 8120885333)) (node (lf 131407344877742) (lf 1153042459476590643) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 12349284502) (lf 3375473) (lf 114362497499206) (lf 12349284502)) (node (lf 855787295844221082) (lf 711652311524687896) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 52232909938719) (lf 1144052852273938544) (lf 52232909938719) (lf 52232909938719)) (node (lf 2089207) (lf 882795691481792520) (lf 2089207) (lf 2089207))) (node (node (lf 2080612377) (lf 837755301926486044) (lf 8781713113267584204826) (lf 2080612377)) (node (lf 9371810785588751483038) (lf 9371657643955939688476) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 59930430971973) (lf 882803942785318926) (lf 59930430971973) (lf 59930430971973)) (node (lf 9335178535360133824700) (lf 114358605185036) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 11342766245) (lf 878300895061114926) (lf 8117459212916736180292) (lf 11342766245)) (node (lf 1925315) (lf 1035937876733116456) (lf 1925315) (lf 1925315)) (node (lf 13282160193960349040680) (lf 1112497970618089508) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3318163) (lf 8707863078881247084556) (lf 3318163) (lf 3318163)))) (node (node (node (lf 774704907278172292) (lf 3342663) (lf 103364428267546) (lf 774704907278172292)) (node (lf 516135) (lf 1026943869671735392) (lf 516135) (lf 516135)) (node (lf 8255152219) (lf 1008911877164236864) (lf 8255152219) (lf 8255152219)) (node (lf 13577380161132323242064) (lf 846753699786227720) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 8043618172539944263818) (lf 3449251) (lf 130856648556636) (lf 8043618172539944263818)) (node (lf 11658630518499585720348) (lf 900815593186639896) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 140202699612319) (lf 114361222430728) (lf 140202699612319) (lf 140202699612319)) (node (lf 8523849851) (lf 990895278289027080) (lf 8523849851) (lf 8523849851))) (node (node (lf 6644080675) (lf 107212853608476) (lf 8781541981979301953572) (lf 6644080675)) (node (lf 811075) (lf 6862999529118679597084) (lf 811075) (lf 811075)) (node (lf 130307497681061) (lf 1152999578522771470) (lf 130307497681061) (lf 130307497681061)) (node (lf 9445881521099734106334) (lf 9445426597056309575692) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 15906218149) (lf 107214464221236) (lf 9445723865418042146884) (lf 15906218149)) (node (lf 1513271053890756686) (lf 9150620980841263448104) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 1117020815994978472) (lf 140746078707754) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3162383) (lf 122055320911886) (lf 3162383) (lf 3162383)))))) (node (node (node (node (node (lf 155655) (lf 3391763) (lf 6051225688587089690638) (lf 155655)) (node (lf 130304812884133) (lf 878307492936286266) (lf 8781695121958818873412) (lf 130304812884133)) (node (lf 184725470445649) (lf 1008905284121002036) (lf 184725470445649) (lf 184725470445649)) (node (lf 7315742763) (lf 990895284127760444) (lf 7315742763) (lf 7315742763))) (node (node (lf 9961593105864873598986) (lf 3293515) (lf 122056126218266) (lf 9961593105864873598986)) (node (lf 1515671) (lf 123158389456992) (lf 1515671) (lf 1515671)) (node (lf 8255135771) (lf 1135012667536048192) (lf 8255135771) (lf 8255135771)) (node (lf 958563) (lf 999876089398525960) (lf 958563) (lf 958563))) (node (node (lf 4093878299) (lf 3375485) (lf 140752387571806) (lf 4093878299)) (node (lf 106115557187765) (lf 8264952076524132401176) (lf 106115557187765) (lf 106115557187765)) (node (lf 1144036915530088606) (lf 130853897093128) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 17114833147) (lf 999906875724562440) (lf 17114833147) (lf 17114833147))) (node (node (lf 1017911383462019235) (lf 1144021518205829148) (lf 8781587017975575740452) (lf 1017911383462019235)) (node (lf 1613893) (lf 7084387479601361141788) (lf 1613893) (lf 1613893)) (node (lf 134705812644037) (lf 16577151002) (lf 134705812644037) (lf 134705812644037)) (node (lf 2105473) (lf 8191093036038052151308) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1204363) (lf 3309861) (lf 846754799298101262) (lf 1204363)) (node (lf 12819226767) (lf 1008911876090257472) (lf 8707863110767084290118) (lf 12819226767)) (node (lf 51132995625029) (lf 1008922876307046484) (lf 51132995625029) (lf 51132995625029)) (node (lf 1639378441600868452) (lf 1071964471440556100) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 945853788618670227) (lf 3277149) (lf 12616957994) (lf 945853788618670227)) (node (lf 8120639541) (lf 1144039662764933220) (lf 8120639541) (lf 8120639541)) (node (lf 53332555767837) (lf 1117018065336205412) (lf 53332555767837) (lf 53332555767837)) (node (lf 1728691) (lf 1071934784021839880) (lf 1728691) (lf 1728691))) (node (node (lf 990895282651873420) (lf 107213927677976) (lf 1153006175592464410) (lf 990895282651873420)) (node (lf 139100905971869) (lf 1117002668952191000) (lf 139100905971869) (lf 139100905971869)) (node (lf 6510321745) (lf 1112496869495832588) (lf 6510321745) (lf 6510321745)) (node (lf 68727329366109) (lf 1062970465587003400) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 125906229436549) (lf 109964250382376) (lf 1071964470836232234) (lf 125906229436549)) (node (lf 12027736546106338197510) (lf 8265105201110486532124) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 108203214782563847118798886) (lf 14899634270) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 70926889394241) (lf 7305793435686459179020) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 1543626759) (lf 3391797) (lf 8191237152325639897102) (lf 1543626759)) (node (lf 105564794618024) (lf 125357748936804) (lf 8707908152260916215888) (lf 105564794618024)) (node (lf 103367511432038389123694614) (lf 1144024268192858158) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 69826438324271) (lf 1071971068510322768) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1253401) (lf 3457383) (lf 129754989428796) (lf 1253401)) (node (lf 9150449853405299277976) (lf 6862891440528599253016) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 139103053717661) (lf 1135030259722092640) (lf 139103053717661) (lf 139103053717661)) (node (lf 16980549861) (lf 846761396367736840) (lf 16980549861) (lf 16980549861))) (node (node (lf 87421577519247) (lf 83572212760600) (lf 8560226083593100328986) (lf 87421577519247)) (node (lf 8523341871) (lf 1116976278525575192) (lf 8523341871) (lf 8523341871)) (node (lf 6913040483) (lf 1071933684510515212) (lf 6913040483) (lf 6913040483)) (node (lf 141304224653533) (lf 8117206980551277395980) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 8486285992611741450374) (lf 13423370412) (lf 1071984262045827114) (lf 8486285992611741450374)) (node (lf 1044949476249747652) (lf 900822190659158046) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 62129454243941) (lf 990890334647713818) (lf 62129454243941) (lf 62129454243941)) (node (lf 141303956119745) (lf 8191291194421656813580) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 122891) (lf 3547567) (lf 8560280120191559106574) (lf 122891)) (node (lf 134702591025317) (lf 116561319690324) (lf 9445804952201567518828) (lf 134702591025317)) (node (lf 8120967253) (lf 8265006138411358617658) (lf 8120967253) (lf 8120967253)) (node (lf 70926084202605) (lf 1071978764487606323) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 50031738740763) (lf 3539313) (lf 130855172161606) (lf 50031738740763)) (node (lf 1548349) (lf 756688307798474776) (lf 1548349) (lf 1548349)) (node (lf 105785658228184424664186958) (lf 135805256138803) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 113643749955258445950943288) (lf 103358119886856) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 6510092319) (lf 109964250284060) (lf 7231970443788607258660) (lf 6510092319)) (node (lf 11806492703664705601592) (lf 756690506821730332) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 59930162274341) (lf 891790799531458574) (lf 59930162274341) (lf 59930162274341)) (node (lf 115457138711704186634747966) (lf 130851279847436) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 128105521160357) (lf 1035935128356700206) (lf 9445624786226239815748) (lf 128105521160357)) (node (lf 5436465223) (lf 8265096200508301541416) (lf 5436465223) (lf 5436465223)) (node (lf 136904835915977) (lf 1044925281490239524) (lf 136904835915977) (lf 136904835915977)) (node (lf 3211529) (lf 8781713105571002810380) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 548883) (lf 3195163) (lf 7674539167076483022862) (lf 548883)) (node (lf 1433647) (lf 963877535123947578) (lf 8117504250012521594950) (lf 1433647)) (node (lf 5704933395) (lf 1008908582655885370) (lf 5704933395) (lf 5704933395)) (node (lf 15906726115) (lf 891820490371940420) (lf 15906726115) (lf 15906726115))) (node (node (lf 783713206178758790) (lf 3244369) (lf 140747824168986) (lf 783713206178758790)) (node (lf 1466519) (lf 1135030264486920288) (lf 1466519) (lf 1466519)) (node (lf 16846135515) (lf 9372081002112122585152) (lf 16846135515) (lf 16846135515)) (node (lf 2023669) (lf 1152998479010824200) (lf 2023669) (lf 2023669))) (node (node (lf 51131384569883) (lf 3539325) (lf 140753327095916) (lf 51131384569883)) (node (lf 103916399665325) (lf 7896044216647034552344) (lf 103916399665325) (lf 103916399665325)) (node (lf 70925010329693) (lf 140746079264776) (lf 70925010329693) (lf 70925010329693)) (node (lf 17114816747) (lf 1153029265336860680) (lf 17114816747) (lf 17114816747))) (node (node (lf 1315079681179164706) (lf 109961767116830) (lf 8781650068370359042084) (lf 1315079681179164706)) (node (lf 125908377215173) (lf 9150422815860589019164) (lf 125908377215173) (lf 125908377215173)) (node (lf 134706081079461) (lf 12617932860) (lf 134706081079461) (lf 134706081079461)) (node (lf 70927023841345) (lf 9445471633052583362572) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 1597587) (lf 3424553) (lf 999877188910399502) (lf 1597587)) (node (lf 131404458745999) (lf 1035935129564659776) (lf 9445777909713082318918) (lf 131404458745999)) (node (lf 121510330785989) (lf 1117015864433901664) (lf 121510330785989) (lf 121510330785989)) (node (lf 139104127590573) (lf 936857582130823238) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5838659603) (lf 3211615) (lf 14764703786) (lf 5838659603)) (node (lf 3825541145) (lf 1144040762276560998) (lf 3825541145) (lf 3825541145)) (node (lf 12839366271999406669852) (lf 136352864600176) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 8121131109) (lf 344072) (lf 8121131109) (lf 8121131109))) (node (node (lf 2080595991) (lf 878307490654584856) (lf 8117450182627737239578) (lf 2080595991)) (node (lf 9298023808194401697948) (lf 8265096191712208519192) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1056865) (lf 1112497969007476748) (lf 1056865) (lf 1056865)) (node (lf 114852675792889672658288700) (lf 1062971565098647560) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8412526037914533249156) (lf 1026913083346157608) (lf 1071965570347876394) (lf 8412526037914533249156)) (node (lf 127007083520135) (lf 9150593952646429409308) (lf 127007083520135) (lf 127007083520135)) (node (lf 131407277777095) (lf 16577822828) (lf 131407277777095) (lf 131407277777095)) (node (lf 70926084087873) (lf 8560172032700990390284) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 13355835527) (lf 3408183) (lf 9445615749340171108366) (lf 13355835527)) (node (lf 417827) (lf 13422690371) (lf 9445795929609149972560) (lf 417827)) (node (lf 122609976533143) (lf 7084387492795500675124) (lf 122609976533143) (lf 122609976533143)) (node (lf 110621361578709332567638062) (lf 999920075568562268) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 3825410057) (lf 3244397) (lf 114362363281476) (lf 3825410057)) (node (lf 67624059232299) (lf 702645112269930520) (lf 67624059232299) (lf 67624059232299)) (node (lf 1135028616763703452) (lf 9372081019704308629600) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 16443547829) (lf 990876586591076360) (lf 16443547829) (lf 16443547829))) (node (node (lf 122608365592719) (lf 1135014318682636312) (lf 8560280126788628873242) (lf 122608365592719)) (node (lf 17114341567) (lf 9372062965723380514840) (lf 17114341567) (lf 17114341567)) (node (lf 15504007331) (lf 1153057303689166860) (lf 15504007331) (lf 15504007331)) (node (lf 139104664527037) (lf 9445372553860781031436) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 31338833158153) (lf 125357413204068) (lf 8117450201319434911804) (lf 31338833158153)) (node (lf 745551) (lf 1008893185466564638) (lf 745551) (lf 745551)) (node (lf 62129454243881) (lf 1071941381091909658) (lf 62129454243881) (lf 62129454243881)) (node (lf 1157564759124213952) (lf 9445669791436188024844) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 1171595) (lf 3260741) (lf 8560289127390813863950) (lf 1171595)) (node (lf 1098981675520925874) (lf 1008923977362178134) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1549291054145634328) (lf 9298167921729048674362) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 70926084202577) (lf 1112519965414375528) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 85232590957988797898440714) (lf 3473779) (lf 127557308317776) (lf 85232590957988797898440714)) (node (lf 33539064504349) (lf 864785696656195608) (lf 33539064504349) (lf 33539064504349)) (node (lf 123710025195735) (lf 417800) (lf 123710025195735) (lf 123710025195735)) (node (lf 141303956185273) (lf 120952453414920) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1297071879068287000) (lf 963877533110681628) (lf 8191237164420267802660) (lf 1297071879068287000)) (node (lf 17248559293) (lf 864785696924631068) (lf 17248559293) (lf 17248559293)) (node (lf 107598382910851810972958756) (lf 990890333842407438) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 141304358985951) (lf 6936669403027247153164) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 10994520702000933650442) (lf 878304193998700596) (lf 8707800059272789360708) (lf 10994520702000933650442)) (node (lf 6375989319) (lf 1008898683024703528) (lf 6375989319) (lf 6375989319)) (node (lf 136904835899561) (lf 135802839924778) (lf 136904835899561) (lf 136904835899561)) (node (lf 3326217) (lf 90169483231246) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1138821) (lf 3178785) (lf 6936714440123032567822) (lf 1138821)) (node (lf 61027123585067) (lf 1035935129162006586) (lf 8781587036667273412678) (lf 61027123585067)) (node (lf 14295916691) (lf 105564659908672) (lf 14295916691) (lf 14295916691)) (node (lf 1126030764565946594) (lf 1112503470323793988) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 1712269) (lf 3424599) (lf 108862657576996) (lf 1712269)) (node (lf 1368215) (lf 1035953271707844708) (lf 1368215) (lf 1368215)) (node (lf 14967070875) (lf 117661166862422) (lf 14967070875) (lf 14967070875)) (node (lf 2007219) (lf 846754799297871880) (lf 2007219) (lf 2007219))) (node (node (lf 51131384569869) (lf 3473791) (lf 8191093043734633545754) (lf 51131384569869)) (node (lf 139100906021021) (lf 8265006119719660945432) (lf 139100906021021) (lf 139100906021021)) (node (lf 794719) (lf 9396215820) (lf 794719) (lf 794719)) (node (lf 16846119099) (lf 1062958370958917640) (lf 16846119099) (lf 16846119099))) (node (node (lf 125905424130211) (lf 107212987826206) (lf 891816085010481194) (lf 125905424130211)) (node (lf 1026937276696404162) (lf 864776897878818844) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 9003074085041039229092) (lf 13289021510) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 70927023743073) (lf 990868890009813004) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 13221601413) (lf 3195179) (lf 7231970431693979353102) (lf 13221601413)) (node (lf 1433773) (lf 1116999922857476160) (lf 8560280156475442823248) (lf 1433773)) (node (lf 134155184283858) (lf 139649520484464) (lf 134155184283858) (lf 134155184283858)) (node (lf 1135037413930598572) (lf 1071965570952183878) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 10671562903) (lf 3514795) (lf 15972810794) (lf 10671562903)) (node (lf 12416622761) (lf 138551552344176) (lf 12416622761) (lf 12416622761)) (node (lf 123709890978005) (lf 8265105231896812109908) (lf 123709890978005) (lf 123709890978005)) (node (lf 8389566549) (lf 13959299080) (lf 8389566549) (lf 8389566549))) (node (node (lf 2080563215) (lf 954870333587488792) (lf 8781532969282489057306) (lf 2080563215)) (node (lf 1564735) (lf 9150548914451132366872) (lf 1564735) (lf 1564735)) (node (lf 141302345490641) (lf 990868891822161932) (lf 141302345490641) (lf 141302345490641)) (node (lf 141304224768221) (lf 1071986461069115400) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 3154452519) (lf 1116999921246863400) (lf 1044949469739221034) (lf 3154452519)) (node (lf 1035937878814244998) (lf 9150620974244193681436) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 131407143526567) (lf 16577839214) (lf 131407143526567) (lf 131407143526567)) (node (lf 141304359002337) (lf 7674737324360576057356) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 22541666164743) (lf 3195197) (lf 8707754993589701623822) (lf 22541666164743)) (node (lf 1466531) (lf 138551888470140) (lf 8781650099156684619868) (lf 1466531)) (node (lf 1108007568553853078) (lf 9150422829054728552500) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 140203773485231) (lf 1071977664975962163) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 12349284502) (lf 3162479) (lf 129755526299716) (lf 12349284502)) (node (lf 94905178124558541550665754) (lf 6862900447727854010392) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332690001951) (lf 1117019159479058534) (lf 53332690001951) (lf 53332690001951)) (node (lf 974951) (lf 1071941381091704840) (lf 974951) (lf 974951))) (node (node (lf 999903581552459918) (lf 107213927710748) (lf 8781650062872800903194) (lf 999903581552459918)) (node (lf 12819226783) (lf 7895918118056491204636) (lf 12819226783) (lf 12819226783)) (node (lf 59930162520133) (lf 806229005224329230) (lf 59930162520133) (lf 59930162520133)) (node (lf 9445872513900345131196) (lf 103363488743436) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10920940896786378440740) (lf 136352529481848) (lf 8117459208518689669180) (lf 10920940896786378440740)) (node (lf 876635) (lf 8265006128515753967656) (lf 876635) (lf 876635)) (node (lf 66527500738601) (lf 882803944261713956) (lf 66527500738601) (lf 66527500738601)) (node (lf 3195139) (lf 8781641047976964751372) (lf 3195139) (lf 3195139)))) (node (node (node (lf 17985282058) (lf 3211591) (lf 9445777878926756741134) (lf 17985282058)) (node (lf 466983) (lf 1117010368419266646) (lf 466983) (lf 466983)) (node (lf 1794139) (lf 8265096213702441074752) (lf 1794139) (lf 1794139)) (node (lf 70926084153425) (lf 693631310173929480) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 102814874558611) (lf 3375481) (lf 122060555403356) (lf 102814874558611)) (node (lf 68723839311925) (lf 94568201453592) (lf 68723839311925) (lf 68723839311925)) (node (lf 140202833862815) (lf 135802839924744) (lf 140202833862815) (lf 140202833862815)) (node (lf 1121531563521933496) (lf 130849266024456) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1297089473536032792) (lf 1026906486276390940) (lf 8117459195324550135844) (lf 1297089473536032792)) (node (lf 565315) (lf 1135001674567352348) (lf 565315) (lf 565315)) (node (lf 128108474425541) (lf 1044933529370951694) (lf 128108474425541) (lf 128108474425541)) (node (lf 140204578824415) (lf 8191048000041778364428) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 90068884532267569981440010) (lf 1008913530995081268) (lf 8560280149878373056580) (lf 90068884532267569981440010)) (node (lf 6375989263) (lf 1026913081534218280) (lf 6375989263) (lf 6375989263)) (node (lf 1117020816129425576) (lf 127550328561706) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3260685) (lf 108861181181966) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1138823) (lf 3326241) (lf 8191093037137563779086) (lf 1138823)) (node (lf 11142328850567594852366) (lf 109964250579008) (lf 8707854103567829532742) (lf 11142328850567594852366)) (node (lf 8043744303020015894674) (lf 123158725492832) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13429788193594314408036) (lf 1112516664463523908) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10109185075051814371347) (lf 3473755) (lf 127554355527716) (lf 10109185075051814371347)) (node (lf 1515577) (lf 1117018065000661092) (lf 1515577) (lf 1515577)) (node (lf 1810525) (lf 123158725001312) (lf 1810525) (lf 1810525)) (node (lf 2056403) (lf 990869989521211400) (lf 2056403) (lf 2056403))) (node (node (lf 121508719730829) (lf 125353654517827) (lf 891797393312661530) (lf 121508719730829)) (node (lf 139101174472877) (lf 1008916277895102488) (lf 139101174472877) (lf 139101174472877)) (node (lf 6510321745) (lf 738667308125552652) (lf 6510321745) (lf 6510321745)) (node (lf 68727732019293) (lf 1044949469739221000) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 125905692598437) (lf 878297596123529256) (lf 936856480001851434) (lf 125905692598437)) (node (lf 1026937276495052932) (lf 109961632677916) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 9003074085041038983332) (lf 16577593424) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 70926889590881) (lf 1152998479011069964) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 1006706695) (lf 3408175) (lf 9445579720543152078862) (lf 1006706695)) (node (lf 12953428137) (lf 116561655914580) (lf 8560289163674697580624) (lf 12953428137)) (node (lf 1761367) (lf 1008916279371497518) (lf 1761367) (lf 1761367)) (node (lf 62129856929839) (lf 1044949469739221043) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 14429642899) (lf 3457381) (lf 114361826410556) (lf 14429642899)) (node (lf 16711688377) (lf 1144050657881211000) (lf 16711688377) (lf 16711688377)) (node (lf 139103053766813) (lf 1008923971792142422) (lf 139103053766813) (lf 139103053766813)) (node (lf 16980582645) (lf 15838576648) (lf 16980582645) (lf 16980582645))) (node (node (lf 52228882915343) (lf 1008889885857701912) (lf 8191246166121964421146) (lf 52228882915343)) (node (lf 8523358271) (lf 9298167903037351002136) (lf 8523358271) (lf 8523358271)) (node (lf 140752589668572) (lf 1044933529236733964) (lf 140752589668572) (lf 140752589668572)) (node (lf 139105067049149) (lf 639588115719241740) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 15503532199) (lf 107214464712756) (lf 1044956066809085994) (lf 15503532199)) (node (lf 128107132035271) (lf 837764099294576670) (lf 128107132035271) (lf 128107132035271)) (node (lf 9076843046387410583718) (lf 891797393312735258) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 141304358772929) (lf 8707754992490189996044) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 1188972293469052934) (lf 3408193) (lf 8191291195521168441358) (lf 1188972293469052934)) (node (lf 93091568025198314593337380) (lf 1008922877850550356) (lf 8781713149551467921500) (lf 93091568025198314593337380)) (node (lf 5839167513) (lf 1135017069340753972) (lf 5839167513) (lf 5839167513)) (node (lf 139654017663150) (lf 1044957166320730163) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 12349284502) (lf 3408241) (lf 120959567364166) (lf 12349284502)) (node (lf 1126004373065261234) (lf 6862945483724127797272) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 69825364451359) (lf 9372081032898448162936) (lf 69825364451359) (lf 69825364451359)) (node (lf 2023655) (lf 891802890870751240) (lf 2023655) (lf 2023655))) (node (node (lf 4362330141) (lf 878304192388087836) (lf 882795691481841700) (lf 4362330141)) (node (lf 1581121) (lf 6862945485923151052828) (lf 1581121) (lf 1581121)) (node (lf 59930430971941) (lf 882783600276701198) (lf 59930430971941) (lf 59930430971941)) (node (lf 9445872510601273245884) (lf 120955675049996) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 128104447402149) (lf 109964250431534) (lf 8191246189211708604484) (lf 128104447402149)) (node (lf 1925339) (lf 109962437984296) (lf 1925339) (lf 1925339)) (node (lf 13282196226605860044840) (lf 936838887815667748) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3326211) (lf 8781650055176219508748) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1171471) (lf 3162443) (lf 107762474844186) (lf 1171471)) (node (lf 93696104730989123072213014) (lf 1026943873429831776) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 6241869851) (lf 9150593972437638709312) (lf 6241869851) (lf 6241869851)) (node (lf 13577380161132323209296) (lf 882782497342062600) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 8043618171440365453450) (lf 3473785) (lf 140752253354076) (lf 8043618171440365453450)) (node (lf 95509714830349899919687708) (lf 8264925054926368129048) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 140202699579551) (lf 122057803939848) (lf 140202699579551) (lf 140202699579551)) (node (lf 8389615707) (lf 1071960072789655560) (lf 8389615707) (lf 8389615707))) (node (node (lf 2886000675) (lf 1116978478823964700) (lf 9445624768634053771300) (lf 2886000675)) (node (lf 1614019) (lf 7084360458003596869660) (lf 1614019) (lf 1614019)) (node (lf 125909316706469) (lf 1153019920428040206) (lf 125909316706469) (lf 125909316706469)) (node (lf 9445881521099734106302) (lf 738667307521572876) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 12684992653) (lf 1116999922052169780) (lf 8560289157077627813956) (lf 12684992653)) (node (lf 184724396580942) (lf 1116985074618597416) (lf 184724396580942) (lf 184724396580942)) (node (lf 1925227) (lf 882808893070671932) (lf 1925227) (lf 1925227)) (node (lf 3211535) (lf 127552879132686) (lf 3211535) (lf 3211535)))))) (node (node (node (node (node (lf 286727) (lf 3490067) (lf 693632410759413774) (lf 286727)) (node (lf 130303739076749) (lf 109963646165050) (lf 9445777908613570691140) (lf 130303739076749)) (node (lf 15101206729) (lf 1135006073687605300) (lf 15101206729) (lf 15101206729)) (node (lf 8255299691) (lf 1044938474622779443) (lf 8255299691) (lf 8255299691))) (node (node (lf 10671480967) (lf 3342667) (lf 127553684439066) (lf 10671480967)) (node (lf 2023609) (lf 1117015862219309152) (lf 2023609) (lf 2023609)) (node (lf 104576584825608357357961242) (lf 1144019866925006912) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 958515) (lf 1044912086343319560) (lf 958515) (lf 958515))) (node (node (lf 6241361947) (lf 3391869) (lf 129757942218856) (lf 6241361947)) (node (lf 106115557187757) (lf 810731503327019032) (lf 106115557187757) (lf 106115557187757)) (node (lf 1843297) (lf 135805658841096) (lf 1843297) (lf 1843297)) (node (lf 16980599019) (lf 1044942872669356040) (lf 16980599019) (lf 16980599019))) (node (node (lf 1351717) (lf 878294296917508126) (lf 8191345250811324891172) (lf 1351717)) (node (lf 1459221260487139394) (lf 900822190524940316) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 134705812644005) (lf 12013830180) (lf 134705812644005) (lf 134705812644005)) (node (lf 70927023841401) (lf 8560027917512914272268) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 1335435) (lf 3326245) (lf 882783596853936142) (lf 1335435)) (node (lf 16040583343) (lf 1008913531800387648) (lf 8781650087062056714310) (lf 16040583343)) (node (lf 6241820741) (lf 1117009267364134996) (lf 6241820741) (lf 6241820741)) (node (lf 139104127639781) (lf 1112519962998456388) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 1237015) (lf 3293533) (lf 13153894442) (lf 1237015)) (node (lf 4362543145) (lf 126456924340326) (lf 4362543145) (lf 4362543145)) (node (lf 68725987057693) (lf 1144039663100477540) (lf 68725987057693) (lf 68725987057693)) (node (lf 9224480056518695862450) (lf 1152999578522468360) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 990895282651873420) (lf 783709902542848024) (lf 7231970438291049119770) (lf 990895282651873420)) (node (lf 139100905906333) (lf 1135017067461705752) (lf 139100905906333) (lf 139100905906333)) (node (lf 8657838173) (lf 891789696731340812) (lf 8657838173) (lf 8657838173)) (node (lf 68726792364093) (lf 1071977664975962120) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 6641602578041397330052) (lf 954870334661230632) (lf 936857579513495594) (lf 6641602578041397330052)) (node (lf 98531217821735768159698950) (lf 9371909845535072895004) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 108203214755541699262988326) (lf 15570722920) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 70926621089889) (lf 7674728317161321299980) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 4764852231) (lf 3424565) (lf 8560172033800502018062) (lf 4764852231)) (node (lf 1466419) (lf 126457260105830) (lf 8781695128555888640080) (lf 1466419)) (node (lf 122609976631495) (lf 1008901981559586862) (lf 122609976631495) (lf 122609976631495)) (node (lf 69826438291503) (lf 1112519963803762768) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1677910025) (lf 3309929) (lf 130854501072956) (lf 1677910025)) (node (lf 1531963) (lf 7084252369413516525592) (lf 1531963) (lf 1531963)) (node (lf 1135030266232520916) (lf 1144037459111051360) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 16980549845) (lf 882790193923571720) (lf 16980549845) (lf 16980549845))) (node (node (lf 105014032031887) (lf 107212585173016) (lf 8781587012478017601562) (lf 105014032031887)) (node (lf 12953575611) (lf 1134990677303492632) (lf 12953575611) (lf 12953575611)) (node (lf 15504023779) (lf 1071955127001006092) (lf 15504023779) (lf 15504023779)) (node (lf 141304224653501) (lf 8190993956846249820172) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1384489) (lf 116561320181844) (lf 1153049056546455594) (lf 1384489)) (node (lf 127556839325892) (lf 8265006123018195828766) (lf 127556839325892) (lf 127556839325892)) (node (lf 66527500755045) (lf 999883785980239898) (lf 66527500755045) (lf 66527500755045)) (node (lf 1157564759124410592) (lf 8560226075896518934540) (lf 1157564759124410592) (lf 1157564759124410592)))) (node (node (node (lf 221195) (lf 3178821) (lf 8707854072781503954958) (lf 221195)) (node (lf 134702859460773) (lf 1117009268907638868) (lf 134702859460773) (lf 134702859460773)) (node (lf 6510256153) (lf 1008916280176803898) (lf 6510256153) (lf 6510256153)) (node (lf 62129856946257) (lf 1112519964743286878) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 85231410240267290920763402) (lf 3359091) (lf 140750776959046) (lf 85231410240267290920763402)) (node (lf 35738222026805) (lf 9150341748868272947224) (lf 35738222026805) (lf 35738222026805)) (node (lf 105784551419033653416149022) (lf 135805658841139) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 141303956283625) (lf 107756703268872) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 4362313753) (lf 954848892238331932) (lf 7305793448880598712356) (lf 4362313753)) (node (lf 12953575613) (lf 9150341751067296202780) (lf 12953575613) (lf 12953575613)) (node (lf 64328208785445) (lf 1112497969141694478) (lf 64328208785445) (lf 64328208785445)) (node (lf 115457138711704186634616894) (lf 140746884644876) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 15637881001) (lf 107214061568046) (lf 8117504248913009967172) (lf 15637881001)) (node (lf 6376005711) (lf 9150539916047970631720) (lf 6376005711) (lf 6376005711)) (node (lf 136904835915945) (lf 1112518861339328548) (lf 136904835915945) (lf 136904835915945)) (node (lf 3227913) (lf 9445795892225754628108) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 548899) (lf 3277083) (lf 8117261024846317568014) (lf 548899)) (node (lf 25841409253391) (lf 1008913531397734458) (lf 8191291226307494019142) (lf 25841409253391)) (node (lf 6107586579) (lf 1135009372222488634) (lf 6107586579) (lf 6107586579)) (node (lf 16846266603) (lf 891820486345408580) (lf 16846266603) (lf 16846266603))) (node (node (lf 1171597) (lf 3260753) (lf 11006197796) (lf 1171597)) (node (lf 1564839) (lf 1144037459110920203) (lf 1564839) (lf 1564839)) (node (lf 14832853147) (lf 1008922878186094676) (lf 14832853147) (lf 14832853147)) (node (lf 2056437) (lf 9529573384) (lf 2056437) (lf 2056437))) (node (node (lf 4093878285) (lf 3359103) (lf 140753461313646) (lf 4093878285)) (node (lf 139100906021045) (lf 8486340027006813945880) (lf 139100906021045) (lf 139100906021045)) (node (lf 6510338141) (lf 140754065293320) (lf 6510338141) (lf 6510338141)) (node (lf 17114816731) (lf 990900775847247880) (lf 17114816731) (lf 17114816731))) (node (node (lf 1315106069458231330) (lf 963877533244899358) (lf 8781695104366632828964) (lf 1315106069458231330)) (node (lf 117111478853765) (lf 9297996768450533867548) (lf 117111478853765) (lf 117111478853765)) (node (lf 130307497435301) (lf 16577429564) (lf 130307497435301) (lf 130307497435301)) (node (lf 70927023808625) (lf 846753699786473484) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 1597603) (lf 3457321) (lf 1044913185855193102) (lf 1597603)) (node (lf 1071961176664227982) (lf 105562445316160) (lf 8781713137456840015942) (lf 1071961176664227982)) (node (lf 134705007206597) (lf 1135030262943416416) (lf 134705007206597) (lf 134705007206597)) (node (lf 138554371817700) (lf 1112503470458011718) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 5838725143) (lf 3244383) (lf 14898937898) (lf 5838725143)) (node (lf 8120639529) (lf 136348770959472) (lf 8120639529) (lf 8120639529)) (node (lf 12839492374438441861148) (lf 139651399532656) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 8121131093) (lf 12616957960) (lf 8121131093) (lf 8121131093))) (node (node (lf 2080595983) (lf 109961364463640) (lf 8191237158922709663770) (lf 2080595983)) (node (lf 9298023808194401632412) (lf 8412670144302153367576) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 8657838161) (lf 936847138179645452) (lf 8657838161) (lf 8657838161)) (node (lf 114852675792889672121417788) (lf 1071978764487606280) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 8412526040113556504708) (lf 1026927928699289640) (lf 1153030364848504874) (lf 8412526040113556504708)) (node (lf 127008023044231) (lf 9298167905236374257692) (lf 127008023044231) (lf 127008023044231)) (node (lf 131407277777063) (lf 15972810803) (lf 131407277777063) (lf 131407277777063)) (node (lf 116061638510497148659695712) (lf 8707745985290935238668) (lf 116061638510497148659695712) (lf 116061638510497148659695712)))) (node (node (node (lf 13355901063) (lf 3424567) (lf 8117459183229922230286) (lf 13355901063)) (node (lf 417811) (lf 13423370352) (lf 9445804936808404729936) (lf 417811)) (node (lf 1108007568553951430) (lf 900822192135553076) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 110621361578709332299202606) (lf 1044956066809086003) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 204809) (lf 3260781) (lf 120959433146436) (lf 204809)) (node (lf 34638576050203) (lf 9150287705672744402968) (lf 34638576050203) (lf 34638576050203)) (node (lf 1135030266232471708) (lf 1035953266137808996) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 16443416757) (lf 999883785980035080) (lf 16443416757) (lf 16443416757))) (node (node (lf 855771350710796430) (lf 711654512359882780) (lf 8707854079378573721626) (lf 855771350710796430)) (node (lf 12819325103) (lf 6862900449926877265948) (lf 12819325103) (lf 12819325103)) (node (lf 15772442787) (lf 9529876494) (lf 15772442787) (lf 15772442787)) (node (lf 139104664395965) (lf 84671790792716) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 57727112224777) (lf 126456924831846) (lf 8560172059089269456956) (lf 57727112224777)) (node (lf 876623) (lf 9371954882630858309662) (lf 876623) (lf 876623)) (node (lf 66527500754985) (lf 1153006175592538138) (lf 66527500754985) (lf 66527500754985)) (node (lf 1157564758855778496) (lf 8191345237617185357836) (lf 1157564758855778496) (lf 1157564758855778496)))) (node (node (node (lf 1269899) (lf 3293509) (lf 8781650056275731136526) (lf 1269899)) (node (lf 1098979476296319140) (lf 1026938375871692886) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 12691900407449786155032) (lf 9371954898024021098554) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 70926084186217) (lf 1153049056546455603) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 85232590957989897410068490) (lf 3506547) (lf 129756331606096) (lf 85232590957989897410068490)) (node (lf 68723570860085) (lf 109962706747416) (lf 68723570860085) (lf 68723570860085)) (node (lf 140202833862875) (lf 1466376) (lf 140202833862875) (lf 140202833862875)) (node (lf 1153058410315284712) (lf 122052099260424) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1297089471254331416) (lf 1008892084880637963) (lf 8707745998485074772004) (lf 1297089471254331416)) (node (lf 17248559289) (lf 109962706780188) (lf 17248559289) (lf 17248559289)) (node (lf 107598678058756990325784612) (lf 999877188910473230) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 141304358887647) (lf 7305604284502109274124) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 10994736874783047434250) (lf 878307492533633076) (lf 8781587035567761784900) (lf 10994736874783047434250)) (node (lf 7449731143) (lf 9150593959243499175976) (lf 7449731143) (lf 7449731143)) (node (lf 128108474212521) (lf 114354578415658) (lf 128108474212521) (lf 128108474212521)) (node (lf 3178765) (lf 9529802766) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1204357) (lf 3211553) (lf 7231862345302922264590) (lf 1204357)) (node (lf 61026049810447) (lf 107214866874426) (lf 9445669823322025230406) (lf 61026049810447)) (node (lf 14698602707) (lf 1135012670757371968) (lf 14698602707) (lf 14698602707)) (node (lf 1941613) (lf 999906881429028932) (lf 1941613) (lf 1941613))) (node (node (lf 13959807116) (lf 3211609) (lf 114360215797796) (lf 13959807116)) (node (lf 2023591) (lf 125353654616164) (lf 2023591) (lf 2023591)) (node (lf 14698569883) (lf 1117010368754810966) (lf 14698569883) (lf 14698569883)) (node (lf 2023635) (lf 882783596853706760) (lf 2023635) (lf 2023635))) (node (node (lf 103914386186381) (lf 3539327) (lf 8560027925209495666714) (lf 103914386186381)) (node (lf 106115557138589) (lf 864774698855563288) (lf 106115557138589) (lf 106115557138589)) (node (lf 70925010329681) (lf 16577036300) (lf 70925010329681) (lf 70925010329681)) (node (lf 9372081034554964132026) (lf 1153030364848504840) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 125905692565667) (lf 1135014319085289502) (lf 1044938474622779434) (lf 125905692565667)) (node (lf 954873085387358340) (lf 9150449837458353291292) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 8707908163813707907236) (lf 13959299123) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 70927023743041) (lf 1044912086343565324) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 13221798021) (lf 3244331) (lf 7305757407988951777294) (lf 13221798021)) (node (lf 12953444521) (lf 1135012668542779456) (lf 8707854109065387671632) (lf 12953444521)) (node (lf 134154714497220) (lf 1144050656337707128) (lf 134154714497220) (lf 134154714497220)) (node (lf 138554371768492) (lf 1153057307581481030) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 10268893319) (lf 3375461) (lf 17180917802) (lf 10268893319)) (node (lf 12416622745) (lf 139651063988336) (lf 12416622745) (lf 12416622745)) (node (lf 139103322218715) (lf 9150548947436481200212) (lf 139103322218715) (lf 139103322218715)) (node (lf 8389566517) (lf 14764703752) (lf 8389566517) (lf 8389566517))) (node (node (lf 4228112399) (lf 963877532842246168) (lf 9445615755937240875034) (lf 4228112399)) (node (lf 4362592315) (lf 8486511163792654336024) (lf 4362592315) (lf 4362592315)) (node (lf 141302345474257) (lf 1112510063635562508) (lf 141302345474257) (lf 141302345474257)) (node (lf 141304224768189) (lf 1153051255569743880) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 6912548903) (lf 1135014319756378152) (lf 1071971067906097194) (lf 6912548903)) (node (lf 1035945575395639430) (lf 1116978477548830748) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 131407143297191) (lf 17181335680) (lf 131407143297191) (lf 131407143297191)) (node (lf 141304359002305) (lf 8117459182130410602508) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 1188972293469052934) (lf 3309885) (lf 8781541969884674048014) (lf 1188972293469052934)) (node (lf 1466515) (lf 139651399639166) (lf 9445732885811436437596) (lf 1466515)) (node (lf 9076798001593970114710) (lf 9297996781644673400884) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140203773452463) (lf 1071977669606621276) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1253526) (lf 3285391) (lf 130855037943876) (lf 1253526)) (node (lf 105016045559963) (lf 900806797093486616) (lf 105016045559963) (lf 105016045559963)) (node (lf 69825498701855) (lf 1135043453861691504) (lf 69825498701855) (lf 69825498701855)) (node (lf 974935) (lf 1153006175592333320) (lf 974935) (lf 974935))) (node (node (lf 999903581552427150) (lf 810733704162213916) (lf 8781695098869074690074) (lf 999903581552427150)) (node (lf 17114325167) (lf 8264852999531353325596) (lf 17114325167) (lf 17114325167)) (node (lf 59930162520101) (lf 1112473779885522958) (lf 59930162520101) (lf 59930162520101)) (node (lf 9445872513900345000124) (lf 107761535320076) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 89464347826474012186542088) (lf 138551552737404) (lf 8560181066288524214332) (lf 89464347826474012186542088)) (node (lf 12175328519692063621130) (lf 1008916278968844328) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 66528037642281) (lf 1112496871106445348) (lf 66528037642281) (lf 66528037642281)) (node (lf 3252619) (lf 9445723834631716569100) (lf 3252619) (lf 3252619)))) (node (node (node (lf 147336437276682) (lf 3227975) (lf 90170288537626) (lf 147336437276682)) (node (lf 516147) (lf 1135024766928781398) (lf 516147) (lf 516147)) (node (lf 6376104027) (lf 8265105220901695832128) (lf 6376104027) (lf 6376104027)) (node (lf 13577380161132323242088) (lf 738667307118723080) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 6862900449933387776138) (lf 3408249) (lf 127558113624156) (lf 6862900449933387776138)) (node (lf 68723839311901) (lf 1116987275789402136) (lf 68723839311901) (lf 68723839311901)) (node (lf 140202699612375) (lf 108863664209928) (lf 140202699612375) (lf 140202699612375)) (node (lf 1153058410315186360) (lf 882808885621522440) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 2617548835) (lf 1026927927893983260) (lf 8191246171619522560036) (lf 2617548835)) (node (lf 581699) (lf 900815593455075356) (lf 581699) (lf 581699)) (node (lf 128108474425509) (lf 1044913186862333966) (lf 128108474425509) (lf 128108474425509)) (node (lf 140204578824383) (lf 8559982881516640485388) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 12684992677) (lf 1026919680415924276) (lf 8707854102468317904964) (lf 12684992677)) (node (lf 7449731087) (lf 9150611973642008690728) (lf 7449731087) (lf 7449731087)) (node (lf 1049465172316979368) (lf 127551335628842) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3293453) (lf 114358739402766) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1204359) (lf 3178789) (lf 8560027918612425900046) (lf 1204359)) (node (lf 11142328850567594819598) (lf 954870336271843392) (lf 8781641079862801956934) (lf 11142328850567594819598)) (node (lf 1744981) (lf 13423181936) (lf 1744981) (lf 1744981)) (node (lf 1639371844329750628) (lf 1062957276212330564) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 10403111059) (lf 3178845) (lf 129753378816036) (lf 10403111059)) (node (lf 4362543157) (lf 1135032459752079460) (lf 4362543157) (lf 4362543157)) (node (lf 68725718605909) (lf 1117015866312949856) (lf 68725718605909) (lf 68725718605909)) (node (lf 2056371) (lf 999877188910170120) (lf 2056371) (lf 2056371))) (node (node (lf 103364630364300) (lf 702645114081869848) (lf 936833390257455130) (lf 103364630364300)) (node (lf 139101174472861) (lf 1026930676404617240) (lf 139101174472861) (lf 139101174472861)) (node (lf 8657838173) (lf 738667312688955404) (lf 8657838173) (lf 8657838173)) (node (lf 70926889492573) (lf 1071971067906097160) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 125906229469349) (lf 878300894658461736) (lf 999906875724562474) (lf 125906229469349)) (node (lf 1630279) (lf 1117002669220626460) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 14764703795) (lf 1892455) (lf 1892455)) (node (lf 70926889590849) (lf 7231970430594467725324) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 1543577607) (lf 3440943) (lf 7305793436785970806798) (lf 1543577607)) (node (lf 1417385) (lf 117661167542358) (lf 8707863116264642429008) (lf 1417385)) (node (lf 5839151175) (lf 1026930677881012270) (lf 5839151175) (lf 5839151175)) (node (lf 69826572574823) (lf 1044949470746050640) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 14429708439) (lf 3359079) (lf 120958896275516) (lf 14429708439)) (node (lf 12416524441) (lf 1144052856904466556) (lf 12416524441) (lf 12416524441)) (node (lf 139103322218709) (lf 9150593984532266614870) (lf 139103322218709) (lf 139103322218709)) (node (lf 16712114405) (lf 15972810760) (lf 16712114405) (lf 16712114405))) (node (node (lf 52228882882575) (lf 1008913529116033048) (lf 8707755000186771390490) (lf 52228882882575)) (node (lf 4228341807) (lf 9371954879332323426328) (lf 4228341807) (lf 4228341807)) (node (lf 1153045214564942032) (lf 1044912087350706188) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 141304224719085) (lf 7231763265011608305676) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 11745419427) (lf 102266125246522) (lf 1062970465587003434) (lf 11745419427)) (node (lf 128107132035269) (lf 1008900885134966814) (lf 128107132035269) (lf 128107132035269)) (node (lf 9076870068535266164902) (lf 936833390257528858) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 141304224751841) (lf 8781541968785162420236) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 145138219417609) (lf 3440961) (lf 8560226076996030562318) (lf 145138219417609)) (node (lf 11363716799950966136882) (lf 1026937272601968724) (lf 8781713150650979549278) (lf 11363716799950966136882)) (node (lf 8120967255) (lf 1144024268595511348) (lf 8120967255) (lf 8120967255)) (node (lf 139654017630382) (lf 1044957167327445086) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 1507481) (lf 3441009) (lf 122059079008326) (lf 1507481)) (node (lf 9224227824150620029082) (lf 900812294651707416) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825364418639) (lf 16576307208) (lf 69825364418639) (lf 69825364418639)) (node (lf 2023639) (lf 990882084149297160) (lf 2023639) (lf 2023639))) (node (node (lf 6509813789) (lf 864776899690758172) (lf 936838887815594020) (lf 6509813789)) (node (lf 4362592317) (lf 900812294920142876) (lf 4362592317) (lf 4362592317)) (node (lf 57731139018789) (lf 1112496869630050318) (lf 57731139018789) (lf 57731139018789)) (node (lf 2089087) (lf 122055186694156) (lf 2089087) (lf 2089087))) (node (node (lf 15637749927) (lf 1008901980485607470) (lf 8560181070686570725444) (lf 15637749927)) (node (lf 1794187) (lf 1117002670025932840) (lf 1794187) (lf 1794187)) (node (lf 136904835916005) (lf 936847139790258212) (lf 136904835916005) (lf 136904835916005)) (node (lf 3547567) (lf 9445732841830971326476) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9961448981879698046982) (lf 3195211) (lf 108861986488346) (lf 9961448981879698046982)) (node (lf 1515699) (lf 1035951072684589152) (lf 1515699) (lf 1515699)) (node (lf 6376087635) (lf 9298167925027583557696) (lf 6376087635) (lf 6376087635)) (node (lf 13577380161132188991568) (lf 891789696731021320) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 8043618172539877081226) (lf 3539321) (lf 127558247841886) (lf 8043618172539877081226)) (node (lf 11658900736126696767516) (lf 783709905562746904) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 1144037465621479638) (lf 129754385448968) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 8389615675) (lf 891820483057057800) (lf 8389615675) (lf 8389615675))) (node (node (lf 6644129827) (lf 1116999920441557020) (lf 8117504231320823922724) (lf 6644129827)) (node (lf 1630403) (lf 900818891990007836) (lf 1630403) (lf 1630403)) (node (lf 134706081112293) (lf 1152999578523328526) (lf 134706081112293) (lf 134706081112293)) (node (lf 9445881521099733975230) (lf 7305649320498383061004) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 15906349229) (lf 1135014320561684532) (lf 8707863109667572662340) (lf 15906349229)) (node (lf 184725470322766) (lf 837768498280611892) (lf 184725470322766) (lf 184725470322766)) (node (lf 7449976939) (lf 891816085010481203) (lf 7449976939) (lf 7449976939)) (node (lf 3244303) (lf 129751902421006) (lf 3244303) (lf 3244303)))))) (node (node (node (node (node (lf 548871) (lf 3277079) (lf 7231817309306648477710) (lf 548871)) (node (lf 130304812884109) (lf 109964250529850) (lf 8781713136357328388164) (lf 130304812884109)) (node (lf 15034097864) (lf 864793394579767354) (lf 15034097864) (lf 15034097864)) (node (lf 7449960491) (lf 1071960072789655603) (lf 7449960491) (lf 7449960491))) (node (node (lf 11745222791) (lf 3178833) (lf 129752707727386) (lf 11745222791)) (node (lf 1564851) (lf 1117015865977405536) (lf 1564851) (lf 1564851)) (node (lf 14967087323) (lf 9298276011418640646208) (lf 14967087323) (lf 14967087323)) (node (lf 1007667) (lf 1062926485121237000) (lf 1007667) (lf 1007667))) (node (node (lf 33537051025421) (lf 3416479) (lf 130857453863016) (lf 33537051025421)) (node (lf 106115557187741) (lf 900822190256504856) (lf 106115557187741) (lf 106115557187741)) (node (lf 6510338141) (lf 140746078707720) (lf 6510338141) (lf 6510338141)) (node (lf 16980599003) (lf 1062957271447273480) (lf 16980599003) (lf 16980599003))) (node (node (lf 55528088969251) (lf 837756401438113822) (lf 8781641061171104284708) (lf 55528088969251)) (node (lf 178126521409602) (lf 8264979100320919928860) (lf 178126521409602) (lf 178126521409602)) (node (lf 128108474179749) (lf 417834) (lf 128108474179749) (lf 128108474179749)) (node (lf 70927023841393) (lf 8707601870102859120652) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 1597579) (lf 3375401) (lf 891790796242894862) (lf 1597579)) (node (lf 16040452239) (lf 1026926277485690944) (lf 9445732873716808532038) (lf 16040452239)) (node (lf 7852499029) (lf 1035951071141085280) (lf 7852499029) (lf 7852499029)) (node (lf 130307900350637) (lf 936857579513495603) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 2080579607) (lf 3342685) (lf 13288128554) (lf 2080579607)) (node (lf 4362543129) (lf 1117019164512288870) (lf 4362543129) (lf 4362543129)) (node (lf 68725718556701) (lf 126457259884646) (lf 68725718556701) (lf 68725718556701)) (node (lf 2007157) (lf 10334978056) (lf 2007157) (lf 2007157))) (node (node (lf 120958896808076) (lf 837753102903230488) (lf 7305793443383040573466) (lf 120958896808076)) (node (lf 7084401006900703232156) (lf 1144024266716463128) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 8657838161) (lf 891811141905858572) (lf 8657838161) (lf 8657838161)) (node (lf 114852675792889672658419804) (lf 1153042459476590600) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 8412526040113757855906) (lf 963877533915988008) (lf 990900775847247914) (lf 8412526040113757855906)) (node (lf 127008023060679) (lf 8486511165991677591580) (lf 127008023060679) (lf 127008023060679)) (node (lf 131407277777123) (lf 16577790056) (lf 131407277777123) (lf 131407277777123)) (node (lf 70926621089857) (lf 8117450174931155845132) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 10134610055) (lf 3473717) (lf 8707745986390446866446) (lf 10134610055)) (node (lf 434227) (lf 126457260564582) (lf 9445777915210640457808) (lf 434227)) (node (lf 122609976631447) (lf 9150593962542034059310) (lf 122609976631447) (lf 122609976631447)) (node (lf 110621361578709332567834702) (lf 1153057308252569680) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 204823) (lf 3178861) (lf 140750105870396) (lf 204823)) (node (lf 34638710399019) (lf 900805697581842456) (lf 34638710399019) (lf 34638710399019)) (node (lf 1008927827197329564) (lf 9298276029010826690656) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 16980549813) (lf 891797393312530440) (lf 16980549813) (lf 16980549813))) (node (node (lf 122606218076303) (lf 1116976279800709144) (lf 9445669799132769419290) (lf 122606218076303)) (node (lf 12953575599) (lf 1143997876692451352) (lf 12953575599) (lf 12953575599)) (node (lf 15772459235) (lf 1071933685114978316) (lf 15772459235) (lf 15772459235)) (node (lf 141304224522429) (lf 8559928838321111941132) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 22542605918217) (lf 123158389948512) (lf 1071986461069115434) (lf 22542605918217)) (node (lf 127557309112518) (lf 1008916278297755678) (lf 127557309112518) (lf 127557309112518)) (node (lf 57731273498665) (lf 1044919782925033498) (lf 57731273498665) (lf 57731273498665)) (node (lf 1157564759124410560) (lf 8707800028486463782924) (lf 1157564759124410560) (lf 1157564759124410560)))) (node (node (node (lf 352267) (lf 3195205) (lf 8781641049076476379150) (lf 352267)) (node (lf 846777897163571364) (lf 1135023667417153620) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 8120868889) (lf 1135017069743407162) (lf 8120868889) (lf 8120868889)) (node (lf 70926084202601) (lf 1153043562411065438) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 85232590831888008332066826) (lf 3391859) (lf 120960238452816) (lf 85232590831888008332066826)) (node (lf 35738222026781) (lf 810742501127651352) (lf 35738222026781) (lf 35738222026781)) (node (lf 105785658228184424664121374) (lf 140754065293363) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141303956283577) (lf 108856349114376) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 6510092317) (lf 954870333855924252) (lf 7674728330355460833316) (lf 6510092317)) (node (lf 17248559295) (lf 810742501396086812) (lf 17248559295) (lf 17248559295)) (node (lf 107598678076773038304280644) (lf 936826793187762190) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 115457138711701987074490430) (lf 6051225687487578062860) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 1044936279962468516) (lf 1116999921649516590) (lf 8191291225207982391364) (lf 1044936279962468516)) (node (lf 7449747535) (lf 8265105207707556298792) (lf 7449747535) (lf 7449747535)) (node (lf 128108608430249) (lf 1071946878650048548) (lf 128108608430249) (lf 128108608430249)) (node (lf 3260681) (lf 9445804899425009385484) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 9518817198302440800262) (lf 3293467) (lf 8559982882616152113166) (lf 9518817198302440800262)) (node (lf 61026049810471) (lf 1026922978950807610) (lf 8560226107782356140102) (lf 61026049810471)) (node (lf 14430150867) (lf 109964049088576) (lf 14430150867) (lf 14430150867)) (node (lf 16040943843) (lf 1112497972765573188) (lf 16040943843) (lf 16040943843))) (node (node (lf 14026924173) (lf 3293521) (lf 103365099356196) (lf 14026924173)) (node (lf 1564823) (lf 1144037459110920259) (lf 1564823) (lf 1564823)) (node (lf 14967070931) (lf 1144030867007455316) (lf 14967070931) (lf 14967070931)) (node (lf 2007267) (lf 693632409685573640) (lf 2007267) (lf 2007267))) (node (node (lf 6241361933) (lf 3383707) (lf 7231862351899992031258) (lf 6241361933)) (node (lf 103916399599773) (lf 9150422813661565763608) (lf 103916399599773) (lf 103916399599773)) (node (lf 6510338129) (lf 9395658764) (lf 6510338129) (lf 6510338129)) (node (lf 17114816699) (lf 999907975236206600) (lf 17114816699) (lf 17114816699))) (node (node (lf 10773348927599102173218) (lf 1008893187278503966) (lf 8781713118765142343716) (lf 10773348927599102173218)) (node (lf 125907571875973) (lf 9371783744745506291740) (lf 125907571875973) (lf 125907571875973)) (node (lf 134705543946405) (lf 13154803780) (lf 134705543946405) (lf 134705543946405)) (node (lf 70927023808609) (lf 891789696731267084) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 7158066364012550996100) (lf 3522857) (lf 1062927584633110542) (lf 7158066364012550996100)) (node (lf 11745468585) (lf 107215269527616) (lf 9445795924111591833670) (lf 11745468585)) (node (lf 1098999269653364932) (lf 1144037462198173792) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 130307833233580) (lf 990900781685899334) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 84023517438318590189256710) (lf 3277151) (lf 15570108458) (lf 84023517438318590189256710)) (node (lf 8120639513) (lf 136352529055856) (lf 8120639513) (lf 8120639513)) (node (lf 12839492372788973043740) (lf 1144050658216755320) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 8121131061) (lf 13153894408) (lf 8121131061) (lf 8121131061))) (node (node (lf 4228112411) (lf 109961363873816) (lf 8560172040397571784730) (lf 4228112411)) (node (lf 9298010295745849426076) (lf 9150539907251877609496) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 123710025212113) (lf 990868890009886732) (lf 123710025212113) (lf 123710025212113)) (node (lf 114852675792886373586534460) (lf 1153043558988234760) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 8412526040113757855876) (lf 1035935127954047016) (lf 990906273405468714) (lf 8412526040113757855876)) (node (lf 1035945575462789314) (lf 9371954881531346681884) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 128108608413863) (lf 15973376110) (lf 128108608413863) (lf 128108608413863)) (node (lf 116061638510497148122693696) (lf 8781532961585907662860) (lf 116061638510497148122693696) (lf 116061638510497148122693696)))) (node (node (node (lf 13356032135) (lf 3522871) (lf 8191246159524894654478) (lf 13356032135)) (node (lf 1482931) (lf 136352864755832) (lf 8560289170271767347292) (lf 1482931)) (node (lf 1108007568553951382) (lf 8264979113515059462196) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140203773485287) (lf 1044956071842349148) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 466969) (lf 3309933) (lf 122058944790596) (lf 466969)) (node (lf 67623924883483) (lf 9297861658262689251352) (lf 67623924883483) (lf 67623924883483)) (node (lf 1826911) (lf 9150621013826612281444) (lf 1826911) (lf 1826911)) (node (lf 991351) (lf 1044919782924828680) (lf 991351) (lf 991351))) (node (node (lf 999886538786652302) (lf 878294296783290396) (lf 9445723842328297963546) (lf 999886538786652302)) (node (lf 12819325087) (lf 7084261378811794538524) (lf 12819325087) (lf 12819325087)) (node (lf 8634112179769926238370) (lf 12013649934) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 139104127525053) (lf 90169349013516) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 57728185999369) (lf 11543642179) (lf 8781532987974186729532) (lf 57728185999369)) (node (lf 745539) (lf 1144001175227334686) (lf 745539) (lf 745539)) (node (lf 66528037642341) (lf 1153019921233346586) (lf 66528037642341) (lf 66528037642341)) (node (lf 1157563659344150720) (lf 8560280119092047478796) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 1155085) (lf 3342661) (lf 8707908115977032499214) (lf 1155085)) (node (lf 1098981675319574692) (lf 1035945575126450262) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1549304248956272664) (lf 1008916280579457088) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 62129722695761) (lf 639588113840177160) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 87421711769747) (lf 3539315) (lf 130855843250256) (lf 87421711769747)) (node (lf 68723570860061) (lf 954857689203769368) (lf 68723570860061) (lf 68723570860061)) (node (lf 140202833862871) (lf 974856) (lf 140202833862871) (lf 140202833862871)) (node (lf 9445854497302812360888) (lf 127550328487944) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1297089473536049180) (lf 1008892084880957468) (lf 8781532974780047196196) (lf 1297089473536049180)) (node (lf 1153027620231151800) (lf 1008900885000749084) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 107598678076773038304034852) (lf 999877190588547086) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 141304358887615) (lf 7674539165976971395084) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10994736881380318601226) (lf 109964250480692) (lf 9445669822222513602628) (lf 10994736881380318601226)) (node (lf 5302181903) (lf 9371954888128416448552) (lf 5302181903) (lf 5302181903)) (node (lf 136904835670185) (lf 114357195898922) (lf 136904835670185) (lf 136904835670185)) (node (lf 3195149) (lf 103363622961166) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1335429) (lf 3244321) (lf 7305649321597894688782) (lf 1335429)) (node (lf 11142112669538808283150) (lf 1116999922454822970) (lf 8191345269503022563398) (lf 11142112669538808283150)) (node (lf 14430134419) (lf 1144019870012129344) (lf 14430134419) (lf 14430134419)) (node (lf 68727060930667) (lf 1112511166905303108) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1204243) (lf 3227993) (lf 120957285662756) (lf 1204243)) (node (lf 2023575) (lf 125357412712548) (lf 2023575) (lf 2023575)) (node (lf 16846119067) (lf 1144031966519083094) (lf 16846119067) (lf 16846119067)) (node (lf 2023603) (lf 891790796242665480) (lf 2023603) (lf 2023603))) (node (node (lf 121506572230797) (lf 3309953) (lf 8781388854094412939290) (lf 121506572230797)) (node (lf 139101174472885) (lf 954873082366558232) (lf 139101174472885) (lf 139101174472885)) (node (lf 6510338129) (lf 693631311851765772) (lf 6510338129) (lf 6510338129)) (node (lf 2072701) (lf 990906273405468680) (lf 2072701) (lf 2072701))) (node (node (lf 125906229436579) (lf 1144021518340046878) (lf 1153024867290284074) (lf 125906229436579)) (node (lf 1026930679425286276) (lf 9298023790048298139676) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9003056068993060733092) (lf 13960110160) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 70927023611969) (lf 1062926485121482764) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 107763146522757) (lf 3309867) (lf 8117414147233648443406) (lf 107763146522757)) (node (lf 1433769) (lf 1135014321366990912) (lf 8781641085360360095824) (lf 1433769)) (node (lf 1098999269653364932) (lf 6862999539014284247086) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1957999) (lf 990906273405468723) (lf 1957999) (lf 1957999))) (node (node (lf 14429659287) (lf 3391845) (lf 107764756545596) (lf 14429659287)) (node (lf 16711622837) (lf 1135043454868357240) (lf 16711622837) (lf 16711622837)) (node (lf 139103053766869) (lf 1008922872280514644) (lf 139103053766869) (lf 139103053766869)) (node (lf 7852564565) (lf 14898937864) (lf 7852564565) (lf 7852564565))) (node (node (lf 6375596047) (lf 1008889885857349643) (lf 7674737332057157451802) (lf 6375596047)) (node (lf 4362592303) (lf 1008889886931681304) (lf 4362592303) (lf 4362592303)) (node (lf 1153045214564942032) (lf 999897532962947084) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 139105067180253) (lf 1153052355081388040) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 6912598055) (lf 1144021519011135528) (lf 1153035862406725674) (lf 6912598055)) (node (lf 114912455614661) (lf 1134992876326748188) (lf 114912455614661) (lf 114912455614661)) (node (lf 9076870068535266394310) (lf 738675004706947098) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 141304358969569) (lf 8191246158425383026700) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 145137145552902) (lf 3350935) (lf 9445624756539425865742) (lf 145137145552902)) (node (lf 1482805) (lf 139651400097918) (lf 8707908158857985982556) (lf 1482805)) (node (lf 6510272597) (lf 8265006135112823734324) (lf 6510272597) (lf 6510272597)) (node (lf 139654017663206) (lf 1071977665580089436) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 12349284502) (lf 3309935) (lf 140750642741316) (lf 12349284502)) (node (lf 138001394393243) (lf 8264852997332330070040) (lf 138001394393243) (lf 138001394393243)) (node (lf 69825364451415) (lf 1144050653250650224) (lf 69825364451415) (lf 69825364451415)) (node (lf 2040055) (lf 90162772344840) (lf 2040055) (lf 2040055))) (node (node (lf 8191210140077751713934) (lf 878300893853155356) (lf 9445777885523826507802) (lf 8191210140077751713934)) (node (lf 17114325151) (lf 9150296715071022415900) (lf 17114325151) (lf 17114325151)) (node (lf 55531981545509) (lf 882783596854009870) (lf 55531981545509) (lf 55531981545509)) (node (lf 9445872513899808129212) (lf 108861046964236) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10920940896786378440712) (lf 139651064365182) (lf 7674737355146901635140) (lf 10920940896786378440712)) (node (lf 1794243) (lf 1026930677478359080) (lf 1794243) (lf 1794243)) (node (lf 13282196226605860044900) (lf 891811143516471332) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3293443) (lf 8560289126291302236172) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11611119757) (lf 3260743) (lf 10335109146) (lf 11611119757)) (node (lf 417831) (lf 1144031966183538774) (lf 417831) (lf 417831)) (node (lf 6241869907) (lf 8412724209487914467392) (lf 6241869907) (lf 6241869907)) (node (lf 13577312605488510992464) (lf 76968632614920) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 8043492070650799079562) (lf 3424633) (lf 129757136912476) (lf 8043492070650799079562)) (node (lf 68723570810909) (lf 1135001674298916888) (lf 68723570810909) (lf 68723570810909)) (node (lf 122610245099679) (lf 114354578415624) (lf 122610245099679) (lf 122610245099679)) (node (lf 2056315) (lf 891816085010481160) (lf 2056315) (lf 2056315))) (node (node (lf 2885984291) (lf 1035935127148740636) (lf 8560181053094384680996) (lf 2885984291)) (node (lf 680003) (lf 8264925057125391384604) (lf 680003) (lf 680003)) (node (lf 130307497681093) (lf 1062947927880466446) (lf 130307497681093) (lf 130307497681093)) (node (lf 140203773386943) (lf 8707556834106585333772) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 11611185293) (lf 1035935128759353396) (lf 8781641078763290329156) (lf 11611185293)) (node (lf 1712209) (lf 1035920280788975656) (lf 1712209) (lf 1712209)) (node (lf 1117020816129196200) (lf 130849266098218) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3326221) (lf 120955809267726) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1335431) (lf 3195173) (lf 8707601871202370748430) (lf 1335431)) (node (lf 11745419407) (lf 963877535526600768) (lf 9445723866517553774662) (lf 11745419407)) (node (lf 6241820755) (lf 138551888281724) (lf 6241820755) (lf 6241820755)) (node (lf 1639378441600868458) (lf 1071964470836232243) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 14161207443) (lf 3195229) (lf 130852890460196) (lf 14161207443)) (node (lf 3825639465) (lf 1135032463510175844) (lf 3825639465) (lf 3825639465)) (node (lf 68725718605853) (lf 1144037464077221984) (lf 68725718605853) (lf 68725718605853)) (node (lf 1859795) (lf 1044913185854963720) (lf 1859795) (lf 1859795))) (node (node (lf 120956816408716) (lf 878287699444989976) (lf 1044919782924959770) (lf 120956816408716)) (node (lf 103915996946589) (lf 1035937875659374616) (lf 103915996946589) (lf 103915996946589)) (node (lf 794717) (lf 846753699786547212) (lf 794717) (lf 794717)) (node (lf 70926889492541) (lf 999920069864292360) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 125905424130181) (lf 878304193193394216) (lf 1044942872669356074) (lf 125905424130181)) (node (lf 12027736550504854511682) (lf 1135017067730141212) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 61029942616135) (lf 14765416540) (lf 61029942616135) (lf 61029942616135)) (node (lf 70926889525345) (lf 7305757406889440149516) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 2617319431) (lf 3457327) (lf 7674728318260832927758) (lf 2617319431)) (node (lf 1581229) (lf 123158725681248) (lf 8781650092559614853200) (lf 1581229)) (node (lf 6376054855) (lf 109962840637486) (lf 6376054855) (lf 6376054855)) (node (lf 62129856897071) (lf 1112516665268830288) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 14429642887) (lf 3408231) (lf 122058407919676) (lf 14429642887)) (node (lf 16711622825) (lf 5829873772398985314328) (lf 16711622825) (lf 16711622825)) (node (lf 123709890928797) (lf 9371972933313251541088) (lf 123709890928797) (lf 123709890928797)) (node (lf 16712114389) (lf 17180917768) (lf 16712114389) (lf 16712114389))) (node (node (lf 52231030431759) (lf 1026904287253135384) (lf 8117504225823265783834) (lf 52231030431759)) (node (lf 8523341883) (lf 1026904285441196056) (lf 8523341883) (lf 8523341883)) (node (lf 140752589668560) (lf 1112516660705427468) (lf 140752589668560) (lf 140752589668560)) (node (lf 141304224719069) (lf 7305550241306580729868) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 15503515811) (lf 107214867365946) (lf 1071977664975962154) (lf 15503515811)) (node (lf 1044949476249747652) (lf 1144008873956327454) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 9076870067985174806694) (lf 936833392875012122) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 141304224751809) (lf 9445624755439914237964) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 1138699) (lf 3473729) (lf 8707800029585975410702) (lf 1138699)) (node (lf 11363716797751741530148) (lf 1026937276360065108) (lf 9445804944504986124382) (lf 11363716797751741530148)) (node (lf 6510272537) (lf 9298167918430513791028) (lf 6510272537) (lf 6510272537)) (node (lf 1144045712696983726) (lf 1062971569863491678) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1269787) (lf 3457393) (lf 127556637229126) (lf 1269787)) (node (lf 1126003273486450842) (lf 8264898033328603856920) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 52232641437727) (lf 135802974158899) (lf 52232641437727) (lf 52232641437727)) (node (lf 2039929) (lf 999889283538255880) (lf 2039929) (lf 2039929))) (node (node (lf 4362330137) (lf 878307490923020316) (lf 1044925280483098660) (lf 4362330137)) (node (lf 8657575997) (lf 8412471988117571960860) (lf 8657575997) (lf 8657575997)) (node (lf 64328745918533) (lf 891790796242968590) (lf 64328745918533) (lf 64328745918533)) (node (lf 70927023726687) (lf 127552744914956) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 12416524453) (lf 1026916381881040942) (lf 8707755023276515573828) (lf 12416524453)) (node (lf 1925259) (lf 1144024267790204968) (lf 1925259) (lf 1925259)) (node (lf 128108608659657) (lf 999897534573559844) (lf 128108608659657) (lf 128108608659657)) (node (lf 3383707) (lf 8707908114877520871436) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9961593097067773902854) (lf 3244363) (lf 114359544709146) (lf 9961593097067773902854)) (node (lf 1564857) (lf 123154631360608) (lf 1564857) (lf 1564857)) (node (lf 8255168603) (lf 9371954901322555981888) (lf 8255168603) (lf 8255168603)) (node (lf 974965) (lf 936825693675814920) (lf 974965) (lf 974965))) (node (node (lf 1286173) (lf 3187075) (lf 129757271130206) (lf 1286173)) (node (lf 11658900734477227950108) (lf 6862999526919656341528) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1008928926708973726) (lf 135805524606984) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 8523833403) (lf 936856480001851400) (lf 8523833403) (lf 8523833403))) (node (node (lf 11208532131) (lf 1134992877333479452) (lf 8191291207615796346916) (lf 11208532131)) (node (lf 1728707) (lf 8264952078723155656732) (lf 1728707) (lf 1728707)) (node (lf 130307766132933) (lf 1153057303823384590) (lf 130307766132933) (lf 130307766132933)) (node (lf 9445881518900173848766) (lf 7674584201973245181964) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 15906218125) (lf 1144021519816441908) (lf 8781650085962545086532) (lf 15906218125)) (node (lf 1513271053890756686) (lf 864790096044884020) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 7315742819) (lf 891816088298897468) (lf 7315742819) (lf 7315742819)) (node (lf 3260687) (lf 130851414065166) (lf 3260687) (lf 3260687)))))))
set_option maxRecDepth 524288 in
private def p38707 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4e661f290dca72f1da432d539591aa206244fc901113d4e4e36e8450a72314a4201538fa61a06929c6c8cd256612b29c5c50508054e1e243876d270d4e2624393878a6214029c2c6c50ea54e0e08884aca7030dec0198587072d4dfe2938402a6fb0f349b6537b8dba1b6428153798dba1b6427e537785121a842dc53758b5619629b9c6e90d49203646a880ca6e31cd43a086a4a6df2c9c2348caea6db4d9c039536ba6aa22929b4c25504a600ba9b3d2810c3d233e45888cf0c3d4d9628d8fcca6c716ac1dc83b2a6c31db43e2451d8a3a4d7e9ae92558a1e146c92a535d8a3a48e428392408a3b1444293851d24614d6e011801500f14d660da9264a6af148c20153559162233a1ccc03507314d4e15e80daa6a30f6c27f53438176113a97cc6d906a24be23bec6d90ef94b9e18887090ea52ade37c86d10f0e19043b14a35849e0ad413542d984a20b62518ca3514622adc3d08aac950b05dc93f47f980ae1fe447f87e082a74d0c0a992e715094d3e01d80730fde24043f18056910b22141ea534d86e60fec1c3934b90ce22229a4c073268f0fec988c7f710ae224216cc34f05b11bc636b86f097cb1b5c5f252fb80e61fc402c87e591e21f9294bc9011191288636b9296931f4bec12e492985824a5a490c9211442263c49c4921a6222484494531182d24c42169c24905a54d16141827f02992436487890ca687054c5185341890204ec073533fa65e01ca99ec7fb10cf2404433533b91960e2299cc8090fd94cc61b98071a66201c25f2c5ef17c94cde05e9335881e1142999c37300e64cc61c3932f8fee215c437532d90ea23c43fe490b915223fc443486190c2218c485484591f22112428c90f10a124860b18920931f057c0b4898ea65706741935329821241ea993c1bb0b754c967aa810120f54c8e7b1810121114c862b886a4a5eb1b5c15f92f4a63f1b5c2f586eea5db1b5c97a4a7f86aa1962516d2ed14fe2ab43d48a2ca5db4bb498f87a514414c7e3d387a914fd4a3e0e9827b251e209a98ec11321814c5e1a8931684bb091c12e531b8db21c0c3bc531980da01a498c8f5d0202420a98cc06d00d604dc0988fe89563093c18b82b10d8e09aa51aca350f3a1e645164a3595621e9c51a482d91c220b298bc06d04a21c3c1704f699f2604147b4531590ba23de47c88f6a6271b0c3aa531182c22622137c24f04dd4c3e3818752a61b093c158826a9513210c47a415382a62a243ce8a2082a71e6c3d48a34829f053c1478152a61705b4984c7ef120220520abc35702ad4c1e83c810921794c1636387548fbb1f744305303a29604047e753018a8a16420abc06d00d602f40ab48c391c2230a97fc6d70d7a4bf414086ee91cb1b5c36082b70ddd1f7e3ef88e50d114bf62a285baa5f7216c421c90710854be6387877c90931f7c424827aa5ef2174415c8f9105522f648788bca5eb1aec37748df91c2237a979c7030d494bc6365826ca5df1c0c3a881fd0ea94bb651887ab15094bae08081051eb5055e27d8156a4ef094493b52e984a21b6438786a484d3093c134426d849e09b2168c24905a149de3879276a5cf1e8c55b52e5917a243c41352e38e061dea57acaf508c62bba970c17f03854b7e20784348eb7123407b4267849e099a3abc75b0d1a1d5a582c2510e120b7a565cb15160a0bc456552dd8dae1af459952db8d32164a96cc25105b14b5e3628758a5ab09ec9478858a5a71b6c0df854b0b71166e346869b086516562ca868f0b3503762128ff681ab037414180d4a5a331fc66287a719914b3e13f828d03cd4b366408cd50f16335a462c36d06ce0a623ecc7d91189232e465886991e221a237ac2bb0de92256433890111294b2e0198396a593087413d883d11f221321d9c37d07654b1e36b8be5857e1bd221ccbe5051e1dfa218c4310d2210e23b3c6d106861d9c10e8913107f238441f4be9857a02dc06d4be784aa02e493c4be58db2113c34d877896670afc3794b2fa58e2cbc599845716712f8e16086f497c32f845f48bed08ae2f925f0cbe117ce11645f14be188ba118c5f052c796522cc422c8b2a965311742318b28a58b07042a285b8a5871af437652c1817a13ec1ab844f0d361df20f6c06703d94af695e92bf91fe20c295ec3730fda21941c3841d00ea03fc26552bb86e615641c447d580e61fc43ea886907114ae62ac861ca56f0ac41b752b58fe64ace46a88a2a5630dcc2b18388a55f1b0c35252ad839a016241bc7d9106d4aae0168025255318241f052a786e60e240c892a590da208e4588822a547123c35252a18e921a9294fc6090c5d20ce4808832a5074a0c419529d89260f8293fd27f00e54a6e392862080e7018403952998082016294bc6bb0de102060318080a52b241c473487191fe21c2949c81f12021f8a948c27b10824a3e4878848a51b20c447f87eca5170114040527b86ae1c0c93d528980ce02041e681eca50f1fb4942c8ff0ff1202647f8808a50724043fd5281919e22c43fa527f831a1fc4410c8f1104149f625086b30e5549ee36c84f30f661df293cc6db03760a6293bc35105c149d61a8870f05b949ce0c9819f005d49c615c80daa4df1b6432a8cd3838216fa5fcd26f19a617445fc526f8b86171c5fd526d837616e2935c5c30a8615a2934c1e503ba0a62933c29d05ca0d8a932c5430b45) (ReplayFast.packedGroup 6 0x1ec43aa546587ea08549335463881e113aa30c6cd1469517e23d80eaa87311d4a1c545da73601d2a2dc87110c951662ae8388a8af1604317545589ca22bc43b545390e651463f78074a89f1b143aa544d90e21f82a25c57f0c5d512620980a2a88f20dc0f654458eda13f2a21d28500fd510640687ff00fd50fe38b8620a87b05dc0f6543b8b560eba2ecc55b0bb150e628384aaa86f1b242c95435814600baa19d41f071150c63f08871074150be08480748aeb06042ba542d916e22faa15c21503d950a621d83a4a84f012ca12c20b0115508e2128386a7a311ec07453ad87a612b22c7c57b0b1e1a929d5c7dd0d114e5e404847b272e039a9d1c80908f603ac9cbc00b10094d662cf83a2a68300ec02b533b887e2412998c03b00fd15d62ba85a70a9d499e01d8080a4cb012c0454b298e1e0d4416d48e9827623a448bc00300fd243e2d583b2920f012c9b14905808a0e82480c03b0fda4a1404048ff810200140f6407180c201c247cc3e307f923c6030933a91df0dcc9e848ed80c24cc23eac3730fa923ae308939691d301949a048e78da64d62470c6cd086910e636c843891ab11a459441eb80ce07aa0f8c06703e1234e36992648b4b1b4c2d245a38da6168a1c3c373070d07ce03381f283df019c0f7438586e60e121c4c3730711110e36a84428dc71b3c37147658da21d923b1c6d10ec50e961ba83a481db019407640e580ca0392075c06501d503a603280e8873f0dd41cf43a386ea0e8a073c06501cd020e031808284b7091c12d425f848e097a03ec06300f901fe031807e87430dd41d048b9866a499a03ac06100e922ce12893a290c74eb41f193aa905f218c417487d91f221f213dc8f904f5215e47c88b88fb7215c3ed482590ae2092400c8571001212e480884a801f2404007481f9202207a04dc8b3013522ee47088ba916f241c47347d3920e1f4a458c907120922a648388b69073243c41c4811921e204244dc8b1122d21564588854815f2354057489991aa226244bc8f1112d21d64788874900b23fc40247d191fe1f42441c8ff11a5220647f88a88d1323bc344487f91da1a2243ec8e90d1121ee4758688890b226c24243d591020f52426c87f07a9212e43e83d4900f220c1ea480590f60f5213dc84d04f5200e425827a815f201c057409b900a026a3e9c8030135003e3e9800e8fb71f6c00747d78fae003a3e8c7d1001d506e036806b029d4a2e1f78063251524a636b8928956f0d0c55b53278db64c9a9a1c41726854b8e36c92e2a63f0afc98f439986f60e6297fc5dd25fd4bf636d92fc8eb701b43ad52c18db24b025f1c6d717c54b0e36b92c28deb1b5c37a4b338dae2cca962c6db258903e603680f881eb01b407a40fb80da03ea07ec06d01f90ed61be83b4875f0df41d7408b80d6022a3bcc6d90ef10b8612882e085bf094416f47818db21e023bdc6d90ef503de03680f688370dfc20d407980d201e2379c6d70de51bbe36b86ee8ddb1b5c376477f8db21dfa051c255014509ae127826a8b771b6c2dd4cd38db6334a2dfc6db0b7d16de36d85b6a4db1b6c93645b98db616e22dec6db0b790ec61be83b08a9f0e042a7439386f60e4a1cdc37b07350e5e1bd83968307094c0c1444d8dba113222ac6dd08a9113e36e844e88a71b74229537786f6506a34bc69726ed4b762f592dca5970dec9655421883a131a457c8d5115d507e43387e2a83b07840d4541b806a10b42c7839aa7ff122c9ff5419843e4b8246bc8b111ad505e2b985830d4950561bd83c7072d192e3af864aa827089c32c47d58ac61f52a08c59d0be9503e2fe864aa81b016402b82ab251d4b9697281d2a817232c30e47eb90ae1faa3fbc7f710ae22441fe54098d861d4aa03c72509595016066851f02e54a5602093e8835f09ec34492951095069e0f18298802f06bc00b81a6a8071b0c3ac540182860a629ffc4890d494eb69d683eb07da48fa9b5d36b0c414f6608693d8a7a720dc407484f84f6218c42753a58f964e943e6480b9202202a40cd3d310314ff637287cea60f0f042fa439586f60e527b5d3071ed604147d053fb8fc61fbe48087eea7f30dfc1f053f786f600d41cb51d1a3961c748e8527584a249d2451c8a311aa21aa9fac487098d4fce386877ca7671c9430f4831a76620c29f8c76f0456196a9f7c10d1eb90b76128834f05b94fb63f7890127d71f8c9f4c0cd00ad3dc6086810302223dc29c6c3cd07961c949c653e78a4a12b29f2c08f1ffd230647c88c0a7c7044c87353e1881e1a929efc6eb05314e369c6861e91cf239c34453dd8b3a17ca9edc01f03514f660818f6ea7af040c83f53d58aa218729e9c8d50fcd4f462ac87d4a79f147c25553cd819a01729e5c1312793144c9e3c0cd02d94f1625593c3913e2222464c8c9120222229e0c7f710ae22449ab53bf883a132a9dec3bd080d4cee2129330a5734ae42ac933aa76b0dec9da84c4a77710b421593aea77302cc93853b78fe64e540b953b5885a10ac9d853378dba4cda228c4fd0dba02f422853b391fe2192449c8f911250b6e12882da9037215c40d53b1a75e0f8299ac6dd26694ebe308860f0d494eb69d5921307e248329d5c3e707ca48929d4c02b07c14e9e3b6865aa74b1aec3ac53a38e120b6a9d0c3810d494e7e066817290a72404429539d8a1612b29cdc8570fed)) (q (ReplayFast.packedGroup 6 0x58ae09484feaaa355443f95629a56a12aab13c47507ca212aaa4c0672a9158963f887ef10d222241c383fb083a14142665623808a0e8ab10d2b309614d9e9b38074895f228c257561f884a58761c388a30955586e98883feac33180c0f8561780820e829a6c51b084a4d32b0ac77f0ef209fc34686f0966717bc5995613838216e2b08c49301f106f60179369037a0a62382c7050e0e0f82b07c2c101b558360448154ac170d0c3b156098022007c0d656078f9a1f2c35d8b32a503156c94056058e061ecc3a856038df21d8ab00c323146957fe3638a34abfb0fa41fe8801010157ee3048630abf31c0c3be539d88ea4e72af1c7f10fde21a495895e3071157de24383e0a82b00d4a0a55f587ce19a41fe55f38eda1972af8c0412bdf4d6433495edab1a23e2af5c1f700f157a63af8cc4a85b50b42d155e78e2e1312af2c5fb0e2e18c29a8d35109fa0d5c3bd417b82f606dc0f655e380821f8c439805700b20e8c15594f6abc320b442355df83a620a42b454cfa99e03daaeec48709fd576e1ed862e915312342634829915220a2ae4d5c91d595766371931506c5575e2989444abab20041fd55c1806607fc2bf95c0aba714a4ae193e8aba35734ae7d3112b3d5726ae490baab9b043c03a55cb8fca4a52ae4d0b92b8f0f8cae2c529252a570eacc83faab8301e41cd84c30c6956fe24680faab7b510c3f055bb8dae17caa5cc6350c5e1c14a5c55b980c205dca3f55b78afe4a7aadac3db0c5956ce01a8587073556b603987ef2b5a22241fd55b18c1a182c21695af88561a92ad6c0410fda1fc443887e500ae117c1d055ab8a4656a609695a787d2568c1fd480190022242ad2c805110d568e443928526615686096807eab3f148c1fd48d18cde180c2ad861d2b1e209641288d0ab3719bcacd559d910e0fe2acdd4c911f256663f58890ab2f003c3e9c7d3100555feabf83a2ab2b073493f55938e861312a7dc58d29f550562c69414ab231fd43f6882310e20e8c2e585c30319563e0bb818cab1b21d4445558ba62201d2ac4d3c30961561e30e88c911f14a0630e928100e5561647c9583a62201caac0c47b109555fe2e39298aafb0df49d8483190624ac2952d2a5071155ee9429556aaf3124c0aa557790ce0e1aabac6090cb522164008884a67b0fbc998933d0711552e365954aa52707349495573871221b443788230fd60634ab8c00500b155be00193e8aadb082ca84556b878e4b2aab4c47b2a7703340b68815102e202c3f2953b01cd4a4e2ad94c925260632ab3d2a503195596212954eaac70cf496455618a8a1a92aafc491091e54baaaec5630709556e3018804aaaf0114aab555987ea01faaabc3ef00fd555643a884caaa722749e75551a5664f3aaa7d3cf114221a41c3554d90025362aa5c1a104d154960669524aa93180c42555478c0607b2a66c0fb299a03daaa2c71d0a4a12c2aa1c2a30dc5550610a928aaa7f20c41c4553d8992131c36287050d4954ee0018056a5ab4b541b15539881e10caa9bc81902d954d62cd8612aa67013c2dc83aeaa63125c24a952f8aee1624352552d9002229aa95c21528564a0c9455529888a1a92a93c12d2661549601d94e2a79f10949e75523837e152c0c155218aa249fa44ac0bd08a511ae1c3889508d5547e3618592aa3b0fc4402551b869a0b6aa8cc45b02d9545e0a4814b0531545620b9392835f06bc0f85513aa164a52a88c69b05b550c694a804107d610fca18550f8e220b6aa86c4870989542ea2887e2888f111c20d55098252022aa83c445083554160cb802eaa0704c424080e6aa03181c0f654ff808e012414c535987da4d62a7ec145280153ee0fc8016a9f352ec1f054f7836a4b9447354f581fa2ca428154f380764fb2a20c47b025a510407354c586ea5312a78c01f035553be424882703ad53b6301947b03e153ae28184ff29d31db42a053fba7f64a52a73d283010553961be92a8a9c704dc28994d929c305b4a6fd3950ffd53763f0928529b1536e0278298a9b30fcc09b807ea9af01b4304929d0702522aa6ac04507de04b40809473a8e601faa69c5fd0c7e1872a68c609253b01b494e54cf899603eca66c34f1165532e2c69486a993073494c532f856a036a944c0cd26810b3e9978074859b05dc94441af859a0b3c0d754c7840a00c403c549d8d825272a62c42500e1530e1f9813b010553062ae94bf80e64cbe9978388a97b1fbc03954bb8c1a52e630586a4a96f1b3413454b58c620f8438b8473095d52ce365826ea96306940d4858b04d552be1d1820b0b3a1962a56c43f074150ae3038177285552ae3f887e525314a861f084c90c1a4a82a54d3ff0d4a18341f0549380d618242c09492a94f15441c454a586f60f82a51c1c500b152863049374a93f16040fc81e10c6a17e400b87490e86527615b86f0a93700a40d454998b1a4fdaa4bc2b704d552561d1932d2515524e2ba948aa923001493f548f839a5164a0f8058a91b1254352548b8c5a4fe63a4873727fe4fe43525489869a22caa43c60903f218baa42d3fb00e5520e39e86a4a9031d0c31648ff8fea1fb441b928511fd51fe3e89478a8fb1c5c316547ba57e51e63f68074a8ef00d42c6839aa8eb16741d15473a50e01d2a38c7030f0151be1a8870f0f014c862be9320a8db15142dc546ba4ce51a61e681eca8cf) (q (ReplayFast.packedGroup 6 0x5ac60868074ac570ffc9f2c8c90c39149e29383fa9b5b0edc1c9490590e24a14022890500fe10ecb15417b82f6234a5a5c03b291d137602083a2811f3af46d690ef011e2d2cb5884dd1b5a43bc9f280750fe21f9420383b7252a438ab5ac5770b124ffc26256b3879a18729f2c4dd1b5a43bc04780ff0202043484490c5091a132438b874f0e8e4424886937d0cda101c1de910689bb36b4877808f21aa137487183eb2202121c29793e51ec63af402093e90fc650863f7886700ea0e1c07f9420a7cb36b487784dd21c60fbc9f244dd89ba5ac67b18dad012643ba26ecebd21aa03541be8dad21de023c26e83bb080e2d2e297910107e62d2a26ec0cd011e441c47791092d620404844806d091a0f8430684dcad6336b487780750fe21f949f4803b169702447ff44dda20e36b4877808f01fe043486281fd0e9e18d426584c90d921074282852f0a6a1bb423591010ef2443426e86e116952cb62958b1a811f36b487790f9165a438c1f78fff011e3af47b196af821e544ab56c387114612a2b53c0bd089d2cb659696a722015aa62c08634ad4f0fcc7ff8dad012243baa99c3b707292cb687c95332d5e2cb2aaec42526652cb659691091b5a43bcaae83bb076e441c86a92bb084a5ab2aaec3952d524352596d1091b5a43bcaae85050a66443438e96b11ec600cc0188ebd01aa435484f80cd084a158cb538b2d07761652b58c3cb021e5aae256945da8ba229aaaecdad21de557421290d5076e5ac2aaecdad21de5acc01980312aba0eecb53555da212427c86a955d10d622646d690ef2d56441ab59cf632d66427c01a933321a95ace6d690ef030a5ac41db8036ad6336b420390eead5f36b48778431076e166ca99910921f23af4203853301aa4434b3280cd0e3a2c92a99d53321aa36b487790f908621094b5483bb220e0e1cb56c86b11325aae75e80d50a3e033459584710a661b8488656a9884a5a9e75e80d5019a2c5ab52c493088a5a8e050841aad4314cc20355339b5a43bc87c8daf1b660edc20385052d4215fca9956a187964b2c1c98f63083a5a52a99c37d0aee557c2c49533088a52ec21983e100260e52a99d53307615a7e3628432ad2f02347b15339a67201d26d6d6971b5a3d8ab4ed26905325a6e1b48242ad331d1431a5593890e14c4ac9569787d202347ff4dad9b5a3af2b4ac10f2c5358a403a5563aac607c26d8c4f1163536b603987f3272a1fc43f287f5106e0f8c87183e91ffe012c6d68db10a5203349f4805d000a00f401f90b32d270f340f681f104160cf404592c902520a940b854db809a536a454c11711515a4647487ecad1f051c07e568d8ebe191ab45c673080510062938400ad0b03545975681890e13f2b34c033073531ceb34852b18e53f7e01f884898e71d243a690c30d761d3436186c50e9259a4b4096851fbe0d7cb45968d047e31ec2338c72ad1b1aec3a686c30d8a1d24b3496812d0a3f7cb458c239856119c611568b96725a2c58987a7166d5a2e11f8af0ad1305cca2888149fbf030c86180ff06be05cc40a8817272a1fbc3f2888d00ea3f7c876809301223a1c9448f489fbf0fec20183e907ce0f8c3398ffd011a3f8c7dd8fdf0b56012c2f98be907695a163a6873f0d8a1d24b3496812d0959ee1a5967aad0f22341fd5685898e430c1af8487091a43fc8438519020604c45c88b5506920544141836ead030354b3487490e9a5a02b41c37d07c15a06260968121863aec1af80cd158a08fc56056818a0a430c75d810d1ec20334049808d21da59cc7fe47f98ff24cc2b3fc10100e959f602583b0acf70ae41b75679816e4e4ab3bc28f04fe036ab3ac18906014ea69d480faace700ec1f495c3ab86015aa78c01129e159c61f1966f8a520feab36c3ef120959ae1f483faacd31d2439f910aaccf1d3c3a68590accb12f43628750acc713cc1ab877eacc3598480a901d0ab2407ab30d6610aba158c8375661a08e156c8224ca9823601e260ac3b327252ffe2278b2e97bb163c5b5c03507352d9e60a8bdd16ce0b945b54bdd982a0b9c1758bfe97b332a45ee85c917b1597e0fc95faab7b00ecade8058978704ec1648bc2acbb0f9428783faa7fb113c1da4c1596d22ff41788c06981b1cfc9fe4c05acba305460282e518195976b2e8c0705da2ffab2ec2e905e62ff2a19d43300ad02d60e68be0816302d4058802eacb70fa4040565987d2595e01d87f9010123a6404928507e623a2b2ac80d1119594e2b893feaca300ec0228e7cac9f02ec017564d8b620ed2b25c6cd04d93e167c285631fbd592639f86c90999325648686d10686582c343884896332c6464a8b1b08ba2c8a64ac46108be327258ccc91163211a464a564787d2020a633c2f705d6319ab22c50f2c870f94200564187d20ff2b1fd34b07f92dfe5bf8b8705da2eb25b9c61916e5550e3579542ac7b23dc46e4bb18b9a2ec2481c851120532a62ea85cb195158ee1ed96398db61b6432b563780760162b1ac10700e958ce02683b2997b00ecafe4cb987ae0f74145805126d132d62f186f2965f2cbc46a8cb39966117c22d8cb8996732d42328cbc91ab119c46a8461196558c62ef92fc9947169c9ff4bd797ae328c65085d31955328e2e885d519452f5e5ed8bdd0b9e2f5ab17c5fd07ce2012a21c03b28861fb2b16c129087613a2ad2d5a507fd) (ReplayFast.packedGroup 6 0x57fe1f093a186fe4e82aecd6e90fe1537601d94dd27d156b61e583faab471afc37653b186f610ac25993b0aacf0f9c33283fca95b0ef493e52b987c656b293ec58727ed465e1ba847507d6201281dc6590cba0d5c30884f30ef923460e688d09ee31f94445959e9ed7010449f4aa1877a15fc1cb4a9d89560f9454cd2b32d0d2a561f481091513573c03a4a79839a5b4a52ec3e92b46567a520d5670711289e1f4959e941f11d4a8e49f586e64ae24efc5fd0cc218724e4c66f11f126ae188948892e75d0c5449542927f0faca56491b8efe4be41a5832c922b194c1f0472b8dfa1caa422c6b10dfa186439446af9ee23daa355c1b70c7e234a33fc6ab0ba607a615686e280bf272402f823f144e07a454e972b141e19fc17182e505ce5cec4fa897303f2527436396012e365ce454c467f847e289c11989df066e08f44d582a5152a017c357867f153217543d38363108a217430a882b2e9919fe35781e9153a08fc513823d13560a9454a823313be017c034802500261aeca4e86ed035617041048615108a1e5433f8aa0908b0cdc0358363232e40ec42f82150faf237c33a46af83d22a7411f8a270466277c19b8a95047a26ac02f83df064227d43578a990cfe2a8432d87950c824432357c2a50baa1abc3d395d88cff017c1ef86bb14421bb413f92e30cb2178c52041e9847e289c11989df066e08f44d582a5152a017c1ef80690e2e1e8431681e906c6217442c885b11ee24344589753156e2a64550949d262e5cb4b8b820883d30f7c38b862d047e289c11e89ab054a2a5411989df00be0b8c17482f3141e27d498b949d15422a6455b97052e99017e03487832e96017c507931715422724b958a9d047a08fc11989ab144e277c54a87c7054a06cc19d8ab71222245441587dd2e9e0b8c1049745030a17040e9405f80be289c11f89c880bf017c4e440998d7e2cca02fca952e9601a449f95ff2c162174415805f04120614b96823d046626ac4ef82a503665d340e98a990b825c7202fd74b127e57fcb05885910a20cd442e884511ee20acba88a9d0dfa0b44169885b116209243c1823d046626ac4ef82a5036607a4ba98a990f6e29e493e8a5d0d7e017c2e0971913ea1ad4baa405f9056211448d805f03a6075cbaa867f0d6a09ec7ef81910132208c3eb57558e5612944b9831f04ba27d2ba9c6a90baa1b8aba8c7830f622a64154974d064227d4aa185d5047a26aaba6c0690412061411e82331356277c2ea97498366074aaffc2e305d20b9454e89f50f661ec4aff8a792e922a62b05c3350f065d3a49fc3350f062a84b0589150fba24fc4b982e72e9d24fe19a8783127e29e4ba68a9d05d25d3e11e8363054a26aaba6c32509825d3249fc35b2e9601a428287cb064a0824ba6972d098657fc52e8465127d582eb05823313bd5d2e03683df0c5a1d145828a0f0e865d2c513974d80da01a4091897305ce3daaba5c3df047e18baba4c469127d5d1e4308728ae8b01b496c82df04fe1a3437957438d5e096aba0c2b12e7f1b1c134573d8f7e0aec510573b85ca27d436382e504de27d2b9cc93f08ce2972b8bca0f05c627d40368069153a0cac35a86fd2e2d5cde35d86ecac1719043ca86ff2c155c0e0369702ae6b0d543bf434d869a0b82b99c34d0cb55cc6a4e92c703555cbe35d92eeae5b009400981ad047a06aaa21d44300e95cae036831116095ca6486876283df4afc40481ef03d60f4c00480eaa9cf0fd4a73942aae4f560c1ff57258076542c02c57238d9a4b7ab90c551059d5c7e1dd890eae3b1b04b8c546b86920dbaa0dc7ed250a1fd441b946a9403506c49049279402249c0af8986ae37130c2cd92d6ae330adc3795717823e126c3955715856e1b04134571387de52bab88c1f90c615c3e3be8656ae1b1b34986570b8e8a18c2b84c82b03a55c1e464861eae0b24344135703869a4b62b80c74f0c612136434884cadff0df41bf9678adfb1ec451056fb82360802b7cc11700f15bde2d792e0adeb1d3435256f1890e5bc27efc03d1fbd5bce025802eade314bc28056ef8b6a0a62100c03104015bb635293af070257dab75c52307fd08061008078add31f949e656e7856a099ab72c183005d1936025888f0c9a235c1e98646adc70b240f856e188760ed2b6fc04526b14e8e03282c90c0e4e8ab6ed3c309595b6e1ec802e8087010c099807eadb31b0451a53db80224f6ab6bc01f25a60ecab6ac3ed09b95b4e1f4803b07fa566402c56d191f2566494c56cf866e4b22b65c041253251349ac480f879e002c1e896cb0592203cb66c83703e15b2e164810b01d501f6096816f102a204c4059285010601f41e5800301cd5b261598266ad1b181cb4656c78b1615e4352464d911e221c46b888109ce138c094843b01160ed4105859d0c99590e2849642ad8b0854b2c56c38e4a17f49b345a58a861692adec1372b7955fe44488871116219c43887e52afe0e229d4c3e70cca0ffa16bc06d092e0b5c9d4490587de2412b39c529019a59cab60c6092bee4fcc1f056bfac7e4aeab5ec581040a4a7aa57c045250a21c4a578080ad77019430182c907aa201c406883701d60024b0c554da56221b441b93550ac605dc30192a72c32188412b82c50e2e0cba43cd33b008a553443c43a1808210fca2a83a0ad7311ec08280e6ad6f04442868475280d)))) (q (q (ReplayFast.packedGroup 6 0x63c3048df90cb6504c31b8bfd19d609c413b82750492091c1c18357057a18bc2a285970d1a1b0c35e86cb05b6314c61b8c5118aa2f44ba9821d107e23ea15ec2410376079c15982bd189657eaa49d79f059d312e1ab8249048e22cc93d8c4b15fe05a4627418f8c1237e41b980612e02370430497011bf2196cb1c941301220d5c0c7824306d239b472695fa9cdb04a4122814702925bbc6dd418f8c1237e432d835728262ff412081bb03ce0a0c159818f02a23934734c32901e20cc2726c7452bf1063e3048147031d37e60488bfd0492092c1058227267e34046f385512f06181cbcc81f32ec220d46f088212ea9379e31a874f0e8a367403a87f50fde20dc44497a52bea0f9c73696eb1c9934066808e691bee56546f34d878db656ea673ccdd19c2339466f8ce70cd65b425fecd87012209145fe858103c2576c31a80170e2e524c97b874328ae17eca3d82fb27b6022a17dc7170492092c123820b044622ccb4e80750fea20dc42a81f31bd237e41af82faad3b03fc080810d01f236e2a3dc08904860ac4a3552f78492091ca3d979f00ea1fd441b885525ee0bfc70354938b0218d40f080170d8e089c30496392926196c12187030f6a1d525fecd8717fa4cfe99f810d00e65d8c3fa8de72eda374299fc2490496381c6f486072ee93926094824d049251ecbcf80750fea1fb43f78837101222240728e4925ef0f9cae897791be12ff66c3837300c2089c5fe808b003a00e4a3f80ff02025e7c0868db78eb636e25fec6092826169c2d685ab044e196cb1c809100d609141ab8bfd291618c42be87370e861a941bf96c097fb0d5c09482450492091c6dd814702860a649348243118a0ac497c8bfc9b0f361c6db858103c218d495ec017062e090a731c5ab282536de6c380611b6e398c3a797010c6a0f6c2a8808b00725dfa731c37300c237066ce947f0072022a6dbc1291b821d3cb80863507b6154472c824d049203fc08c80750fea1fb4411880901ca5d546db4e598996107499f83849b83021495e8d87012239643a2836b0c6a090c2f685eb03ba5d643e383b30db2370272cc129049a092471b80750fea1fb43f78837101222240728e492f4e5e92724ce411ca6372c0a3971b1cc538de07f979d021e051c7298e371cb2392448d853d0a5a1d7c61752bd9b0e09141b980610c12504cb1c865b0b5616b4b808dc10116007401c804728fe5a7407f979d06a203d26e0c091048a04a41ab8dbb02865a726ddc24d04925e7403a87ed0fde202444480e51b8236f4bc38dba9b0f024410582271b0d2e3e138827704ea09245c48b8f16b62e0c0e9879525ee0d8a6c3c24904965eb42fd83db257a5e4c3a286350aa20b3c6ce93bf03e6361abc9c24904965eac3a786350aa24efcbd281f307ce37e4335977ca57b092412580611bee5e4c0f9874f25795eb6318874f0e8a5e4cbd5cd9d2f5301d4bd387f5106e5e92bd3c3e700ea1fbc44483fd2b3e19ac72c57a5aef237b26cec10f1b395e4e124824b1bee394cbc995ccaf471574bb057a1849a092408080750fda2024a8480e4831f07143178551031d5e7e086810f1c01063e0c78db702020b3abcec10f020237020c7c24b048e063a952c8c50485063e952818e8c970fc4325547b9bda390471b9779021e51eabcdc6c30b2d5e66124824b1bda54fea9f81f2af2f04341674e6d8cd219ac73657958492092c6fb80732f274a340f55791821e0b3abc7cceb1a995e361c4934b2e355e2e12582472ec24a9c6f05783af0637dabb1c0750fea215412482472ec60bfc2a897898e2e18d2b21c3cd2c854e8e08593a2a8830414a20539780ca4e5a48dd31b1235539e10a94e687430fac1d0487987de21e2adec3f32b795a361f8968caf0f0f8cacf4973854625caba9c7992ea5203e006880ea6770fbc99d48d58186235265cc289197158361a9960ca8af07e4a2b409b849a026a355c5c30d55588e1f79622996b1afc65a40b7816e583a473c5c711cd502ea058388ae1b0c54b865741862e5d02494c7bd12515e160198394ac970ad4b2556018d8e58022bac60f0ae94d0e36e9342a63f1af498f53bf906a20dc43487f5070a01d407f93beaf0737ccbb08decaf03181c0f8577f86e6093412587d128fe219407f93bf07095df6bb983fcaef709ac00b57798c0e5daabbbc48d2d055dd6039928d03e1371e6de97611b8d5dce9a58388aee31fd430396ccaedf085409b94e6aedb181c41b976aaec75d8c039576b8492092c0f8575f8e861322675d75f19d55da644497678a5259aabb2c74f2e955d8e3fa88232ea95d861c4934b2be95d7e1b98063049a092c01d87d12ebb1fb4039449d893a186abadc47509c95546aa895ccac8711d4284863b0c86590c485c90b09cd517e126824928bd51fe126824b28fd29fe53f8656aeb315142f0926caeaf0fa49a656bf8cde5afabaac24b048e06423edc3e906e6018c126824b00760ff43ed8890aea300cc03c574f8a6a101aba6c04100ad13761f184dcae97123408c84caae8b157416754298b3a50a427f574385821bc2b9dd3112b995ce61f3966eae5702dc1d8555980765562a06c0a7281912d625a83e0ae370f9428483faae331b7cb825717838a1b7c2fc5705887611bab74c03b29b12dcea4e85f896e32dcc5b8568780724fa2b05c475095956560bb855d2b29) (q (ReplayFast.packedGroup 6 0x20c6418951caddf0c7c0d5569d88f658ba520c563148158fe212846aac371db429887ccac130bcc4b9540b8ac6502aaddc24f04a606aa133c19905660c7c13355ad849e094c34986a10b2206aaabfd2b110d2222cb38554f887e1392a9fd2b107c658faa8ec60328794e463379390a81717f4a055505884a11ec082954eaa0302f40a854278252509aa4dc0290349524e0a5822b24c912ae23d81050955523600e8117010a1d6aa3fc22b0296022aa3dc89d2d6d4b86a7e808925c15096032847b2dd658bc44341a783b6069aa00c09d01f94efe08b848d09954e3e2d692e089cb04c424084e4a6b3040cb5d533f822e123407c4cdf80ca337a97bd53d07c14af608c84cca4f304340b74e638c12398a939c35f02dd39b6080810f210139660d195049c930054a4d4e378072528c9ed4e0788f604242564e05828e3806045801d01f937e61ed86309bef1b6c36e804b076937c608690bc9bd3041c7534de787ce19ac2004ddb820e0b24bb880749ba30f9c1f292529b9b10946cf4dcb87c60f947874dc783fa37163a786349b83560c1fe4dbd8aba05dc5204dbb8db60ed26dcc1fd2e0136de0bb95009b3b043ca1c4d018c5a0f6c2624cf787da585a675c0412afd339e1138ce58c124e9a671d7732cb933861f28cdf8902201266ec4750c0e5472628c04126b10af60ef82bc989711ec23a91409077120409880e88d0f56b42564685849e094419742ff84aa094407d42f987ce023a0c7c18f2f1d09d62a8948a831f0244039824b0fea215441b8c4b18a2126c675827704ea092430a818f03e207acbbc83cd043a20ec4588c550d0e1a1412482472176043417f82f906be1c9a62ac073048b1fbc444966e831f01cc3fa8855189609241238de91bda063c38b810d05fd063e0c78de9048a0f6c03987f5104607e46e897550aa218b2122c18f00e61fd41239333083a1fbc444885518a201ac1248c550e2e1cdc3a4862905fe091407f83fb0a0a131a62ac18f00e61fd441181f91ba25d543f7888918aa4cca122c24507c60f841be8cdf2741315620e84c50a0a15441fd83e70c5a18246fb4c5180e61fd46758c4b2aba3142629c1470466022a628c855106e1a1c13b82750d0a092412582470c2a38040868df105fe0be4bbc81eb06be087439388b11075312e0fe818e986f125ca464c07870e2ff69a5840297cf0f949a6418f831e5e3a5c7d60904d71b1c1354b8bac3601d241fc3c907650bee03983e70fed0b7600c802d03490af61308016852b1a3434c859684e30ed41e2418f831e02445fe8271052a0b7415e85510b160bec41f820b0486022c008801f271d20febc1824904965e54303953e85f70af42a882dd052a0dcc03082372926022c00e803928fe03fc08681011b6d0af616e829504e202441b980612bb618d438b92f70e8618bc2fd82fb0116007401c947f01fe043408082bc85bb0a54138809117fa0924125806105ba1544bc1883f0e9e5c042fd83db2efe4efc01c942503e520fe2a88c5285bb20fc171829504e2063c0c28bfd049218d400b82dd0e721d3c3a28323061a0c5c47282231b3a2e245c58b5b0ef617545c7483f852a063c1b98061046e090416e819d011600e4a3f80ff06621d3c6ce42dd86e6018431a874f1b810a56138818f01222ff414a8e4905ba20fc2a882cf021a381c7029761217520fe31a80170e8651ea16ec27101220a54724808917fa0214bd0818f03be076412082dd0aa22f9c0a2814318a10b760e282490c6a18bc39b87430c1649b441f82dd1b7237341af8c06907f09140a2814317a230dc14c429581122ff41388091010a5e840c78245107e15442c5857917ce05140a381431896090c1b4836b18a20a54629811927fe1d3c29f84c898a736741674c51848a51b45e88299076a33746718ce519c257c466f4c4b848a07140ef81d904825d640ce8e6917a20a643a28c37876a339a5f3cdc71b9520fe044818f0c6a4af431a87450e9e02245fe827101220214bd0818f03be076412092f5107e0d5c5f3483f838a18d43a2874f048a20fc5e8862f076a182c2dc4be7828a052c6e58dbd1b9a371429e852d0ebe4b425e8c6dd017a0a6241fc129048a36ec673940084e3063c5fe82270c12504c138808b24ca012497e948684e31824113865b2c72063c048806b048a09c441f824317a215442c58579059e5e7c08693ff29ca57225e8c635002e1ed4a3d483f8c12089c32d8357010a504c03582450492091c0ef927917ce050c96c9487033a27ac93942718c12089c32d83572c72504c0488bfd2e0209c4121836906d639b43be853d1c9a1a6c34686350dde154441f81432f3a0b3a41fc24507060a642da83c308aa034c58c42718c125c04113865b06ae021409496392826063c048806b048a077c93c8be71cda050c7268dbb0c6a0df4939418f81222ff46fc818f267e34041388de70aa24994bc58bd119ee38ec0e68dda84e32ff40c78d01267e37e404880852f4220fc31a85511b8e30dc121836b04e204642468e58986f2ff46fc818f01220214bd08d01267e20fc31a85511b8e050c0a38383038a0904bac8e690d96165c34f93fd17a35e2c67b8e3b2d96389a41fcd010e9e1d14138ce372f51063e6fc8bfd06e601843049413031e09c4045801d00720124025947f25fa03fc080810d2bb60af607b8db884e3) (ReplayFast.packedGroup 6 0x40720a4c1491d6660f48b08149042e0d7493280730fe21f94bd4435d841601cc3f887e50fea20dcbe090a8842f078403994bf0aa2170410b835d1bda42ec09480730fe64e543f887e50fea20dc6df86032ed61f546ec8e391bbd37b60f087f10fca1fd446b87ed0b820dcc0fa82bd2152610c71b8017049e43a48788ded2bc643bc86c85ab1c6617ca6f6cd9b21d2180cbdf866329fa5a342ce941886bb04a4a5f855106e6082c1ae8dee9b7f37648d8435d844e087c03987ed03ea0af485480170c06093c8778d9b29fa5efa10bd4bf0aa201cc3f887e5028e04a403d85c122ea45cc85d810d00e61fcc9ca87f10fca1fd441b87d5019a4fa49e68ded02d6001401f82a506ba074c4138839043a085cbbc8ddb1b7e377a8b9c1e103ea45cc71b96f72f5145d6a5f855103c204a42e0820b043e45cc6f7d0bb1bdb01cc3f993950fe21f943fa88370faa4fa400295471bda37bc6ef517383ea0af400b824f1b36545a8b0c1492fb106be08080730fe64e543f887e50fea20dc99980cd27d24f34210816b000a00f401f82a5035d377e08680cd27d24f340b5803d007e0a941ae928e9bb304349e44dd790e21fb20a4c1491bae31541f18eb09baf0524c1e83831bee012c3ea9805044e16ac04597930cba02f41ab84fb2582054422786a324d252fc03985510fde17cc44486eb2cba4b8476f4149b07a01cc3f887e51bbe375c1138e31307a52fc2a885c12fd601ccbe68ddf0fde2224bf6965d0faa05240f08dd7044e4e3c0f08d8707060f042fc8e331b263762719c1f5002e090c1b5949c9c635a1c0454dd98dbe01cc3f788892cba04a46ec80730fe64e543f888970fca1fd441b807b019a14a49f493cd08de4d240b68005007200f401f86d5021a37f4b494dd9a35a46a437595169baf01cc2e097eb2f9a38cc71880730fe64e543f887e50fea20dc03d80cd0a524fa49e69349000a00e401e803f2d2646aa0a4c0730fe221a48bc917522c245ec3b6865d0b5a05249c391728293375c6ec814b02920a6446286eb2c3645ca9c7c049271d445e08398469bbf52fc2a8983d070637dc0258ddf03c2445cb7b9265309616acbc9865d0be602f41ab84fb25821bac22786a30531612e294984985f24d2288bc0730fe21f943fa88372fd6082cbe082272165377e03987ef11125974c1e804b1bee1fcc9ca87f1112e5faca5f85510faa0e0c8b09265222e16acbc9865d087602f41ab84fb1bbe0334294926908de1b7c2f951178252462c0a380cd0a525fa488b516180e61fc43f287f5106e082c11397c122c1611e164961900120392bc5d78b11f161163de949cb0870dac1215841819a4d3ac1fc465269160f6037809492030fa44808072b07718fc43896d4b07312641f0583788e603f2c1accdd022651e2be1ccdd2f850af60fa82bcb067223cab357b1af62508ac18c563119545863ea9160b05f16aca1d96330cae29fc227869b0ef960b60fa8242b057506c03958298d361d42c13d4db08960ed2c12c66f2c814c7698e90f4b0471c7430d47f980761fe2c10c6d90cb9607e23a84a8b03b093c1288326afaf082cbeb5801b0023ad2c0dc35b060160662438904b02f0e9c59758158dae1b643e6581387d23702a06d26700fe015c10682112819243e2d5890f2c665ff493458118bfa199430f580f8bfa199430e580d8faa3aa2c05c3f53013085447fc8ff00e5601e61b80fcb00b5fac75e580391662ca43e55801884a044c47656c382265b0abffc0dd2665243e2d5890f0bee58cc02786eb05325ff6112876f0cb9578e1f595e2af635ec443241ef8592041c0f79478aff71b7c23857f981ba0e1abfbc28101b14f9e38e93e6afeb1314264841d01fe23b2bf9c6d10da6191abf8c48d02321322bf7c7710f995436297950cafdb19c49bf57eb8cca0beabe0d7c127d1553e289954eaa33115ca8c57e9820205b2b05c50d2c154af63a392bcafcf0b240f757e587ca43fa702c4931c095f8e1f2850f26915f8629497df87c64d22beec20b2a395f6e41681d2af7f43a4bdf907e90ff0d1418488b28137026c43f57d98faa425266fc3eb19bd540ea7e9264a673040499c9502afaf42a4a8e9094afab0404874814720fd5f4e08e84cc8c0b181423f8804afa3123407e55038202540abe7c6c30b3119261f38648af9b0f8caf157cb85620a62be4c867256127d633789f4af8f1544a5f57c5ac764dea257c425095e508abe1c86528455f060029546af7f0fc466f46558caa17ca324c5fd0c91502e332940aaf7b0f9c9a657bb887604a4bad569d8876140aacec51b2d3a19941f3959caf7323241fc57b787ce3cb2aadc0672ab53e56aa48f94af6b2224bd9d5491ced188e464862291970e244658620af6321c47b557af8bfa283abd6c3b12f57177c1da57a9a52a4362bd3c5a70cad5e962fe83ed10095e862fe83ed10955e7e21f8a3caf3b0d2c3bf52e591ce06d406592e4af33082c32e56ed8e661cfcb765621ac4221aabcac71105bd5e4e1d883b50b560f22bc7c5b5076920ee08182c91075301e212851b180d5e2e4448867070e222c3f2888710e20f8cbc1d61708b65d32bbfc3e3269945cea119172aeeb06042a74cdd80ce3372b1fc0cd2c7d542601c9508ad3b0194b4e5771858a0bf2bb6c5ab07695d8e2128eb4aec314c426257598ee61c52baac6550769))) (q (ReplayFast.packedGroup 6 0x40483e5783821e439abbcc10f021a40da5eccbd91956329c2e68bda81d30394074800907a607c2bb1c35f0a5605bab5cc35f05f95a4eabc80faaceb043486154d783be076414c4917825a245cb5c54af860e03f2a34c20f28d2610475c5469841e3feaa0dc3890aa218d28e1d76b00e145d61f183fa927f148c08795cd22ea0b3a109c003127d083e109820f26666104bb14dbf821e42f2109c20f2e2e01cc3fa87f10fe621544349395071215446e3984119e233b47568eab27ba3af4304862d0e2e1d0c75f835d0a560d7c17e816f059204dc75394d71d6d083e99980dd2e2e470c03987f110d20e242a88dc70fca1fd442a818f1d1a3fbc7f68dbf03f23fac086820f1ffe182431687170e8640041af96752799083e0bb8d5100e61fd441b8db72f02084c10782cb00e61fc443483890aae4ccc35b87e508424fa49e688b7007a072c4014dbf80e61fc443483890aa2225c3f286350e86400429594af1b7d470e8e18eb328d2470c03987f110d20e242a887e50fda21c499997172d26506c86c576b884a439aa0dc07321524f748778609290e4dd484a820b02ee506aa34cff523875c5ca3491c32ed6470cbab8eb4aed701cc3f788892cd614141f487f110d20e242a89333083a34043a185271d7d51a6bb597171d1a5ffc7f780730fe221a41c485510fde2224999841d2cba04347fc946920021d0c2988d00a8d301cc3f88869071215447f687ef11125de40fc8feb02ee1fd441b8de71ffe182431687172f063fcc9ba820b28d2149abc1c0730fe221a41c487e50fea21541f1958525324d243d59674aef318d494f87431ffe379c800576b80e61fc443483890aa21fbc444971703fa3714a0c97ff2cd6470c75a85211d7d08b6121828104595c5e0a48ebb30825c5ab8ccdd726755c5e0a48ffcadef5a0c1e256e38a5e6062b4cc243045b09fc116569387de5e0a075c3cb079a03ac00481f0ad1b05dcb71566187ce3152b0dc1fd0c6a1d2ca5c55e3822651749cec7212739551e2969348a01704c480554bf9b8e0b6c459860d0c5952be1dd80cd27d24f3401c81c507625c642fc541983fa5a62a08c3db09954fd61f3906ca7db1544a0853dd8c0e602a8e1d333269e0fa4c1f51b1a9e601d28d6c5bf0be546ae1f987f8a31b14bc9fa5189820245328bcc55119c530fe61f807497fb2ff41c45177af121a1a8bac5510fe61fbc31a92b311121c5c34351738e621a928b0c20b22bf07141214bd397d62fbc3ca8bd2a22f04348625115826e555a80ec59d2f3138e61a5865a9c6f1ccc3e54df588ae59b26f9c10d1fdd37be08690ba96eb08845ba4de3823203ec188974a988301cc61fc7ef2ed117de36d86d70bed307e1708328983b093c12981a496eb089414c48efae76289a0a4c8ef02910d760868eac82930524048835d0faa3ae25b6d28b0c7e588a1aecde30faa05241ae94bf1d1a01cc3f6928510e22dc45b698011d592db62a881e103ea005c5ba8b6d183a0c8c30c8c1e96eb07841dd8def1d62082cb118e3327b92dc60878eb486bb378c0f081490faa3a34a5f80730aa21fd43f68837250a20244388eab0c060d745b88ead1bea37cc5ba8215187e17d42ce96231d6216ac75e4c3fa97e154403987ed10e23aac94287f5106e361c1dd8ebd1d4e15d42468c3f1d620fbcaab9623295e04a42ce861101fa17cc00a802904aa02840d586c10d4930fe1628b292c32197432d80050b3a1844a6c962305b63c3c1a796f096eb01cc3f69285297e37bc5ba8407187e130430c8c409be7082c6f9928b11fe37bc1f984070a5e3c3a5b8c1490faa378c0f094bf0aa201cc3f6928503ea0af400b82651c6e082c1218ab1062a2dc271bcdef1bd90d7607f810d02023a9c75681f506b937d609698469be707841dd85f92e9e08cca4e80169bdf0eec746928b1d6137b6ba786f10bf1378ec0687d591de1f526f0c1cd2b1d376651086f10d7e132a3eac14901221f5403987f10fca4a247fd47d5829202443ea81e1029252fc2a88dd90bea4ccc0668dbf01aa4d3c2d58b2101ba3ffc331974f200137661dd8dbf80e61fc43f280cd252a4d3c7f947d580e61f540a48dbf29e6024480e4dbf829202440a480730fe21f9494480730fe21f94a5f85510faa36fc9f480390082405c1d8843b0fca4f34b8b8dd89bbf093cbe54dd9912e03342378505080d36fe1dd9295202d2dce43787eb27d10d7624681e1002e392407d830d0992101429a8b72842f4fb403a41af819a1fe20a4c8ef035e052487541af829206bc4778eb8835f05243ea97eb11de01cc3fa87ed0fe21fcc3f797cd106e20243f29395256622240d78217307a5fb4b2e8dbf1bb207d41ae81291bc204a40fa8df51be6377c8ca435da4ca48ac91091d5270e04341ae92189bb301cc3f788892cba06bc3f887e50fda20243fa88372fd623bcbe694bf0aa238dc04581291bb242bc6f0d0c121fa445c0a390849bb30af46d28da721be43f448095169b7f5fac47791069203012c0ec85b528310d7629187250d0d085e0a480730fe21f943fa883711de5fac10589011ff6089cbe091c2835f01cc3f788892fd623bcbe694bf0aa6157c3ea8615070646346f18de122ee59748c4915f0c06085c1ae966124ca04a40a381af22290d7603987ef11121fb494283e9269e4cc40b0966a842f1f5410582271202) (q (ReplayFast.packedGroup 6 0x17f4038863704c643647ac8eb321d61984940909509b60354066887b21ce5b0c30290ba90f73acc87580cd099e36546cc837b00d6121c1f0858502525f540a3807520fe1fd43f687f10fe620dc40487e5272a4f349f4816d02d6073c001852b01ca0cd47ef885906c6611c85444dba1d243ac33085fd1d664a0484a807121b2035406684db1bde18160fa8af289b70fc403085fd00ea1fd43f687f10fe6235c3f2939527d24f240038129100a499426d820b281d1616025926529a6087c11c8ae309ca2d042c285c70b9a2cdc59f8b430a624b0a272c5490b71135e348869f081e0e662c9839284c73acc070807121b23d646cd8d970772012cb3e83b30b5e1394225844501aa033426b978321ce01d428f87f50fe620dc9ca816d02524994a69822304665f5c14c858704c610cc1cc44d780960ee4b3e84450896133c1d985a90b5e135c93e80730fea1fcc41b93952fae499409497d502d9135e6cb8d9b0a0a14ac87888c509ae30346e2938889cb01c486c804b07720ecc2ce967d087643a41f884e52f06439c03a850d08ea18143f687f321e2220495984e32d6e582c3ae90bb0e2e0dac29c87ca89cb01c486c804b07720ecc2d4967d06f6185431b806b09ca03fc080907f091a529430987050e22132c43d80fa89cb01c486c83b921d2144c1f8967d087601ac03a87ed0fe622049ca84e520fe1234a5280cd268605b409492650eb603f411181192a1d21ee04e94628fab1b2c35244d7918a052c27d926909ad181623a83f10bfa198c3af93e70c8e220c44e4585962a058c56c44d785321bac2fc87c70586161c2c1937104dd120e11c980281c3135c2c284830b0a03841f387d50b4b5afc7af40e181c2135e75781491ce103862c2807101c243243ea8f5681c30384241d7eb1ea9038633283e70bfa1f54a0583fd1112219c1c4855f0aa63d3c0f08d0f07ce0ff444488670712154444788d72fe60e1c448881b1116225c3f2888706e6012c2e08529019a4fa4210805d000200fc01e880508e64a3c07f84d71eba16947a680e1090605c443d82a52fb5169662981471c9203da26bc8052fe6181443d88c3105a16940e98647055a135c237528f82e605b41528339251d1616c338e7f02923bfa131c2630b0a005ac34c12905ca05aac33cf590faa432ac31d355111e5baab29c57d2ca54c1e2c0860b035205fc2df9306b01f361ca5d57a1820244aaaf3c5512ad553ee30682e08817502c7544071811a01c42058f589bb72ac412145a1828e022a2b6c3c727ed102e038984d1d6501c603898648597124c0a384fe80e301c416582fb9d7219a417d41bd8aa2371a038c1bd029201c41f682cb2e763aec75a81f92d521d0caa38ebe837b102c0de8e712be23d7a0dec40b1ce2102c03881bd0b8206141ba8f611a1e344c7a885fd0cca23e40338889110e5e8494b887109ba33dc2d0843d0ad906f60f0839d0c6e07e42c080171b0e093c0de8f548df74ddc01a839b0aa215ec30d93ff2bcd15b6332980f0c3e1bec35887df116a15b2205c0710596102c7578ddb05f63cc633286691e61376e1ce941488170e7431b8cf11d5e33b40de97eb1d7506f62c3803506f607840fc947729f65aa4a2581a927b639243668ab101aa182ca5d817f048616fc20780890be6030415b81bc80e3376c205838300e2618cc32d5c71ce1618e1f68c549bb742541658ea88817102c1658ddab0c31d0c31a57618afe5062ae2c4872ec1534e11b808aa7f71c5cba553eb8fde57326edcddb08154ae69fd96b09bb761347ac4dc58ed61a92205ceb3081639c41f68b710489102e738840b1d6637146ed856507da37048e1c6691d71376e1f6835d048b091403a4dc59ce23aec1f686651b8121de2bf83928acb07f42bf8dc48aaf05dca8e961904160b14700440ba1223abc03892b91ea90b2e1f695c4831f0fb421f8f6b0ebe21dc45784e280e3023403840ab8a1a04c4273405b80b607142fa4071a19601c47ac83752f06470a04dc493028e03da038d0cb29a63acc876807103fa1d3c02097bf27d501c68548f59217605dc02083751bde063cadc96b11bb60b3c038840b0fea1fb42b285571b3220dc438980b19ee0b2c055809a83230644176980ab0bf0b24c05585d88f604149f356cb839a5b2ac2dc37508ea6166aaa8f6aad731c7cb5c545ba8b63142c2bc00903e5615615681d2adab1c9425854d3b0aa024484a8eb30ac64ac4854886d10ca20c49aa887129a65b52c2ac0912195614e66e889d2c15614623a83a0b09f1b1c137584da90a4a52ad6cc1d03f256b2412c8250c3958ae301855b0cde58aa670d3a3110d18e62408131020201841f8933900ea002c3f687ef1102338444484e70c725912a1ac5b925a61a7ca1a583f82024212c1ec62b0e2960664dd81891395603634d8752b01705dcbc048ad9192603a0dec06b044606f2109c43f026213942408103115622b440588750426039a9e9d3d301c960166d58da905315e6e1c083d90c625e6c3175801824e03dabffc3872fb310947ad57cd87ce0f947ed5189821e4622be5c3311cd2047aaffc7370e9218a4aff53fd8d461a5c9fe439f887e0e7abe0c101210d5efe433941aaf27121c2989792ae775cecbc34df1821e37c2bd4c10f21e55e663a797f0af271d0cbfa56f589e2113a946d28d1b6d1cee39d96f4af13) (ReplayFast.packedGroup 6 0x10fca2a966caa731afca9c56258baa550ab04c2bb0d7a1f0c37855ed8f3a5822150c2a104bd57ae3518693085d57a60838fe8aaf755ecaf48c7b0f2a3322af4c7930f563222abdc7a70f4a1e3463f54498c16153a077c2932fed02e605c80ef289155e638e936ca66f121ca229337270d551e1bd95f68dff43d40878f5e85a31bfc16844ed89da0f82a9bc58d006a06a220bc7432bf5028e20b80bb0145514601895eaa7fb1afc378534781a6384299cd5ed09b91c561a583450e294cc63379281079a3702933c04b076536de9418db69fbf0fa49334e5f83f207842c080169c9f10d42624e4b80d6094c12a837d2de5372630495f69b533f7c42c4883910602026c9c8d90a4e19d26c4c57f1b0b0ee41cb4d458f021f12562c3cb2dd51a16167807301fe589231cc57f0c59058620f887c82bb0f2cb0e415982ba05840ac8b9082bb2c4c0ae8ac481a7034c34286391a9d35063378dc08c73310431c4bbb84a20954be84ae584a209546e48b971cbd18e65dd83e90c722b9401d8cec95cb4a14128825500fe53640948ae48c7318e46c04bbb9776221c5138d9e99fb0a24143827d051660125ddcd1119fa18e631c8bba9a4f349c4438a2697772eec6d44617913e0fa40318523020a11ecb75884b0c2e12b25ddcd9f19da2d361f4812d26624a1444387fb113e00ec0318523020a11eca2096eb095a002c30b884a8c730a1c14580df029a0a2413e8d11300a362431c811b2df607ecba88d8f2a9a361231cc639025a09446c58103169a01dc5dd468581a61a14698c3f70129349e9428809122d33a60fc8ce885ff0a1c145825104aa03d4abc82fe91ff085430388fe9a0755ec3f64ce984a6093c2c681ac8d0b362406981ff19da33a43428d9f19fb54dc6c04685850e0a2c06f814d19d209446a78d9f025a1a1449f8d8a99d333a46c095ab1a9d33a612882551a9e2974094813715cb03f42498da2927f0b245dd48ab84a209546e18b971c95220e94288872b3d0e865a5946881a70e844558ced06f601ac1298255127e012c01780351b0a220c291828b04fa0dec035825304aa24fc025802f01a61a8c0668ae5077259f4674844e95cb2b946d24ae3877221da441c28b04fa0dec035825304aa24fc025802f01a600d41278da3019a2b8c6c28ae50a5233f46d283b9163a220c58094d303122b7267ec37b04a6095401782890afe0e3c72783b3090e5394a364ae5806a1a4c144827d0b821bcc0f38ae1839a2b841c78adc95c70dec035825304aa24fc025802f019a0a2c13e80d3006a1a84349828919fa1bcc0f385931a063614570c1cd15ca2b842e78ae29a07369467ecda3051609f449f80d3077233ee29480cd19d3220c66fd26504662bb249fcd932b8e33b2455c08d074224fc6c78d932b8e33ec6748149115633f249fccdf1a22363c1be806b04a60954025802f006e05246d481f9127e367a66fcda31b1e337c6d48cf58292344266fc48700d6539468896611b5d22ae1fb962f19ea339c1f195471a1118e61648d8a87434d1c04695e9050e0a2c26781511b020e84674863902021204098851707ca089c9328cf519be196c3ae84e728a222aa66fc3750bf6337ca3c43a1890204c428b82171a62340c1d08d269a07133c1fb869d050e1a8c145804b24ca089c11982390f0235140708d411a0635243a1844f27fa18d43e385e92cf9340e3af866b179d085e99c81010006085a31cc5171a0618e4674562f9a0601c467a5347a68e367caf4d71b11121fbcae6808d1a21509e11386090cb14d1ea1380ff022e145c1f28d11268e01d2a9bc117284d2e5e24980fc97072e5c1768b82aa1f0464a13543f897e509aa1ac20700f1509e24682fe8d0b046c3a782070d09503e03b8126a71307f40f085812d520c8c00b52eba9721d2431a528f80960df4035967d07664d0c2d796e4a4fb07d43a796a8a2bf15f4a544e37820244e26e2c281051a0dba6d8c0cd1b33073402e40018002001cb174647889611142d485af0c8d36562a8943f098930363f695cc967f54dc02e41d9809637dc0ec81df167d2d0608896d4967f545ca69493b82524f1a49bc23324c921ee164919a8ee31f3c3e586eb0ee20a62324c3690de1191e4628531181a1a943b58e3684c74f248f340e181c2098c03897eb1ead18161e383948b0b001cb1344db877249f2070c0e104c65fac73844d78a7e57a2070c04b04c619941f380e10c6e135c06a97eb0a5203341fd888f1116224446b87e5112e206c02e81c516420ee47af81cd10f63d3c26d8649041616149758605028e3d322c2cb2107723d7c0358487294a1614094814702e23d341ad8103305a3d4a26bc263009619941f380e10bfa035429493a91112223c445889111ae1f9444b881b2fd63d74066805d167e3d7c0e68f4f10f6191c26d875f0c0a3d94094817106b6135c29c8f5b126e24ecb1344d78cca17f41f386470eba00d406a804b06f6185431b806b09ae2d041da92d3005e02e46ca8151051a50d26cad37706f61234a52854909ca184c14087050de61f1a5a0c3a716812cfe1dc8b2095b301741ad915e910736c4b3e487b8b3a1734b8283b48c0b499411c8ad902b62c5226bc04b0cca0dec30a863700d659f41d996d7268616740178649006a082c26b96a724c9136e33293a9111e224440d88d702da509c324426381c2))))) (q (q (q (ReplayFast.packedGroup 6 0x5c6ab48d69100e5322ebbb98811915641e2e086a10d260a2413e83b70de616ec5f85905877a15fc2fa42538d421a4c129824f034a005c01a8590907f012c41f5903ae2e434a941d42b25065192c80c50d2eb507a641788fd03d163fe0698d96b1fb082cb2d57a1a6c600441dc943b0c220e541cb840f282d53e61a080a71091453e2c494f8977313d49f94b9d8202453a5aecb9d16ba17545cd4bb786fe0dec2648436975b2edc5d58bad17512ede5db8bb90f3e2ed25dbc7a5176d38de71b8fb49f4f5e847d358fb86961df2c7cd8ef1ea963de73698f11eb563d638692a28d2b1a5421958ad820a62b2c79c10520f53e067e88fa70ac63e02c78c1051e9963be08790ccb14b0fa4c5256db87be5b6ac76c3dd09954c0e98198ed021e3dd2c76c105260563ae87d81091ec963a61ec863280bf25d402f802eb1cf25844b1802e91ef186447b8674b1cb17540f44b998a722e62c71c48d09895e3e027978e976f1e6c5db4bad8f322eb2c70d04b28d23d2abe8c17f03515a4e1eb84c6a3a34f6485d4bf9a4d217e25d9c5810bf12ec65d891d121852ec6390871f23e92eb65dc87a517592d865d98bb116c217245b14bb18baa2ec25d9cb65176a172c5d94bf38aa22fe45f94cd1824e5f4408e4ccf8292430a653d69301e92fe62e985cf13612fce4d98aaf0ba22a6a5f8cbf117f233445f98cce97b7129c2528a5a974b199492c4ba397b6171c6534b598e4a58ba5a9cb5316b22e8c2708bae96b313542698ba496a72d545a984d116b1563647c958d2cd9515609b850d08ea5152c6fc61107c16376291810f02b9636e29993bcb1b313d432b48ad915a559ac6bc20b31ab051c93251ab826e46aa943d28729b1634e1f7966d316210ec1ed9444b1a35b8c3f058cf94fe57e2a4ac04507de5252a20c6ed25861aec31653b7ab9a043c9db46178c12045c24681ff26b65334318400b87d204b4a20807f00161fec94288870c2d0ace1f4886510d24a14438888b2aae59b426983fa8333066415958cd8e161de2b66c6032d990576212815d2699632e1b98cdcb193044c16752a980d64aa2ac4c5232b12567ac63c2bb1bb1616e260831d0ead45ce8b994bb0e7a15f431a51738c5e18c42be857122e5611e2b1855b23e560e64058833308d084e1f58212a75b0df41bd83c4a21f458c88782c922b54b6e34692da98bf317c1728c7c8d331a7c34c8498999b227c94b93ac97ef0facc2d4bf58bbe19722a6c02d03061a7c34c854d30712fce2e58bf497e32fc46668bf30b8a2fda666c5d30b9a3332397c72f0dc52fc62ea85c90b9e2fc2c62c5e5264d471631e91c4b18719048e2c7630cf623de46f891291bb19ec46e88c111ee168c34186e2a2af431c8ab82c9238963060c4909aa9f30decaaf94f8903304b40b68819251162feaaf95da9a4f0fa469358bd8a465b745134df591da1fbc6fa888922e9514ea299622b1771824a5257a5820a4f2a985c13102024c2cb3f547b88ea5e94a3d58b9915a4ea2ae1c0412b8561fe1ed9712ac7b14bc20355ed8d8a4b7a6facdf50fd92f0e1bc81790fa108ae115808a9207125c24a94168827104c20880fa90c32f0c863472fac7a19ea394c7a105d20d8c430884485a71bf4394890305a51cb62e981892bd90ace159973e8d031cb4340872ea8e3093c159829886ab0d54a3852cd8f2a332a66cd777259a3364642579bacba2004a6c5645a9b22004b224b3f819a2cfabbbc75d30fd33a601a8ce8a71f0decbcd41db83b64e3a65ec06d2eed32ce3378cbc91ab235465958a98af262a2c5bc10d1b150a8635c82a085a30cfc168588f83f25aa2ba9c2ad2ea55836059960caa2b02f4c4740bb81765452326c3f10c9954f61ed953caaab181caaa8c50b16b1c2c1f054f3a9e65732c59d30b00e937d64388df4b16301143b694958cb6195c105859d29294cee1f4933ab15f0fcc0319285100a001ca6c57a586ea5e929e2c3ff083a4f1248bc889122e221ac56c12d16a9457e2b8915e91470e2445184acb15700cc6c458a98302629e2d89448b14b0ff4acc9340b1470ee448758a1a6c600446c455c387c6570ac4fc69f0b256276102862eb137195c53f93f28d1f1a7c3478432aaf3198c2fe9578b1330eec2035897889e0a3c16d5895817a03f2c49c3af312358cca31588f89e2518ac46d87f310231c2c45c11300e96226996966cb10f1d7427156efadde06a2c42c3550ef54ca699490ccb1072d9c85b57d9afb23d52c40ccd9259a336e66c8cdab0ff62049668cd930fd62063c687950f0e321a66dc7a119b533663d3879119b161fe3c68785190533663ce8cd89f0f0a2c351844e9f0b3e142ac855d1f0d194632881c109c961f66ce88a727365732c3dc11730f307fcba8533b8a1e0fecac6933ab0ef1544b34587586be05cac39cdf9099161c620783b0b0df049cb08586d892601b4b41586ba50607cac33c2071951601614a862c922f202c9428916afef56c4a52546d8022013ca368396afb71fbca1757d7828e1402ab0c48f09220f6c3b695fb0c5e195c39e9560afab508c5b9c03b16e55d56034978527774eecaa35705840e5bce3a295faa7ab4f54b3456e592764992b6bc4f52ea95b5606680d51635152e1f3959e8403045410041bf837e152c2dd56c3825a555ab17c0750fea1fcc9aa92b3275b4eb4310545587e6) (q (ReplayFast.packedGroup 6 0x1caa0cbd36f193d035e64f996918e2327c3d48463191e295c52a82b52c962f245ef867f194a065c0d180d6979311745f48c968667118c6474167995e327c63887a902ce117464b8469164e0ccc5f48bde866732bcb128cac82cf31c464f833302ce2e82199c8fd0fba32bc2348b2732ce1ea4154996502c60d8c45c8c4317920ccc63480b301e202240a6596785e20bcc5d08cb108c6323c22e84c30d8a659a0ccc321033165a62348b26b2cf10cc2078c96b2cb0cdc1b15963ae9231a44d58c42b2c34c7c31a595f890e1322caed4db076953fea7f808ab2b7253c4ab818912e9070632b81c10cb565662c6862e9933326c5ea85cb1931655e0888f52b2ab06fc2dd8381005d245e1f4891707fd53be19b81b3054a53baca9c6090cad611e8fa984722d115be398862c8ad715ac341856eb2a30a340aa594f8c1258e49d093ff25516536c9892a8b297142cca4c4252d595c9e28d9726b28f1544a0c594587d24d22b93c3e92e4d650e301936cb2833304661879d18f164fe96195a307354bde21593ff25ed64f636e86db075d64ee20e84708a9f12242459417072610b41ed93ff0b52153c00f83b2aeeb16c4bba5939806a15d69bb85870aea0e6cc9bd3ff08564ebca525935850609fc0aa59338c4a0f82c98c48907ba457aab8c0730fe21f942ad81cd2ae249faaafd55f317564be24a96c6b25b648c318592b8c061872c94d4cd160963a6c91820331d1649e398873d274164965f28a1ab2471ce43a593a0b2430f4c30d591f822a07ecba853858e0a4e12451c6310c5e1c5c2a888a2ad4f1d3cbe3862c89ef13dcb53591d83666152c8dc1f9048564663049440b22f0fa403f99159002289ac89c89f10965794256591183fe01e2c87c49301ed643602080590b96137254ec50908ea2a72c85d2b3111a5c6ac3fc86530fe60dac04c5fd07d26022c00c493300155662fe95589b6f08546db965ab20f555c40089c8b16f0a941b1588d8f721deac39c31906dd60de4328869120a222c2829174b0630464adf582b888a0ed2c08c48f07c15f0e20a96c6aec70edca4c404f809e16d41d956218e4a508c2129620ae5b1544a4040d78162035a9d9c60327655b361b587c6ad1f19bc53c44b9897e12e426193b4ad1718246dc564fa90a53229d8c42d276155663309280a92f0dccbe152a78a425a2a948c3bd072d399e39296aa9cab0f24b3e4e4b8c1214e49d385408bb7017423085da9c5f091c19c92911b2d37763d895f89b9f0aec3774dc385761f0c9fe4db586964fca6d2c36f28d60d1407c4d978d6a0bcc12d4d8b8d7e5d0a6c0c6c1292d0ade36082b704d935ae05f964e9ac322ec4234d53b19a4c6c3184d098e4a604267ec41d30ed33b6103811b0e9e61ca0c7c511031d33460f38b978d42363a351c7172d551a86688825584aa55746cf4255b1fe024424d98ff172e079c34986a3086a01bc12882550d4214bc243950d2b264634a10874f01fe20546688d8b1b6a04a4bb146a185160a1c0aa86a119d92e5e5cb8cfc99eb12f42174ce9839a56f25cbd8ff012633d2572c23f0f9d2b860f08016915705dc2b18603256260c4953886d05da5b3217fd7130fd9079e67698ff03ce369404882ff1a21204e942952685ff0bfc0668813021e573428f87f3272a05b46a781371b45204e145828702aa1a866a78da31b3e54945dd81011b010bfe1de869304fa0a2cb1e84070a0a14cc06d86f105fe1a846b596af1ac11a8606684cf0d4238bc1f787f9025204b445542ff8d2609f4378850504a2095406682ff1ad635ec08795cd276e1fcc9ca92b302da04a44098e072d5660dc6a948138f421e745a142ff819a1414350881301fe040417f8dc29027033428284cf15c204a4278816d2876204c72a92852ab12b86455812d15a91a8601d84cf04a2095408795cd0fe21fcc3f2939500aa05b40e28129025a17e42a8857f15ca58bc38e8b971b9d1a5e128825509265a3a129c51b2d55079e57080d31b2e1704350869305121a8c6ee85bb076e079c00d8013076254cc7258f8683cf1a842e082891bba16ec1db84070d2e1a4c13e86f306f6094c1d893691f0e13ac01a94e503ce164c5eb42538d4217041448ddd0b760edc20386970d261a8c0089533072e094c2c994e5096610ca129c6a10b820a246ee85bb002254cc1db84070d2609f43798d1119d25cb412981f5047e6434b1e974f097a1a74143877d311a35ec6848e67316e5492b96c6a10b820a246ee85bb002254cc1db84070d3a1a4c14386a3048208f4b96982b0efa14d4219582b880e1a4c13e85c10de66434128824f2e9e12fc25e981d16ce6234863572d8d261a8c725d63d08653776349827d0b821bcc1bd86a10d3a0a246ee83b717b20ebc1d98407046e079c7c3801b09d633a427783e10cba184a6eec69304fa17043798ddd0516036c1bd82890d46093c9c9805126d260ac0f3972d1c9629245278a458b922912c15c69304fa1704379828b01b62fc45ec8e4b871610145974ddd8b820a2413e8035320e079c5ec4cf9a90a4ab258fc17730552b86349827d0b821bcc35082890516024406980db19f203345708e4b0b760f1c5918b210b922c7a570ccf90b820a2413e803503ce2b846ee5907877a0a2413e8035071e079cc834d1181a6642c688590d8d461a4c219590b8126365ac84d285110e) (ReplayFast.packedGroup 6 0x59b47bc8129087653d213ad0f121ca37d4863837b04ea3ec4825810d187d09d66fa83d906f609d47a582b31fca19947f39713110e2d4cb3542b39bea0acc6a580d307b20e0401381f91f363e2c1c4855129163f54bc38889110e20ccb89942b1fcd09d606983d90702009c086973b2e2e348c16790691afe09d2872d0f121ca431c086868780ea1fb443883d906f60df434391e31e1601c426e92091e6b1674a09468780ea1fc443483890292154403a87ef11121fcc95983d906fa3cd4291973b0d0e51f49174f3581a638d4ae38d0d1e6938d61ec8381004e0df471a922f2916487a79ac3d90702009c79a948b1e4d43967b28df59bea024c8784fa187ae00ac4af82f7325228da7cec6cd04dd384654b89ad0baa2a6a6fac37d21ca571c75f4dbf93820b944dd4da7937626fc17689d4922f148c48b4da1ae26221a6cfd4f9104e074a69fc5d1071134eeb9294530b8e0b3a691cdf500e934561ec81fd32590ace1be8fbf07ae0accc1b8fdc992f28fc22b8465191f28f4b7f893098d30df48724a6594b62994621c37f06fa11a422e89332cf22962618c37b0861308621f850714d52fa621290fa972f0dec86b4b8d87de51ca5c1c5c107892d86035849131bd2d4e2948fcb2e2e47ba383cb8305ca0bcc5c640d9851609f406c46ff80da1234a7246258d2260320a9c153144a0f82193d913111109563ba95748347113cc369392833f067c0188d1516a6068c3df86250b1a1bfc0cf8c430026006464b83e11842101439896c708225a120d1c5510c5618942c682550dfe067c62180130032325c1f0840516a61d140d18031302a1c1c0928b0516ce31a47ce419f8b02163437f819f01220f220cfcc8f18622d4c398874504aa068c0cf80310032004c2c686250c561b0c3e4812700ea1fcc95994b5083a0c9c5f4951b31050c9e37f8031012a101412a8b530e8a049c3e48b97064e067c2bc85810c4a1efc11c8b612aea32842dc83a701de2cba647c551059e09543508c3116a61d14018801501fe044c3578d8d0e0e5332618cb530e621d1412a8031002a16342a88da11b3e4334b638d3f059d2e5e5cb8b530e8a09542c685810aa2434498e82ce972f00c42c08f5e96a7095400c80130aa218945cb86a107c22d4c16780311a7663dc6d08706972f16346c880190026163431283e118622e5c3834c318b1a09545a993290032004c31283e108e6369c38b90cd0a4a5aaa5a9c0310b1a310c5a98d15191d2d4e12a80310b1a2d4c69a8dbf1a452d4e2c680311eaa163412a8c43192e30c419380311f4238446108dbf1f9a0244c7b811f029e2d4a7d0c58d18861c1c708c0130c4a00641f04dbf9b4e00c438b8f5d08ea652a6d3c0311eca09542c6855121ae0e24437939b2b9a43ea383c707325d348687d851521e530c612a8c310a75328663885b6992f1bfc2c68581079130c637f8019002600442c685810c4a2e5c64b83e1078a13ac1da46ff833e1bfc6508255006230c43a287bd1a4134fe07f86af092a5332690c12716ba1f263e4810d02223d6a621c0310d423482618c58d1886363c0cf86ff064e15e42c08625186231c42db8d3e98871bfc193819f0b0218943508d3f1b4e310c6384da78af2160461885b69a7f51045ec4d3b8aa25e42638c1c125fa195a37fcca104aa00c400c80130b02189438b8da71b7e1bfc69d8d3f18e11bfe28283e10dfe11ccb554dbf84aa160487a4da79942095401885810e2e369c87a4c31802600443128c312d05369e7af850521fa11d437f96aa9887004c31296832c76310a6b0d90d11f1310e009862518865a0c38396c699633fcc6288ffe995f516c1c44cad8f7e373a650c2550b1a18ac2188ca1080e3064652d76b2195328631585291835325e36d8c8f8032004c3128c7187c21c1424796c6986330841d84c2589225b1a138cc25186230bc3c68c2a84ab09c400c80130c4a095425a840684ab1d0c2c092c304e2067c0188019002615e42c686250d860f8412a93ff0db62f646d342718d8618942c0858d0026334400885792dee30849ff86db04e130d6a34904498631e4c3d28c34984b30c4619878f18510c9e2c68b970e061b640d180310032004c2bc858d0c4a18ac36185512d8e30941f0849518e236d49ff92f90eaa0c9c018811e98e31d143a187b5024a49d45b390b718d31abc1678f5284ab034c69682551c21317614685bb14fd310e009801107621054a724c258db263d41f04c218dba1c1cbe14be9b05a646c3ac45bd8dc214ac64e45498b7616f42a487770cb52f7e2cb81f90b212e8e5d18ca091a70ee4a1d48c1a68a51aa13bc543118221f413b88d297931c0c35d87b10ea50cce3cf833297434c54cb24af58e121d6252acaf508ca11a461247c99b7e655c7d0472b812201c22e9c4932fad075615581d52bc20a82252c25b1ac249aa199c4a10d01099e3d08362833302f4b7a4197aa8623f43ee88b882cf18aca0140d7995e31c4154816718ba035c47d882d032e0ad4610833305c6552c652819919620bd41748ba118d228d413396e70d1a2f7c0c285d32e92546c6214199856a0b8caa58ca5055258040cc973f17422f7c0c282e70ba6658a199cc2102ce31740cb8caf193e12941909461066512966108caf02ce317406b88f5116231c464f87a919621f2435490c706160c7c6348ba1094a))) (q (ReplayFast.packedGroup 6 0x10c1ec8f4b0c6133ce1bd837d077e29325cbc3d90702009c9fc870326250c060a9804307b20dec1808e1b172e2fa6b1c8e24972f0dec1be8e0f0db60bf62cf86671549054e021815305fa0c066688d1485fb07f436b86d91a91054e02183d906f6054c17e828505221b5c36c8e132c7238943358ab5155e1e441b78a2e85fb0bf4021830103fe2fa24b1c043152e258c5178b97155e1e4455a870316524c146ae89f8972f5c5435d89f927421c246ae496384765d044d8818913f10c066688b9685fb054c17e837d2b910bf61bd804302a633441c083d9004e38d49fc8f7928ae258c180835f05f90c061ec837f0c5e3524381932085fb01cc3f993950fea215438b806f0c5631a418082fd24f2095c16281291afd258e1bd804302a633441c083d9004e38d49fc8f7900de515cb8a86bb27421c2408680750fea1fcc42a939519e635744b1862b1afe04a493c4f798a4a14b48f24e3580de0dec0a983d907ae0dfc01086310c5a15f471a8f79086a14fc265811d18a602527bcc3d706f60dfc727471587b20f5c15d871506dd3d2e11f8d0d9a1a2acc557879d145d38d671a80429beb37d45438a8b0f322a0a71ac06f06f663bc09389810e4243326facdf515661e9455c4df58f3e1e6c5574deb947e294c3cf8a4c9b8b14149a44d5d80860b944df8a150f2a1e9c50c972f142d33ce38b804313760c044fc87950f4e27fcb9789fa93e727cc3cb89fe82a7024c6798cd102a533ce1ec945706f633cc6ea96391c4a37ac94180911ab935264eb89d10f1a274a0a9c15317d30dec7aa49ab9a921e543d38aba82a7010c1c0837d17d2054c5948dc50c5626ac38488b32aea4e8414686bb0b7e378e11e85f29b8b34fc6e2823f145d371669f8dc50f0e08fc51c4dc59a7e08fc51b4d3f9a7e1e543d08abc9a7f2ad43c58ab282a70f645f4804302a634fc3168ab3047e28bc3ce8aaf1a9717a45264d3f82a62fa41eb80272bfe31a4093897882a72fa402183d7004e054caff8c691a7e352c3d3812712f9352e31583d928ae010c6a592ef0d8e35fc93d823f14661e945124d7f87ae0dec01580fd024e256c4af910f0476656a6a5c04307020df46a48231047655d42f98dc50b7d352651c878d146534fe634862b07b2515c02197150d764bbc69f973d024e257a69fc37b0f2a0d7c4ff8aa322c6062411e89b682a7010c0a9823f14361e845294d0d9a1628dc3cc8a329a171e9c3d08ab882a70f6431680430bd2101411f81530f56340e3d38a8682a70f641eb81530f3e28da657cd0300e931a61eb837b005603fc63494cd239604248924c6987ae0dec01580ff0226041ca66912a97d3010c5cbc3d906fe18bc31893210e0627444eb87950f261e344e089c72c12274a4b1c12712a51a1e2e589cc80872e5c343910b0d420f64021862f0aa218c44b18381004e31a4686992327f22fa2634c3d9008618bc2a8838910de1fac94a8c6892c7258c2e0868718d2010c6fa83d907020dfc0138d491a963f9431786310aa24c84c9193f90dee1c2438190c71faa3e6c1c48869138627444df89d71116177c1639787238a27324b1cdf512c63a2c7f086871fca352c6a4837d18d2010c1ec837f0c5e18c49c785512d8e1c0c6388caf1fcd258e4b180431385258e1bd837d12c60f0a5f4d0c731923c9a4b1c04307b20244b8b97c70c5d1a1e3438c6906f6258cc268f0a92c70524343c0431bea0dec01680191f621a1c2a885590ac63f84a0e8f8a8d0f0dec6fa8fb1071221bc3f58df518d24a5474542b3859203a20e8c2b312e1010e6fa8f6500860f5c01581d10d0e10746f1868717d22e5a343d333172d09d639d974a83a3422c08081d104ea1a1c87842b3880a258a13ac09103a32e5c02181fd2e2d010e11982750122010c68581d10566431c1bd8d3f1afe412c90496b10fda2db6942887116d935fe68594690b824eb2683c5c107020dec6bf89af0ba217545498d07154d34fe13a80910086342c0e882b3047a38d403987f110d251a469f89a29c6b0dec785920900e6276cc1d87ec8087342c159827501223d2c13a8d0b1c6a08cc04883d90cb20e041be93270b760a04146836f275a268c50d804313b53d2e1ec837b20960bfc0394e359c6a342c1598275218e37d41bd85c101226384b1188730fde5ac271acd0b056637d41ec837b0b3a504c32c820b045e38d42e0946931c23c2c1f78ea5819a595a71acd0b03a20dec6bf9469240935fe1c0837b0b92172c2e189b31a0e26b269dc5c90b9626ca691c3d90cb22a9c11785d5135d342e6fa82751d16342c0488f4a9a170acc0e88d0b0fc24a22685cdf507b24a14438971316da3f9a683c6bd17bd30fea5596b083a30acc13a90c71bea024411f823d046628bc4d889e5187e010c7a58e8b07de29342028a8302c605a43fc40438566431c03987f110d21fb494281b3066e0a940868d231a16341c75283ef00862124a77882728b20742691c0730fe221a4a3497171a7651640fc9020987f37d41bd8fb125723c2a159c37d1bea3efc863810d00ea1fc443482b304e92d4e0dd85be856702441be837b23c637d47df94692e2e51640fc917a84eb431c6fa837b06fa43c406990e504ea3efc8f19057021a23bc16781490aa238d213ad0e51bea43c41eb802b07c609d4ac283fd1e96221c022979b250a21c47ee96c32aae) (q (ReplayFast.packedGroup 6 0x2f945264d0786fe0df468342d785a20b5c88781530eae0c9402189d30f4e2742887c2d721cb010c467c07d1a192146365859885af0b4416b8851123e233c494c31f2e29233e48f88cf13fa054c4528a9f136a06244944e35917a198c473495f8d7e10ba494c37b212122961c0837b1149247e0a9838106f6247c35e8e350b21247e0168019293a06ac467cbe514a5229635e859890a3275416bc2d102a6010c3ab82d70f2a0c944e842d785a2054c3ab83250d761d4438189d685a301f40a9804312be247c494897d05a21e8c3cb898113061aec381875085a324a44be82d1293a255a168c971125225f448f807d12be054c02183d906f60dfc14e90e513021d5c35d82e3086e1d44b02896705ae1c244c186b904ba256c3ca90d3219a41ec420847b10a212b416888a50c06233a872c91f20af054c021837b1f3524a603e895f1252010a48fc07d12be010c48f897d12531e9c4bc491f80fa257c021891f12e21eac4bc491f80fa257c71c8929123e12f44b383d706fe0df46ec82832726116c4b54e3980860f5c1bd837f1302132c3ce897d1b871afc21a4d4988b629c262ecaaf156a1e1455949538f1e2aba18dca6308ca2512184cd8f0e7501f603e823f13a101f603e8c5d1c720c2411f81530eae010c6a48dc3069614bcafc430998ba01f41eb837b0056024c18d8309063a03ec4a94e39ae7a01f262ec07d02a6010c1ec837b268e415cb1c8c5d0d764e843818f7898bb01f4021815306f6415c1ec9639268e0e041bf8c5d06361cec2a08dc298bb08fc021815300fa3174c2d8dc3938e1e944e94c5d87ae0dec0158c5d299a254e992895298d30c5c95b407d80fa5274634497583c20b7203ec23f008601f44ba431587b20c161a38e3880fb0c1407f835b02a6010c1bd82bb1b86443c82b917b22ce47ac296831504160894113836f208e046403e9130862b0c540a983d906fa19642f292ff21c9459e021815306f6415c3389166a2f70f64c3982311c71459e1ec837b005a00641be8239048219640d292ff1c22459a887cdc305761bc49fe868d2a1a63ec021823f13aa1e1c4eb4f798472196a6e1c305062a370c7bc83d9221e178c895c2390cb1443e1ec83d70056101c049853b0472049c08f865b060e13cc07e4f7982a6010c1bd90d306f6198c86a4dc38576010c1bd8f790a82370a82bd0570ce2198c8f65057a3d619ac9034dc380862a2c3c38a91069661cc4e349cb8c32272a182cc5d02a6010c1eb837b18d20c1499289810f3e25c46e184cb1f374334691c71d21a50c1615d8c5d07ae0dec01580fb1b4a0c14c6398f912a531a6021823f12e9317600c823f00f125d64ea894f93a61e644e8468789e64be218ac23f04820c540a9804307020dec1be823913a2253c0488999137225d42db868718d125d61ec838106fa317432c8f9b06dd253e4a7866d0ce247a24a7d2010ce647aa18ac1530086348c4a78319062a0dec120897505ba415c33689d0a1cb0b741bd9057a2da3846c0c8998929f348c0a983d706f6006411f8079129e0da4120897517e6373c97686bf099663e25f9cbf31c2125d61c0837b005a00642ca859104ca06924a7cd2302a60dec1208979129e172c2e885d512ee25d44be86bd26013f9e9948f549fc31b1421a4f9b850216ea7c5c9f90312424243dd0bb10f644a27a5ca1b0bd2343271ac5e914a538967128abd0f2e2a2a712c7a30f162a426a5cd4b1a1934ee69d837b1b2137d622c8a6a9a770dec69d90b699eb1b1467a4d9786ae4b8a6aec2bf144134ee6c799229a470dec8684d0789de1132679caa70b9e2a4a62ec3d907020df462e4b979a7633cc55745c78b86171c4d849638db21c0c9d0459f853a365a1b8c4a112e10c061bd837d1c1e167c71242fd86f60df48e4859f239d08be35e859682a7054c180822f19a20df41c085b700860f6401382fd172e18bca45862d03f207fc1b889631a0e2a5c2e285c7155e4bd44d84d078b86341c2e492f51535258e02182fd19a20dec8e69203233e426c8f98fab12c6044c31f928d00e90dc61ec8153060208bc6688b970c5e07fc0fc862d00860bf4013838129160df42db837b06e200845528a931a464734901919f213647cc7d58113306a01d44bb91fb0fea20dc091942b18a64112691cd070b9e4bd45534b9787b2010c0a9822f1a4618c417e8301172e357217ec37d070216dc1bd8e0f1c360bf47124d5d82a6010c691938f1aba35fe016801911ca4c7c0d24d5d8086054c6a48d2387020dec5ef862b0d7a3d2a679c5cd136131a6901919f042a4112117c15306f631a411790d098d30f64a2049b384fa1a4c377422f87b231a42ce865919e6172c2e489b3045e274a679cc690b3a0f6432c8aaf0b9a26c411789d098d30f64b1c830102a6010c1c0837d18d233cc55293270b762fcc14481c1152e2e5c52684051be933ce634830102a633441ec963900860e041be8d23264e16ec5f981c119e62a6c5cb8df5080a3572691c3d92c72195c69195fb172e4a7a679c0430f3217544d68b97136931a60a9804307020dec1be8cf30ce631a481f942707864c9c6aeca510baa268a634c37b06fa010c0a9830119a233cc33991d707b258e41f780451aba31a45cb8c7098d30dec668838107b258e401393f906fa475c317948703fe466c8b38fa502ee31a4ac880749abb) (ReplayFast.packedGroup 6 0x298c4a28d071a91129e1688043094e247c69f80430f42598c52682d70bc640ea48fc3210085129e02184a706411a761bd837f0d7e0cac71c842e8d0f150caef44a785a2010c3d08d3f13ca264c6838a710daa02b42538a970d7a5d0c0af8944894f010c3d08a4d17ca26c4a4e82a5036627e40c48e2e86570dec1bf84bf12bd0c7e1878b2885a3010c1ad8d0c84cb010c1ad8d0d01fe010c3d0802d003224ac618949d04ca0b442f485ef152e06ac53189f913620624253909685a3010c3d08a4c84cb03fc4958c3105a20b5c13242d19366527407f892b18620bd402187a306b62f6c85e90f505a20caa16bc37b06fa10141df42d18dae01f4021838106fe389497486bd14f615642ae90f731d2425a132c0430f4628fc51d8a5717c6341c498845b1479054e1bd837f0d9a10da03ec04305ae0c7c69f826501fe0b4418f892b00fa054c021837b1f3628da191c32312e90c7e18f82d10dae0e041bf869d05a21aec13280ff02a60f5c1bd802b0ea61c2407d90b7020641ea186c32314490b5e186807d0d0e0b5c51b82d104ca03fc0a9804307020dec1bf892b17620cac97486bf143a129c866468785a2099407f815307ae1aec38189630ea209f46ec42d785a2099407f815307ae0dec3438d8b099624a413280ff061a0b443438d8b07ae132c1bd89fd14ce0bc485b90cd09462a2c16b891e8d0f1a1c13280ff05a224ac82b49299252434a495c3d706f60dfc6e184ca9253010c38e837b21991a1e132816512950c861908ab30f562a2a190c7a10f462a0a186d49d05a10bae1bd837f08690b46021807d05a2343216bc3d7005603ec34380f685a301f402182d105d6093c363896313560b5c3c88ab485af093c363896304ca03fc03e81530086006451c878f144a0b5c03c83210eae28d425e892b08ce287216bc02b04ca03fc1eb815305ae03ec1bd932486131b141bd837f085d0bae03e830d13da0bac1bd8431143a119c22c892b2dfe287a175c07d04ca03fc1bd8309216e0bac7d08a02861b0c3418fc1530eae099407f837b00320c7c0a9837b0eae099407f83d7003200ac07d831100f263e248fc37b01fe006418fcfe703f601e2186c04306f60c241af90b686130e041bd837f1b220c22168c26500fa0e041bd837f14660b4418f89fb05e236446c7830c863f099403e8a3302a60e041bd837f049e0b5c50b82e71b220c3639d90b685af1b1c384830d0ea50b460a987570086099403e8a33125203fc1eb837b003200ac55789ab24f603dc1688fe7062201e2168c37b219a03fc1eb802b01f663ca132c31f04ca0b5c168807d0086247c68687a70f521304541491f863e099416b82d10086247c260892993e62a1a48fc31f21c9233e6868042863f233c13282d705a2054c021831f09822f24191c9c10f561e54548431f86460c7c132807d02a6010c1c0837b005a0064a4e81ab123e1af43d08d0a8647010c13281c513520c8a467c8cf04ca010c1688929063e247c3d0807d02a60e041bd802d00325bbc35e8d0b9a961642467c265008624a4191c31f123e1e84887431f863e0adc18f826505ae0b4403e81530086343402184c106461b1c98788ce863f01f4021831f1a1a0c7c13282d705a2010c2608d0393e6340c54149f38f561ea455748cf919e2a443c88a86919f1ea43cb8aba863f233c18f89a985a20b5c2608265008635744d449c1956a1e5c54149a993621eac4d449298dae0b5c1c0837f0d3b1cec13e8a20863f233c35d82d105ae130418f855104ca054c021837b12521a746e98753064a6062494c6bb0dae0e041bd837f0e764e845e4870913e606248b182e5141a1e5c50c48cf863e233c4fe8a5312522f944da492984ca0a740a9804306f606248b689292136178c5598aa90cc653da494c0430cda2aca467c31f04ca010c46787a106f63e2a467c26500861e848bd431f84ca0b5c168815300860c7c1c0837b0982233cbe78a7b0f522a6a467c8a514f61eac54b431f84ca010c18f8a9f0f422a5a18fc04306f6054c2ca807d04ca22946858d4a84cb01f40a9804307020dec132831f0b3216543618f4a863f01f4514826505ae0b4403e815300860dec517831f146e343430c916d119e26840c489ed12522702467c07d32490c7e2608a250f261e9451c8a33119e2f22132c2d1005a0064132831f1a460c8c19281ac863f0dec021807d063e28dc0a990d30e3e42da691c07d04ca010c6868d23293a467a691c02d00325cc218fc2d705a201f40a980430982289451787930f4a28e45e48a3284cb0b5c168807d02a6010c132831f09821b0c3a98a250e0625d651c8793145d0c7e03e815300863d2c51b837b21a61c7c1c091cd0b221af43708a3284cb07d416882d7023201f40a9804307020dec18f897504ca3d2c2c84975946e010c01680190652069498f8a330f0a49dc51c431f87020decb33832312e90b5e16882d700fa0c7c51b81530eae233e19289c0863f01f40a9804306f635fc18f85951452348cc23431f86f6010c0a98d7f22ce2ec403e88cf114a28a48e589a103120c7a8e5c5ef1435233e0218717119d0c7e4e0831f13d935fe021871700fa3434021815306f62ec438b949d00fa00b400c919f03ea35fc0d6519f808600b400c8f4b143617bc0d542d786f6010c0a98f9b05ad45ee88789b0a2cf45b438e9168a21f)))) (q (q (ReplayFast.packedGroup 6 0x196c4ed864106863f8cbef922c8bef0a9435a82f3131e099a2eac30b14a229343de804313c6295c3ca825b14350c2e4d18a4d005a006436f85d50bee17e4521830b14a619fc02187a70f1a286c52b834b18d21cb64f7870f8356630233fca4d0f061ecc33f8a570b6e23cc4738a468617290c52685d507b21c5c05997530c3218b447e87dd0e1e1eec50d872d0ee227bc4e18a0706162ca2387ca4d14ae16dc0e08a470c7a49822fbc5f7149a010c059878d14a6295c36186ad8d42258a2fbca4d134617dc50d87c10f76294c52b975311e6243455b823913b517de3c189a3055a29342ea838106fe1a843878a530d861ecc52b833b0d5a23f43ee83630bee649c35287330faa27bc42889c28bef29341ec86db2c7217dc735863d148d1f5617186c305ca281c4e1862b15e91ab637186ad132628ea387c35b055a1b7c526838106fe1c5cba9892b0f8e23d447e88430fba1dc4503870f25d21f5436489ef14760bcc12e492988b2119c64747df8b820e041be86930d8624a43ef49e38d76272e4b189c184fa5bf22f3c38106fa179a4dbc24f0d8e1a924cac99514c926ce38186bb28cd26ae47b8309117d26a650f8457143922e617288b92176430c42c86652e510c8e6818a2514661e94517430d86460c32231c6b914ca5bfc2314995950e115c539446388c637d24a9c38106fe4dc435283d700561c2439980fb0d5d1e4e4a987930f1a2a1a4a9c9531505264e1bd837f19e925d63da967a926b1b1449a49718d8a258a49ac37b06fe130c21b47df87020dfc49a8bf30db616dc36192f28b9b1e343d28a908b6f0e041be81c10b6d07a60f487df156907a632086451549075e15681b50b9a07a40eb4455899e1354268899508aa29d2473c8bd0c7a239a4afca670c32298a428c1a110a1017e02f8980929f0f64316954b0c6125260da9854927b2acc4fc82f3145d24d65cb89af154a17545534933926606244fc861913f924ce4da8619136107061ec8019004e0084015837d0382655432b422f8bd208ba494d3271251017e0168019004200ac02f861912f121461c0837b10a11f561c0837f049e1f52498c33505a524ae36b86d90f8d17ae2f58aaf125317ac55285c5152d17ae67985c30b922a6a0cdc5eb0335247e1c0837d16a5179e0dd85e70b751ae653286b908ce119454346b9927a1ae44a448bf923e24d445f8932923f247c45f845f14b5247e535846514b1233e48f88cf14d611a4539491f927a252422e893491ef0f5c1bf837d089a4e4c05e850088ab0dfc1be80bd08a9233e230845f150d22fe22d84571279099613280b3146d066e1ec838106f608bc35e819b0c62164245dc9d51396274245ac63f24c1211e19a8728908304dc99e44d389a629da3efc63f15551e2631e89e28ee30a9419a82e904cd1d862e080b30f060e041be8cd30bba18dc52188f70ec51c6619a82e906c508be1c0837b045d0d0e1a198c28e2b0f6c9a8431585160c52191c50506451ae62318c428adf18342b7425d8d72097234ec37f30211a1e2ea991c8b8f07f4b8542d786b60b5a2cfc79519b508a61f5954e83b708a40ed45698d7632b227bc41509ed02ce38b80b2894f60543b84085810a4b82252c0672aa90c861f798b086371994a1243158506609a16bd77731010a7e298933684bf08fc4ea41d587020df4c6240b3808602cc190823f129d02ce19082bb0dae07541c0837d01661c541b78287051a0d2c1a28315274252744ff8a190b7e1a9c35e82ed14ae2f9414f40b381660c8415d81d507b20b8c12f82d717ca178c2f4949d0de21a9c346829f069644acc46429f956a26dc5558aa313fe186414f81890949097e190825b847e270a059c0431bd601f419082bb0086075412d86a106961b5c1ec83d706fe0df412f86f52cf21bc42f1868d31f61dec27f865901662dd212fc32105764ff419082bb0086075412d86d706960dbc03e86a11a2a0f5c262831b1506129c5ed897130e6097a253d0f70c3219b453d85e921e90c6e3cf831a864309940218321119e099425389ed0d6a28bc50d82d717ca17a42e085e3134228a4515829f031206d430c8686894f52744674321944a1e7c51742a186f60dfc4af425f938e1e7c4e8425b956a1e7c5484247833616520eac1d500861d7462e878d0f0e2ae20eac043005a006419084a705a2091ca4e825b13fa1ae437a96090b820754529425b8086129c16882470d661e1c190802d00321bd4b0485c1149a07565f285e303560752123ca670f0e298a0eac04303aa2a7c55989fd136a2aa414f81890c7a239c45f884304bd07563ae83d90cae1b443c386f913f22a5c4d88aa5048e0a7c0c48543036a0754b7f8a7108121f7c42088b504b61c7c2b441d593f20a7c12386d1128a0a840ea909f10821d840648848894f129c3c387891505129e559879315150c861328043146e1e1c5174265808609943ae8d3e84cb0d6c0218d0d04ca010c253832114a617a416b44a784ca010c54f832115660b4453386b714a60b5c5f285c10bc626d4a4e8aa9054a06d44fe85430312074caef8e35104d0b461bd837f1b8509960218321094e0994168869d123e010c3d0838106fa34fc5318a971a0e49bc3598a4d14e22a945f286d50812171c2a189b1293a27e412381890b3e210442387df11761c642b4491f80861e8435e97431a7e) (q (ReplayFast.packedGroup 6 0xf5c1c0837f00561f2c26292e901fa1094728914d27421dac0989250866b109420e81290d0210ec02f802707b2074431683d706fa131427f921b087e4942195c45715050bae0598027013209940a986e505d5017e06a80270166026413281530dca24ac1bf837d00be11349c9828b27421dac3e5825f8a6619fa02fc45d00be074404c8a2f0c3228a202fc45d004e026413280b302a61b940e8838106fe017c19d833508aa186455192e91421017e0e8845d04be02cc013809904ca054c37285c1125607443c183d906f60dfc1be86a127421bdc02f8a9714da117c22d819714f6297c1c285e3080a1edc21788691526195c55185311116471443183fa80bf054c013861914e205a40b2845b1506017c195895e88bb009c04c8153146e252c53a845f08b62a2c53381650656260222ac38106fe0cec19a8ab525d2285202fc1d1004e017a0a9c0270132054c13242d19362252455241d1804e065c04c8265016617a40a9c6810f9d02ce9d6819681330f6401381d108aa1b24316868102a6026405982d10f8a08fc45d82410472610c8618b291b4d115617581d085a30b440e840998d02074401383d907ae00b400c8a8b08ba2ae435f82bb1566065c9fe8cb501321ee43798153155226d447b8abd09fa195c2f489fd0356115431e8a9f0312462a22ec0270d022a2c1bf837d08ba29d4b3c846888bb1a04013845d151511a6234894a8b9b0dfc1be84fb0899054e1eb970d0992054a18cc319281d097e4a28619128107460e8819706460c320e8c02703a21ee4059825e89470d2c15d87b906dd0b761bd82dd0b2a17321b8c37114ce26042518a8a86e32f6c1b8896683a31a040e844d593a62714233892289a70f6411f86308647101433a43098bd218b20e8c0d511ee22fa021c38106fa17ac9938bf2804f19fc0138197080a010c362830c808719fc0138197080a0dfc1be80430686258c145939301b2233a021c67f004e065c20280430f6a23dc0e8893508c626520e8c67f004e065c20280430f6a23dc0e888cf24e20a2c14b809312a5074647b81d112fa11744b540438cfe009c0cb84050086135435683090cfe009c0cb840500860c8c26a86c50e9a1ad2184c67f004e065c2028309061b035435c4027ae7a1aec4e58027008619fc2fb830c804f009c36b86c0867f26a4512425b9306256c4bc833f12ed009e0138a210cfe096c350872d004e134c37b809101262f2445a86bb07ee0f5c3c187bd0e66101cb8b86f311ee17042f184fd0faa22e45418a0d14fa0cfe19f91c49173144c7418f452faa3f323eac8f7152229a422b8a7689a7134c51040278cfe1f541ec83d706f6009c3de86eb2dee101a3eac25b1792010c3ea86818bee19fa12dc67f04b617de202819684b722e4381825b13821cb212dc5f7008622e436c83d90702009c19186a103364fe4c91825a8bef22e438186d905420e041bf87b50e861cf4c9392e90612239c3718dcd0bee1a0450e48e78e8622e436c87b10e8a649c1848e03084a299245cc8b90e62239c350872c91cf22e43a183d706fe0d0c47b830909fa1a84c93829724e22ffa45cc04309aa1f54021459187020dec2f48590916b0944384872c90573b447918d271d411f7e08190828fab5cf4186479384865224371472d8dae1aec9d046e39b7e26fa360c38106fe1a849b846b592ea1ae2355d26f0f6a090a354c38106f65f3a340c68112ae0b9c4f5468185e20b944ad467f832e19d61bd837d078117de192940e8bab0f5c3b584fc8b9b384484d44d58f262aec2e68ab489a71ccc184434386461f34021433386662a44269899686670ccc4c884d113190cce26a84e114d50c2e1eb88f709f90bd62fc891f0be10a861c0837f136d096e1ec823f0c5e1d5a0e9c3d703a5075635482a917421b8a0e9c6c9176d066e3618962832f074c51f825b143629343d58043032e1f2c3e686bb14ae0cecc0a840707020dfc350992726e21a9437b87090e66281c45c89ef2db226aa0cbc25b03a628fc50d8a4d0f56010c1ec838106fe065c52987cf03aa1854316819b0d7a268c97482a5140e0ba438c885b11620ccc3408a3b09360a820eac25b03a628fc50d8a4d0f56010c0cb87cf14a60e041bd837f03aa066c35e8591114a268c97485c10bba06141528a07148e1c640da970910b907560cb825b03a628fc50d8a4d0f56010c3e78a53070200b400c837f06fa290c30c81d513460a942e882f5148e49bc4ed83370e52281c97486c10dca1cb217aca43149a268c2e883d90b3a17d44e1823313b6196445a41d5832e294c526861904b6074c51f8a1b0f56010c3e781d5148e170c11b89db0d5618fc45e88d90ce9065e350825b1436074c51f8a4d0f56010c3d88a51302a0e041bf896326e21b1c3ef89ef032e2ca450341d383a608f44e141d3949a14141be89a3061629442ea8a5301661e0c3e187b71436295c15286f906760bd42db81c1148e18f42e581b5238a580c91491751222244c444882b11be219c0e992b10ce90bd61858a510baa294c05987c314361edc52b833b0df2268c52682a50f060bd41338859121a2adc3b189db0c7a1d8452342f5949a268c2ea8a530616294405987c314361edc52b86f9067617dc4f786eb0b821e0c28283d9005a0064010802b06fa0b8c17a9715129e270cc7381a100ee290c2fa86190ec2) (ReplayFast.packedGroup 6 0xdf40e987c682fb068400c802d03520cac2f98d87004e01f41ec838106f60dfc1be81e902fa38748ef916d26e23844b9f82810b7e196ca4a8227208d05f60d0832b1b0e006401681a9004e01f41c0837f048e093c363974126e209a40be82b513261352123c1a10656361c2f981e9003200b40d485c1004e01f43c1837b06fa38444dd916504ca374c12393a10dee1c24399916922b6274c48c89d7137e550c16388f3121a1d94a3d8762848f068400c802d0352384413282e30d8a1e4c0d0802700fa1f0423189d283d3009c03e838106fa1aaa0e9d26f0485070e25091f4838300844e681a180860684013807d080a0dec1bf823f0f9e3f8418641a18cea010a0cdcdd700e505f6127802700fa0bac3e740a586f60bf2010c02102fa0294021802700fa0dec1bf837d1b1e43446c890c9324e45cc03b8f550336141420297df2195066e1ec862d0afa009c03e83d706f60dfc3e78e4f06310086013837b0042434a0bec25f038208f45cb40a58042009c03e83d906f60dfc1958d8f1b22434cc9380d50c5a074c2be90cb02fa029421b417d86fa009c1bd90c907c60f5c6c7807d1b22649c26590cd06e2141400c934932223d52052c04306460682010c2dd0c2a009c03e878307020dec0108aaf13a221444fc82a3014a2e5caa188f5108605f435485990d92298c12e823f127905f62ce861505ba008455789d110a202945cb89f9004e01f43c1954311f620b40c282d0814b010c1bd85ed048d008616e804306f60df401085ed0789008616e86150602010c0108239046607a40cd83230685008616e861506021aa40c286c3172e1674013807d0f060f641bd86590042214411f81f503ee070c052899d1342266caa189730c7e06dc47982e505e2468c7d788bd29da05f42d141c387b2167432c802706f628cc4fd89e70c7e0bd48e78e2127420b943848a16814b06d4013807d0f066154413882f117a23f4b1298e513b21a0c31f85a2804300b4010859d03860b7430a83010d520614013807d0f06274c4cc81e91372090c15681b5033618fc343836706da275c17a88270532029464a43018da61674013807d07b20dec016802119a20a7c3e287cf0db20dac11c823f0cb2070c4e989d5133226e44629753055a06d431f8b29014a23cc70f89bf067a21220e9c043080a074c35c42dd85ba22ec013807d053e2b9216ec37b04be009c16e83011c322abc4e8829f047e0d0c4b88462860316746f189d085d71b1c4b1834285bb185418086650c7a18fc12f859d005a006416e8233047e08f44f089e905d617cc4cd870305421c3c4ec42dd84be16744eb89b90db21c0c11b82a10be60b72195d3ad00850c0666880430cea010c17a840502a60c3217ed5eb06190bd601383d906f62fa2175c043004e01f41bd8e13080a605214fc32300850996013807d07020dec1bf8dd322c637549b8425f8b3a17aa0f4c38106f600643498c1d0b3107460138d3a83831704013807d07b20e041bd837f172e18c49c786c30e8a06740e896390382649c3da92e90dc637ea0e8c02700fa1d1418082fd324e094412086e283430f5c26481532d25065ea0786e280bf07a44f281e90f1227a2021c0431476065c0218a3b192e2934013807d0f060f643e187b70f7a286c52b8a530676068496e89a303a2291c32b863d0b96580c489805f0fad07462ee85b68343009c03e87bd14a61edc52b86f90f86286c19d8a4d07b20dec3168a430c32068490081d10ec2276c32d8641240d074652b8a4d004e0f641bd8a470cae18f490341a1949a17042e185b7148d065e4948a5082a7009c03e837b06fe1b1421b87332741010e1bf837b086a1b2435f80428167477c21f91fc80bf009c1bd8615114a270c11f81f50342286c8e782f313dd010e618802706f6017c0a980431c3602ca0a9c05f186217c436d80b3804e01f45218a4d0c32294c3628733013333449d0405f9862009c03e83d929020dec1bf837d23be29445218a4d0b9e480417a829f089a5e7c8fe40278d02017c013809904ca065c3e785ef0165017e0e88027013209941c0837f06fa02cc0a986e504be1a043e592e9066a59e4175833f054a017c5388a7514da211c505405f804e026413280b302a61b94495805f04be1a040cb83350d424e8437b837d06fe59e41758675067e0fdc1c087cb25d217043c1832b0cfa236c47188b10fba108422b842508521c9c545442194ce1dc4504432b8656298a19ac099004e099434087cb0166054c372892b06fe0df435093a10ed6113417588be84bf1a0401389b503a226b4358825f130a02644d089b1016609940a986e50f060e041bd837f032e1f2c2f192e90b9a26bc4cf89a70da6150c12486fd05d22114484887d0812115212fc0b3004e026413281530dca0dec1bf825f08420cd422ac4351349108612f809905d6287219ac2a50702009c04c82650166054c372837f0d021f2c974805f12561e0c35093a10dee0cd421082e908aa1c64358974688ab07440b18a7a8843009c0b18a8a866b058c50642778ed64e4c14593a084bf0cd422a8027013209940a987b706fe0df413b825f089909de2148421084a017c0a980b30b820744013809904ca1e0c5388a7514da29dc36886f9032e1c9c2f1890914de18f413b4455883a04a402f80b3004e026413281530dca0f640e8862d1256))) (q (ReplayFast.packedGroup 6 0x372222fc01922bd117600c8e5888af0064a5444558032245221bc0192d8110be00c9368885300643824421803257da1f0c01925410f6600c929c87af00641f0402f803200ba1e8c76d0a710e06c1c87fa86ff124ca57990e86fb082c0f7437b8c125c4a1b8d2bf10e250f480e9622866719bc1994343822e0284a67433f885a160cb34433b8b0609ba076d5411002559a004c2c9090204eca6187fb101620cc00480ec866b15449f2418db0fe4ac2006c00d07a220940c6432191d2221a0f5c6090641002600481ea8667618c9d9432b8e260b7a191c4750a1212b218cc4250a365872186c83730650c2e00c937700d60e5c1ca857b09724ec497b424b8032182495480691b92092cc9885a70c5a5204c679952861319c438f970711f10c060208487270e14c4a228129087601fc996961685fb1b6cc1042f583f632a2178c609284e58e42d3824a85d707fcadb42dda9d2140a168c34b0f6a57e2155c041250a21c4b2d901d09b906de99c81b72da262941558d9e856b14140e042adaa2e53fa151c1f91cbe623c0f082271bb50a866398752853f0fdc444888710ce21c41c484dd07824fb213bc3c1293d09a601881ff28ae0784b5e930684cf122421596a284cb121caeb425f82ee180cab1951c84bb006494f95fb00d6089ca1392a92abe1c1497e952f05260a04146849500bd096eacc971a84a3044ca03424f8ce21c74290937d07fd092e00c860900d66534a4542198e4a187c9c697b8814f00ec1f480632da662941fe95fd038e072c4448887252e20cc942807f014e0d04401827b107a08640bb86032c32187c30e86fd0d62155445b8377001e1034aa442478d221262117c03b07d2221c44592850fca50320f4c1a9002e060436686a483a7092c12687d0837706ec2f092fc83a30854b2341c3a02a45948b7954122b507063a197f50d0a0f6cb9641ab8ce64dfa0b1d7512e1a59a20acc15902c6057c0ad8ac883431b249f041978e3a19c40be841d032e187c1e683d307fe4f0c2544197919a4d54959888f158a12a20bec6712cd2154431197ec82a7562c6f3410b854a099a059c5dd25f9013e146804f0f01026600c93f3316a1df203ecbd725fa2f6202fc15129fd010e20e8392805b4a5c4ef402b876e0ec4a3683ae804f50dc1cb40218cde4d5a00cc02b00321a9c0218021004e18542c8837b06fe10d400c802d153e1adc533402d80321acc0594027804e01f4010805f0f6e00b401580190d4e010c1ec838106f602648fe862d0c6217a45ef409980321a9c04c405f805a00ac00c86a700421b5c021802700fa0dec1bf837d00be10149a383bf274217a42b791fd0a6210bc8fa842714ce02ce3588a5e80bf00b401580190d4e0084021802700fa0f641bd87cb06160aec8fe83090de500b6015805f07b218b41bd837d004e477c267801906fe113421f802d14e9017e02180190d4e00841ec822f0b225c44010802700fa1efc0d0402d8d6229b200cc29f016600ac0108043004e01f41ec837b065617a4372862d032e026400c802d021647f40a9802b02fa0dec1bf845711c2257c02f410b87b20084021832b005617a4316802706f60df4085843f23be144c0be410b804e01f4010832b0dca1b5c02185e9032e026400c93a10dee178c2e0802b0f0629c453a8a6b14da29bc28386190a861c9c2b3885712110066059802706f600641be824f1c1656ec70a8dd3087e042a04cc19700421b5c013807d0baa02620cbc0210dae009c03e837f06fa113413b88f681670084021837b06fa17bc1e2402d8056008436b8043004e01f41ec837b005a00641be85e90dca18b40d593a10baa02cc8b6916522d610fc0a9ca7114ea186453640b3804e01f401086d70dca4e842ea80430bd20dec1bf810b086a02ca085c9f114da06244d340b387b200ac316802706f60df402f89330165017e53d845714bd00ae0108043004e01f41ec837b00321ec43df86bb03422ccc19585e30cae00ac1278e212b76017c6e982331c2100ae01080430656178c2e0802700fa1ef43d888f7061622d43df86d70f060f5c1c0837b06fe00ac1be872d26e2054c37b8733117e0f041fb81c100be583419980fd23e244b485f810b04b65b640cb41c1804e01f401083d90f62010c19585e30cae1ef447b830b06f60df48fb91e1184247fa0d0c0210d7622d436b8043004e01f42c8873103a218ac15086e282fb2a0c545861914f50296b6592068043010c1ec837b06fa05f401081c1014a101431685df077d029601081a1004e1f3c03e4021834205f401081d1014a28ac0e1824f04a227dc1728a128387008405281c314fa05f4013807d0e7a0f5c1bd992712c61b749bc8aab14de134470b41c380420294553817d004e01f4021837b080a264c9a38a61324e1b7422c8a6e814b05f4013807d0e86010c1bd86db324e4d1c20280a4834305f4013807d03421f043a181d30db6070a0e9c02700fa06843da817d0e861f0411c805f014a0bd4c9341c3814a649a0d0c4d302fb008402181a102fa179c4e6417d86560684010804302fa177c4e6417d86560684013837b005a00642f981a902fa22ec8b68e1103a6070c01383d906f608e432d920713a2275c32089b883870ac41bd802713aa01f41eb838106fa49bc3dd9843296e13144e281c3138d074e0d0817d065617cc013807d0702) (q (ReplayFast.packedGroup 6 0x4ea44448887113e4a5c9429541223e080422d919486370f8c1ba907120c6199418d85232dd6403c4448201113e4a5c81c845b88b633f45a045b79ff6441c86881b71d7109a61f183f704d2161c5b5841d0cfe01142db85230016567c4448887113e4a145a0928b04161b1c07681f703c25144ae480ff323e610caa291228d8f4224c8f90c48cff161c5b5841d07c60fdc7fb85232b3e222444f8b41095657242e6d91f1fd109a613485cd0a461aac9d48887250a550485285232752221c9429541036e3aaa2e6c2690b6f43e407690aa84d33fdcbbf8ff0840b0d0c04b8d3104d21734102867f220908161f182052b3e221c94285b72211173613485cd24ae19fea4c83f7078d173687b82058b0e00c410294c7311e397c0f09389156209acbe8969884d3571c2e68eb904d24424bc38887250a16de2db8ffc8b9b571c790826924b64194b388887250a55048de426987ee09a2274c6350e7a52e2242c8710fca179a04bc08d012d116e39299210cfd10f61008eac852f21e47ae4291852e0a440a6937a8687003cc32422982521d74274417d80d6118a0bdd5411ea1025e1fb80711ec5016629685171fb9003e02c8229001e1b1c340400f8b9a01a406984870d02003c04b817b00660bd4ae39767110e4a1443889052d86555cb368531025210ec9bd850327622ca499f83f72b923b5438f817c82f7018c03484210bf6121c267863709360f8c1ba95c72ece222444392971066212c9428871120a5b0caab966d2c4614c4094843d1dca05dcb0c82c50e024cfc2429135118619c40bd861c812f01a421085fb212200cc17a908f1d520f8c18083092141003e36985cd0d02116c03484210c22118c24383e301a60fdc007803305ea033494a87f90fc204a4096890526f64ec4baa839b078e505c1a19086801f011403183752342033494a81770ff21f8c0078129025a025c8988117321d1b4e03484631d75116e03484cf08b517362e6818d831a1b1e022979b2b8e3ada2dfc80b106603a20c6c5cd0d8e06342df46c780d2118c360d5c71d751ae609690868b9b1734abf85be8b9b571c2e68eba8d6f1824a4046adaa9242922e6c06908c607fc046929f22f23a7222dd09d08c64262125c6092c72092a114c45b0d5608a42e6952b2b8e3aaa355d5c71d7917861b897668b9b03b484641b78bfa0f8c3329567111e235cbf9940b0fb606da22dc22908b644242e68eba88b70164114845b0bc2173475795c11d71173694495990b99178675e83e3019a1fe409690d52b8261ec8aa445b84520fdc1c195c71d7a0f0406a97671112221c433887116da0e1cb36845b1641155e096908886e32004b614229ab8e0fdc75e80711d1906d64448867032f1d3c103941a80b317840cb80590d561ab411481b52b8e21e474141b58aae571c1f18e770c0606d41b8876d1d151ad61e993e68aaf011400583f71ece21e45138f83110e124c9428871120a4a2cb11854104161674af9422980b21aac2f081970aae08a2358c725022233322abcf632a563d42114cf8901da3dea0dac6710e3a5c1cb7540598bc2065c02c95c71cdd016635686ab0bc2065c1f1837500b2089cae38e752b3e22244438833110208a40da8e728453227c1ba810508f6164411493e70bf63a0c9d38e8a836b06d474184752f6506d60a384930aae39da02cc52307ee01c47448d431f12351c02097871112221c44595c3106621c43f280cb018a137402c81b504be3e62356c5e1032e571c74046ab8bc2065cae38e868d53647c84746838c061a0a2f5c5630bd516deaa090b08a875b0c096838083a7019c0e9825e832f16dc2e585230d02571c75485431d5e1aa4c8f81972a564ea444492971a123b8a0cbd91f0a460f8c0cb8725022259acac4869391121074c3b8ccc8d071c940199785072e10742a8936b1681065e2918efb1dc6180c0cb8683218e1a4c85f46a9808a002c3548ed32a563b02354c04500163b04022800b0a46180c0cb86831daa3b34349c76d06e3289c1b888868d0b4454a9696b68d07018c1f1837508ea221488a45439d52011434185431e6636dc778468380f620aa2a1c8791e563bc41fb849307b217ec51388870a860dc2340d5c70ce919fe39293828ceb0234746463f883a2d02311c08d1fd5187eb1d93788bdf097c8df45b78b6e5e1c44488672b8e3aa49588eba8bcf0104ae184dd00b24b941c445b78b6e179cb3841b7808a559c33288872bfa4a140db95568bcf222443395c725623c8a187c30f048517862e598650bc217bc0ff929f0aa20bac2f585e68bc317842fbd5c71d7117860ff83e32efe1784019857f0b335d441cd863501fe10742cc45e1811a571c2f08f088bdf07fc94f85510bd657ec361871701a6023430480692f0e179c6d088892ea215dc44f80ff0baa582c83545ebaee65e1a2f3c08d0c125e1c6d08ff08bc33a541f1959f110e4a14aa08ee48b9b14a494a85cd0805175621485a28b9b2db43f045cbab8e3ad22e1c5a7289116feae38ea8853f222c3f283830082528c14f45b7ab8e3b722d1d63925460f5a2ccc7172b11164603295808b0707d4c21456f83fa1ce4afd456786d60da415692f88a871db42a08904803300645b044ed803264ca26ac019270912d600c84b489a700646b540b1803202c2268c0192551128600c94d088d3006427644638032) (ReplayFast.packedGroup 6 0xf8c1348523211e58ac85140ed80de0e7400589c911124a5c44f800f07c6566cb5f831f212209a4354400f84ee0a7c109827706e2011400796fb05b25e6c07695ef06024222076c39d001e0dc413b830901da4212184c0450426003c1b8979b05b25bec13b830187c6420c83c90770602180c184908a801f084c13b806f073a003c4e4866f11124a5c83a855b325641da14fc08d1fd1084e16c827704260a7c02095ef21110a7e13b9087053e0e7413b837100d20fdc23184dd290e15448418ce320f50a7e1ce82d904ee01bc007829f20ea5b2c844429f84ee421c1ce806f001e0b6413b81ff253e154483a829f20ed0b66753827786e209dc2e685e70bc25bec0468fef28a203fc1f183f706ea0e747f686032d760b24184848120023fe416c85c10cde5afcac395e71fe10b6604681f72df60e747fd80ed270e035416c80cd15d1179e037839d001e2724acd8887250a5b0c31145cd8bc219d22c3cea911563aaa13bc27704260dc475d8587011a3ff22c3c3e32d861fec3fe928510161f9443a888729925b7c0d5909d2212442cb7d8301218642c441d90fe84ef07fc10980d306e20fdc1ce827709ba02342c38feb1d1a5b2ca648fff0fca105c44581ab2001161e1ce83f709ba07fc2e096c30ffa4a143f28875110e5b7c0d585870e86105c1e386311b6656c4bc245879d7e5324850427784260dc413b85870b9702342c8ce8d2be23ffa2c3c1ff00d20234231929f1fe245e47fc427787ee084c2e0839d078607fc1b880692d861ff494287e510ea221cb6f81ab04ee358475e427780f6118c30495fb082e36e40a78b05216a2184881421386e201bc1fb839d068609dc10984ddab82505213bc3710d820fdc1ce806f068609dc2fb44858aba0a7a109c3712df6430c01980d3073a01a484391051b5603b42c3839b0a52084c9dd90fe86e301bc1ce800b02f60dc2193ceb52be243e218fceb52b36425a0bdc06f07c60dd41ce8327063e002cacf8889011a1214843907700ce180caa4962708e619bc1f1959f110e21c49428889252e17041fb839d1d4e3fa484180412be2585cc8b817b087604a4281876d2ad6422c2a89822890b02341f1959f11120c9c1ba847b1a4e3ff4aa48fec863f0c9c18f907b08f60f8cacf848511110c9e19395c71d4d0c9e0ff83e306ea019423d84dd2ea203fc29183272b3d150e6588e8c89bb0c7c0468d271fe112763659668890b0dd435690d2887b0c84b8d431f80de0e74005831f06e3420418d96c30ffa4a143f28875110e358475a431f80de0e7400583e32b3e33ac33a8d271d4d0c0e09682c9020603a2155d0471d2a566c80a429f80824ab43f1881f1bc109a6291866f08b5095e2a89586836f4a5c0db41eb87c601bc1ce800b2b3e33ac75d41b78c061274aa441a983d608143aa418189220f5a076c0312df603b42c381f703c22b840d497d11b0206048d6417b9ffe5b0c84440edadf600c41fb81f728a25be407f82770d821a04076907b214a150c85b40ed82f606dc076956706e241da0dbcef31da6150c77d417b836e42cc84485432189045611c87cc812f0d5caba400b8686025c005811507ee01ec04a4163892653aa08ac343012e002c7af816307c6567c1a1809700163ce41a180970016058c08a817b0b0e221c4388889113e148c1f1837507ee078411382570b3a137473b80670c065524b13859108e63a0c73981471c0a022c00e803927b603dc1d2831f2d39095e11381e10b0e17cc7198b6b0c7e57220bdc88b0fca221c4388889030a39c443385230c6e179c7aa41158686025c0058f391116225c443887102c6148c1a18097001618dc0c281e105463a1c26e817b0b3a3eb42c385f316d61b7c08a41638686025c0058f5a822b0334c9d400b8b9609a42e68637030a034c14f811502c60114005852307ee095c1e3868284af4214c8f90c082c70f8cacf8889110e222c43388710fca434429185e71d7104560fb803100d20f8c0f0816303ee148c08a8111144e1c940f08889110e214c66692850aa24a2c570820b04ae606c1214115944e0aac0f081f700620f8c1ba8889110e222c4339549250a21c43f284732516555c1058129048610f485b811501f203dc181949a887b148c31b81850bce10f2155d78703c207dc022800b0a4618dc0c28889111e221c445886711364a1443887e52516082c121835b090a610c33f91351d8a19c438e87af0eba0aaa33fc523030a179c753448591161f9444388711112219c76185e722490a7e85781f70b9a172c134803100d20f8c06981e1053e058e2c3966915c2361c2cd841d02c607a4acf867f04861044443845505550a7e2e582690b9a011400581850d8e0a7c34290a50a4618dcbc38eab215a221c445987f09091b1e1009076853f3b8c8c8829f2f0d17362e582690d8e02347fd81f72ea203fc046852307c6161cb34841d2b3e56244448725113e3fbc25585cc8d8f0234bc381850c6e148c44488871116219c43887e51d1a179c7f8467f87c6567c444889f0a462d0421e83e32b3e222444f852309563a9a2dbd78b21990c6e0468ff684d317dcb5e86c0840b124430883d682f75e1c44587e5110e21c444488670a46179a04bc343012e08141348f3906363d8c29193a9110e4a140bd431b9fa603b47c9426984d216dc18d804521ea148c00591070cca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a40368609091a1344210800b1bde3fd4a3c804500164a14a6c90e881d3002c83f800b1eb217840d486af024a170400590bb0c2a18dc03a87f50fda20dc94296c31fea089caba92752152202416497e701d22e245b483410cee08f446c8b5b107206cc10e45e18c1217842108487001642ec7ac8107023a1bdc4a88955046608fcaba895d262e0b944ac45e1801642ec9ec8cd1073a04743878705044e55d493a87270e321782393c2272aea1344035860900be1adc3168099096e0d5c1cd801101151c6685d83c3170a0b2443d915d2e8a46ca387ccd105e21c160058ff500163d6400590bb020e5a4487447019e8251a481f46fd840a4c8494f46f98f4a2e5237bc26f0d9a1d2426546e3840e5c0236ccdb50cb51b4e005887923cd1b2e13f95f88d8f53648f346ad91020bfa2f3c2050b450bfe0948089036e139a0d4c00b21ce179c0d486090d5a002c83f82ff285d1ab62f381a90942002c874971900e503e609380f88353002c87581a90bce532c00590951eb207fc94f800b073a01ec6cd8f590d8e01a401986ac8d8f3acc67490e88d83011400594d92d8645020d4c1a90bce182400597830d6b0bfc03a41a999a2179c00590eb0d82002c7ac806903fe4a7cafd85510d8606a435a90ca8d83002c36090cb001642545a58eb28d8307f4304800b1eb201a42b7929f219615442c585790b461ad687488411d65179e00590eb0d6a532c2f3800b0d8242ec08980750fe21f9484a94c91d65017e11386092c72509c035955f0cbe173497e82930502017a360c6b503ce002c1ce81fd04ba3fd235ac5e70016432cbc194c4873f0fac1cf454d852a1a6220cc4990a9a106401746ad8c12557c65c83d68d331a6424c86910b2d1aaeb7994b08d531a641eb468588d20262340c7b32bf1091e21482470ea919fe66084051955197e036953107ad02ae1f580aa8b9f2d8c5af85cf16c918fe250877d028a08ac00e80f48c47002c7ac45f79bc23e422f5d5051eed0976a1386db04b9179e2f0800b1e72024c7fa45e1801602440468f588b9b0a3497e8a7e8b9719bc5d2400bab8e002a2e2c0711d7916deb2e8f2a8b234ddc0f3858d282a0c7c0fc81e1301e512a2c7c1491d7515d6ac595f48a87043c87c44dd822642da242c22703b60784c16836906ca0bf415644019d0639dc41d8e7282c701ac01a816286e31e0c29f4343890e099429887470dba4ed2199c49331750c9e284981e863f10aca3b431b890e5fda0c0c60d03010c2638e87ad0f5e17140ad86b50c350c06213841f116d002ebf0800a85b3140c1ed865e85574e1c132812908766224aab42778ab6277a134c6650cd63f9212bd4290cb107ae0ee81e50559070e1b397ee836f1d74aba418da69a3d0a0bdc6710801029621d9886801f240cb519416801739c4005800f006206da007c0a5001e0e7403785cb0685029600780a5073a01bc1a180452bde3af402295ef1696427a007c25703d6002c046817b001e07ec13b8ffc801f05ec0058257073a01bc1a1800f011a02940f58617205e407c2428ea082f702940c6800a814b02340e1800b02f6095c0f5839d00de0d0c00780a50b21070e005817b04ae07ac1ce806f0686003c052808d0556185c0ff8276814b12341ce807b04d20b643fe9557025203dc00a99110386029478342d990ea5b7c86a426984d207ec86982778e9e57ea134c61721a5095e0058117001d07ae03783e3073a0d0cb5f839d00de0d0c30a817b0b8216540f5808d055507ae4e4888710e2002c007848d07ee05ec1ce85c1078619bcc8396230252167407b801500f208f45d1417b801600cc0bd81b783ee5be4007417b80160e74037806907ee0d0c2e0800f091a61ecab583c72f0a50dc2a383d682c70c2c2ba83c681db12f431c400b80160dc4076816321ee0c6c022979b04ee0c9a005c06f073a002c1f196bf00de0e74005866f01da05ec2db8f0082f703b41ce806f001619bc2e083f72156180c12b956a81db09a403783e3073a03b4005852307f605ec443928510e206dc0f58ceb0cea4454b6f8eb709421aaa0dbc2d907c6148c1fd888710e24a1488a96df0d56434c25090ce81db09a4076806f073a002c0db817a85b302347f841b793922224433866f07c60dd41808559070a06dc16c430187c642941998201216d0b66b5f90a484d309a4076806f073a002c0bd83e3073a148c1fd888710e2023416c8ffd2996150a16cc3e3073a148c1fd888710e24a142e080d307ee4454022807f2cda5b7c094843b282a08040348dab221243fc24982050a0655ac594858f053f028407e426981da01bc1fb839d001627240bd88890402227c94b82692b91084e24a80fa81f32ca407c40ed842603b418d421381da058c10983e32b3e222c3f294c90ce9084e076862282c701bc1ce800a81db01bc1ce800b02c6084c07690f92d963ad2076c163001e4cec0768277894243ca076c0ed02c643da109d09702c703b4037839d0016011400783e3322e567cbcd95ef110e21c4b3695c71d7a04a421d95c707ee058c2508eb682c7058c87f40ed80de0e74005866f01da084c13b90972a7e433213bcea90bd63aba109c06f073a002c022866f2b1a10ec4e48889252e641c09495ef2f36003c1fb8213053e09dc8c3429f8ab664ac855427782c64612109c00f323e27244449297113e) (ReplayFast.packedGroup 6 0x4f1a07cc0a500be03e46fb806b0c12089caba926502520d5c199852304b90cce11392652aea01ac3048ce709f25294ae687f10fde21a44449459254e3c2a12ec0d32b9a043c3f687f10fe62024434939528b205bc78194a5013211cc2e396ab217e1c5c174862d27a2197c76640f98a36029407c805e84a705dc039934904a61fd207cc1cd00d61824113957524ca0d5c07c94a508e613e49f985c7217e044cb5592fb0e2e0014a90862c81f3089c0e685c10792392c5ea823d183502967ad833308ea14241f2825d00be03e4025971b110e22047af85ab014a654a17fc2ff24c90cce02f80f904ba01ac30482271cc6196c9328fd709f213eca528e54814b02941da43278876138a12ec0f900be39c40e6806b0c12089c19992650cb609742e083c92cfa10ec27d85232c7e3ea212ec3570252529427c93f30a46171c85f8111167d094e1e69446821311d428483e5044e499417f88af111a597207cc05f0c1239c407c810904a65d5c7a39375031a3cec10583cd284605dca23886c84a707345a594590aba21b4411958f1e7504263048f3d07d200ec0848fa904a63eac9ba820b1105094e01d8a79255a19cc3f08fb1250a63f4672410980760fa4304825b1f564dd41059909010103e6738805f01f262847af40f99e7207341f48f712c6d017e02f80ab21b5017e38281090da60974aae8609044e196c17e942700d6034c055805f0b5a148cae6810f0fe64acc12991db19ce1ddc8f181eb055a0c9c8e480f90e42381c893432783fa5a6a129d4a50c7211cc351405f844e034c05591dd04a6148402f425d8da60e8411380ab0b820734356825d291e565419380390b4246a2356c0d30a46017a12ed1db19ce478c03993110355017e03580ab0c12529412e805f08e607f431687172d56044c85c463f8156437a1d0c0ab1d610cce23a850907ca089c12d80392e36022c356888684a74884672922a821302ac7ab833302123c3482687192432094ca3491d884a71824a2581fd0c7e01ca084c0ab1eae0e84a3480ab1eae0e84199860911de40f482890090c72042423d871704a50e8619983a101561c647f943a181563b1c54a8e9686670ccc05583a128d21574bc843a19e1a0e848264333afc602ac19984a100e60a54ae74719807633e2387c3e52691108e01d92ac827f04ec28495a6827b0dcc01d80630a125c6cad38889111604f409f88670fca0e1c1c496370846072c0e381872b2d096e12d92ac8e0b02ac7ab4701825a04dc8414077825a62b403b8bbc8acf1fcc95993950fda2204087813707e6159c6ce46d387ca5742363cb2930dd1b06c9a946a8d5f14b428b92268cef15448bb433380da485c19991d88c7f1fb440487f5106e44e48e98303234d188ea8c975a8acf5464c8043a58832126420a978e873f1af437943278aba36f416791a70212446a18bc6731b810a8e97e865c852b0f941f4904e84af222444f832683531824ab083d683371b845914161852a17343be8c70824b109c0b040e9abd23fba055c0ab011a01a40058609024a06a46dc84210c2e42ec7fa800b01d10496092800b015602347fa4125815607fcafd8069253e1b0c66886090ae21754175800b073a0f040928db92e0a14e4218851d194a3232092c0ab03fe57ec034929f0d86334430485710baa0bac00583a5015607fc092800b073a0bac1e084312ed63062092c00b217602ac0ff95fb00d24a7c3618cd10c1215c42ea861701d31b043fd880b21d241fc41d90a88157002c7ac80ab001618240748db903520494055860901d236e40d481e103f25aa472f831704861604a0c949d0caa5252074c0ab2996334400590bb01d204940d494872cbe15442bc858b0e6e653cbcb903e824b532c2e082a30e0103a600590bb015607e4a65860901d204940d48421290e597c2508551160a4f64167887b13790496055860928ad03a600580ab2996521c6f78551059e1b4a055c6230c1203a46dc81a90b8207f4adb8cd1001602ac03987ed0fe24a14438886904ae1c04113942705fa55d42d6819b1c0a1ddc092419b8016066ca1183a484af18246dc81a903fa56dc1f780452aae4a2c094820b1c960e7c2498256873f0114005867728461b1a092c56703d6090a055c60901d236e40d485c103fa56dc668800b024a1c04113942705fa55d42d6839f0c1236e40fe8125035256dc005819b01560e9677f943123cd04960d48cd10c120fbc02281252b9a1fb494288712aae4a2c360812904165f1472586590b3a0e9421d84ff07ba123c37e439f8eee07acb4d82ac81571d740fe800b2b9a1fb43f888810fca21a40559299038a0e24121855106960dee72686348157312c76480ab1e31066e0cd86ae824b002ca6a913e81d3002c7ac8125035203a40368cd1001618241bd839f0c7212843828227284e134417e95750852169c24a8b290d4a1cf4093863e8e0b416ca188e98873f049400590bb27c60dec0d485c101d21c04a1380f90b3a01d43f688710d5e0e7c47891e681f3089c0a380f88d5f002c9188f1720b20fac0209475284d0dee092837b01d103e624980f92ae919dea6c923086f7002c85d837b27c601d40d486090c721c5c250800b0fda1fcc95990e910e2002c7b5960b1e2d0dee03d81a90b82002c85d867706f651e233bc11328d24792092c1250c45178628c9272824b)) (q (ReplayFast.packedGroup 6 0x125461b93210a8a1964105817d07d200ec04087fb0ffa227c3f292ad23f60c8c8f9417da082410cc85832281d7034c03486092c7207fca728df9085218bc3618755035215441c180eb0d321264a5085ab121e1054208822532a617a41da868100722354a1940eb8c1207fc317855107122194942886d1046034c034963929ca37e421486c30eaa06a40468495186e4c842a28659041603ac7ef8157a0c6378481440eb871221ac9598717064643f45a58ff880ff089c38c92652aea017e1ab95f8804b009402f9094804b017c05590d900be182403f85ab32a629fc1788d2d04c63d0416686ff062e3dbc00d8025262e3e441da81572d1603ac85d8fc3059205f2166c05f05e23f04178805f00fe3e4473f82631e8200ecc508fa52942082ca11886d10ca20dc94282cc85e3098c03f805f05e10bfe01c83b485e3528410598a10b821cb477f919b163e40fa131ce6300fd042661b94e480ff025403f80f999a203e203fc05f1eb2017c03f8f17012a1824035804b044e134438c808b2aea11cc78c812906ae026408795cd0a1a171c3fa87ed0fe65aac85d883711024e5493c8ee905fe0ba40bb83cd03e101fe02f807f0212098c03987f10fca0734b1b8ff484c7017c113957524ca0d5c09494270b6201ac38c81cd00e61fc43f987e5272a4ab4002927f0aa2098c0fe837a84c71824b1c8cd121764f8c13194a501324a7c316873d047a1ec461b81230b9d042691980730fe64e5408494f320b90426113871924ca48ec094810f279101fe02f807f1cfe04247e2407f80fe334407c85c280ff017c03f8f588213516443688230aba17da03fc05f29825574919405f8156017c21b909280bf017c06980ab00fe042473e863f05e202ac30480730fde222474b83e90b8251a477e86390e86149c78a463f80fe02ac0848e7d00be5a2c77b8ee71e2218fc6e58c548c7f182423183d900d63b1c74b81ef3026082c3398ce51e2905f609d8986821301fc738807f00be05f4a50820b3142170437f968b0e5a04220bec17d00be01fc069968b0b861ab4bf1863e8d5b1824b1c86ff08c6121c36987310046006c1059703021216242bb86ad0e6e5d62084cee502123b1231fcc411d39170ea60946880ff10dc055807f1ead10de04a817d80be034c07c407fafc602ac02f807f02fa10dc06982f101a6182486e84632c72004c012863f0c7215fc3a487370736170cad7463f8c120f6403987ed10121fd441b968b2332472481e8303224d10de06982f1041d05f6bf1817d00fe017c06980ab00e61fc43f284370c7e0734b1b8ff28847413c2119220886f01ac231872723b505f603f805f015601cc3f8886928b248840be946880ff01fc02f43178c1258e41eb84372ca61ada03fd7e301a603e418b84630036009407586d30aa2034c18b846300360094075968b00fe0734399d49125f51cc636984630036008c24386092c7255d432c87730b621ab43a485890d920f2426284ef07611b4e23180250036008c30496390c5a1d2439b98a70d5b121c35284450762106c21583c881d71824b1c94a10b560894ca98315076a1dcc9348b75088a4c842f985c326e501fe24384630dfe182403987f50fda1fbc41b92851012222407583e900765904b358fdf00fe141410581290a02339432c84ff165251041d38a4f140a1e948ab40eba01e40b481c810703de0b2410580eb19ca149c8394317862e01cc3f887e50d5a0734b1b8ff88d5b01cc3f788890fe21f943f692850c2a18dc19983e9007659047ef9637268201fc10581b30396528472e8e5b29f2364a199d043314241aa18bc33328d103e630496390dfe01aca1382271cc61c6426885b124ca55d4244845729160d5c2c480a582a202f472a405f80be3aa402f909700be3d3c02f80ab21261b4c02f955d04ba03e484d8317014a146cca2860920424a9c1ec88892fb6400a052c25d19ca082c0528ce50416182480883d90b8e400c0f79012862f017c12e88ef203503e6a5098a104164054052d9151fbd017e02f80a501f21ab418b97e31e3d0c5e39887191d360fa439983171e4d1cce30483d91d9633942e38eeb041607bc77c47319e426284780872d9cc651a2356c0a52fc61ab2394c3e512160fea356d673014a03e4356805e8e0b493c48391f08d5b1ab42948705039a1704304963901a61ca439690410e6241a4a2086730dc22ab45fd955f047a4a7a398cce52052082c129472d8c1201ac1138ce724ca55d40a384f9294a47e47d3958b03551ca6304906100d6089c932957502520d5c04c85c71be22cfa382d4590aba565443482cf111606ac8dc9029044e339c932814717391ab635687053142418c9278719844e134493284f92ae91c168208e6323e51ab61c19469044e398c9329575249e19de27d8e5481f3029447780f8821307bc77a40f9821203e4746410982120294279c1cd2bb25732199c1cd0aba55ca084c51b00be03e40528109294262841059469328a094c8124109b28a3fea07cc05f0212029402f80f90cee37dc03580d30c12089ca138e632aea49942da8f2909e6051ca8b84f90a4657340878ecf053652943f987ef08f63c14959888906665aaa33bc05f04ba0292271c4fb07690976291822724ca04a412e433388060b3c33b81fd047e2ca40918b7717222e1c19b872884bb573408787f3272a) (q (ReplayFast.packedGroup 6 0x1da4a41409786ae0d4c32d4029824e025c07a8028812f089404a809724c903d600481f901ea18d42c5819d261a03aa07ac26b1562077c075c243044e0252052cc3701ed00a605290bb19a200240fc94cb012a089c48080f524ca55d45948b6701d60a0c1b6815127e600a407d4207aaf64b44660879118f106b655f8b5108ce2d5a0d2c97b12d2118448e415b82b60b3c86b415b9fba3ec4bc68fd4827f5ddc6458cd90b3e1e64644413d980630b41798c1080531824b1c81f9002a00a404e80a1034a06b4b6381df29ae2dd412a40a5814a025209dc225027503ae1e480ea827755d41a5824281d71824b1c80eb044a025a075cbd129b60ec2052c0092996089c932957506ae03ac05280f58012089caba9265299619da075c009044e55d49328357120207e4304963919a2051ca7e81df04860db4251853d2bf21f2409380eb24aa2dba075c7c9024e2eb2004c0eb0156002486c40b5804a09fc1a292f106610096197832d05624bc2004c025001201de668815a8013009403494e50c1201dc2d5995314fe00241039705253e0b345dc86850afa0c8c247943b086603642f48b2e801303ac85d802500d2539403b86092c72528410598a108e607fc731929f2bf63344191857d0ae21c5c07a8c3701fe02d4257913f20b248c400491ae816b44a481f919b0012479a03bc0eb1d6603ac84a802519a202340758077027a0c6409f90cb169643aa03bc02519a2023403481ff2bf610a494f94e501d618240ab813b09321a6420a841100665e141d2814f075614e432c8657046e26cc05a807707e604dc46a87f880ef14e491891410a3e01da05ac0b520b904ee0128cd102ae03ac04681ff253e57ec36186092c7201a4a728c372a6216c432c813f0076082c09d83f301021ff43f2803b255a43aa09fc0eb1fe904ee82d91e7169648ea075c26301563ac4055826301d6009409d86090dc6034c125806908c6185c0ff84170d5e04fc7f981372b4d04ee0558263212603acb4580ab004a03ac131806908c6023430b81ff2bf6053c20b86af05e23c3c7638e970276096a178d0df039a04fcade8ff2852b5974b2a883a84c7009406980eb02b701a4a7284630c1207fcafd9639082e4fe42d8989a81d702ac075909304c603ac012829500d25394239820701a657ec09e83330e2e0044a1a80ff02b6425a14ac0eb01560a5484942eb8e260b6a14ac0d3004a055c14a82eb004a5d4494f80d30c1258e432f812085d707fc0124295804a03ac03494e508e6034c04681ff01ea4a7cafd80ff0aa21c5c0ad916919c646120add8bd1fd503ae05582f11d620bc401280d301d6081c14a83230c1201a41eb8473094202ac046929f2bf60c5c638874b0baa0f0c23484f90a8a196486d8523178e08dc11c8c9918de056c17543338c1201a41eb82072bf61d2c2ea85b131b25932178c0d301d60a5418c8025040e0bc4191c60900d20f5c24796390df90c660128207062f182403483d7091e4a7cb1c914e85e300943048069052a0f5c10280eb040e034cafd874b0b4616c432b84f507920eba175c52311464114ad5912e852b02ac14a82eb1d610a5605582eb21b60bac01280eb040e02ac14a95b705e10a56175802501d602ac18b82072ea203fc04695fb0e2e0a54acf88891116227c3f2832308450c5e175802501d602ac178c207011a4a7c2a890dd19c640f409b8a5c85d7009407580d302790b3630485ab313504f603494e52e0a081c304856f253e57ecb1c989b0e9616ac2d88597186e1a940198411074a0eacbc240eb81d604f41d0425b9d8e3bdc7738b05127d04f60698025027a055e304806907ae08140ff963902ad095e12b971a827b02ac0758263004a07fc94f8551027a485c8268ce924320bac67191d8827f413cad4913a827b00940ff95fb0e2e02ac0758263027a0a54088852321ba2a64b05413da3a640d485f8dff1bfa00ec12d91d5027a0bac8e4413d827e04f2131c08d004906a66938ece82af06a40ab417d87920ec20abc62f262637e2075c02501d6034c07a80ff00d21824b1c81ff29ca37e4214862f0d861d540d4808d02ae05f41318f031d2a3c0421e8ec484c701a4a7280d30c1258e40ff8df9085218bc36187550352126420a978f082203d407f8717011a11cc0199785083200e41d586590cae082c3ae826307d2596c3fd87ff113e22bc1668ecb1e3e14a409d84e6859b148c25642639d363a3c74e852302621ca20bec499082a154423983830d3252842d5820b076a00e41c48865250a596c18c8e9a82af03fc317847301a6197c757862f0aa2055c6718f1e82af148c45140eb804a034c07a80ff01d503d603486092c7207fca728df9085218bc361875503520234c88975126b6004407a84990d321054bb640f58d8658e461b85452c9a29fc4598ca7017a03d2075c0d3004a01a4304963903fe53946fc84290c5e1b0c3aa81a90e2e023423980eb02fa126420a841102ae5284c5085ab121e082c1129953076a17a43408039059a098c8204157804a01a4a7280d30c1258e40ff8df9085218bc36187550352023438b80eb02fa126420a978f08221544239854d00665e1420c8039075614e432c8657041626cc0ab82cd91aa59620abc26302ae403481490372fce2072131c51b095a228495987e5111a4ab4b8d833282fb1824b1c80d30cbe) (ReplayFast.packedGroup 6 0x1e0c29e8519001247b48f2875f02220c8c1e18eff0846023481f4423826e5ba4a6f85e088331e0c1918cc506b64c6cb9a82cd32c2090a20bc1fd0f060c1400483d107da354c18e808d21521e0c29e85190ebe2a34873860707e20dcc23a83d5115e139c20ac1371fe90fb61e88305063a0fb47e094971f210fb61f6955d235d0fb687398cb18190f4618290ca878700248f287830a7a466c7d2810f00c211d48f683f10ebe14643c186072b9a5aac3f687a1100a2a3cbce8a22877f354c61743a1b19a1de438683d6868f14fc6764305868e02341824347874214543c18009060a07fc6a984d707ca14541ff8887250a3ffcb748ebc860b0e84182878300123d8c3af853f0a2a1e0c1a343ab979e1b0464243a1860a19ac1d0808d00123d8a1d0c0090cd6145475e83e507f6221c94296e91ffd0c9e025875f07ca145444383270c9a2204105859d24ca58b41da437b8a7e5e62193c04b0cd614541f8875f111e221c32688d71102167432583b507a60c9a1a9cd5318650d1e1918cc506b64c6cb0a82cc86473314bce8c78863b00248774315b19a1de498d9804860b0f9428a934881eb1c8407a42f194aa0e82123c24707ad081eabd820705e21ea43cb8cd685e3081cabd8c850f1e3202142c285171e092a175d2370a1648fa151c58d054509ae17592d900da0f5a126c77f0ef209fc34686ee846b568ca3b42219bee540a0f1d79505e107561ed86d8837f0ba449841bb8f3a0752075c3ed01d50426961810883431e8413541938dba06820bfc48f2a0d027e247809e82bb09343e941578b92237207cc545194103ae1ba84a481670a342a440ab8772153a014c51b02b9002605580090052623c5588e5e81631a445ff409f813e111a055c00900525af40fc81e101d501f685f8a9d217500a6055802907a203e403e87450e86002430494cb03f206fc018989d02ae15441e18417016205fc2b480b281630024a658029037e0f0c05583d101f201f43a1874502ae1824c4e803100d2064c0dd82372ffa0bf432e94d713661a0405840b3815600a40df800929960f4407c807d0e861d140ab8609313a154420b83c3006207e4121817f044a08843de80b3116632640f18322837f00240fc80f900fa1cf43a283050f6a0db40df9575046a5dea0dfc30500fa00a407c87b5068e00240cf836d03f208e432e81bf0d550c160048305290d02c605884d316310c1600481f9062a02520f1cd8106a503d608996aa80fb02ac01483d101f2002407a8569060a01a4a63831d2996521c12083c30aa2078c1bd836f082e0a0403e417f80fa0a040bf430581ea02ac01483d101f2002404a806b0c1207e4113830518d2196c12095f9002e0dee30485790b16179a1a3c1bb046a19720bfc17f296103d607a837a81af3274637879101ad03d6055802907a203e400486090af216342c584150bce0eac035834725ea06ec1e18a4f01ea29145244347801202ac01483d101f218ac30485790b1610542f3806b075616341218221077e0d1a20ac02901f2106430485cd0829106601480f90c56182412182252bf231c220bd20f2442338c8ee4415805206ecafc82370cb90f460698e288757182403485e6868f4b0c03e80f4862b00a4a1381bb01d50a8e0fc863483c70a341a583470545069e2268b2e81f3597c00440f59f7251a48ee4029801200a407c98ff0b56654c381860914fe58e42c098a901ea0c543b681a70be6527435d94f130561a9207ac6090b5629fcca996390b025284c5495f90d0237743da865501ea078c0d3844932b903e6014988f001101deb9184c4805300a403b80f901290e866118af0862f04dc80542ef85de410c096912c85df04dc0989006840733041778cc282fb057c59b415b891e3092084c8e5258e005a03fc79f062d00a603f8029001262a430494cb19a258e42b794872d8e162c22285e7003605f203fc07f001200a410196f30c1215bcc7d8f7880ff002401482032de614dc004965f0e2e00a410196f300fe042403494c729ca03fc239815b26be43c487d84ad25662234b35971b1ff1056e0048cd10c1258e4a4380290ade5b1c084806929ca597c2c582032de61bb40ad8411082a081cafc828f02764d4c597415b875610dc8744109801262a4304963919a2521c2c581090052080cb79842302b60e84304800904065bcca43965f01fe105cc54963919a2162c08483d1040d105e10195f925f24cac09d415b8012521c2a8802904065bcca65815b084610f420c8416887b002466886092c72521cc54858b0212047a21bc50b21cd108e00494870b1600a410196f30dd9106620c8bb50f522e4a20cc7ab0df1105e5d58ba90f4e2e421e8d35d07420eae2908d20874b5c743e343a1b1d6422a090ccc519861e2c63c402980120dec2c58029298e62a43048cd12c720424090437ba90e00221a9cc0f18020b94604433392f62594233891c864714a485d43198f9e0f443e3415b82b643c2177c78519890426036810884c7098c6338c4d05de316a18bc7a50f56321a178cb292e664b62166d941059a331c3d38c7c859b1e843cf879918f509ae3c3879f18fd098e5cf8b8505da2df212dc70716f22e041748b7a84ab30b460182ed181508ae0a2822a84971b746dd41df83be317c63541df83be0bcc1768c6283bf313c1748c56833b103c1da40f58f9e)))) (q (q (ReplayFast.packedGroup 6 0x135c129425dab9a1fcc9ca87f5106e043c291800b09a2089c12e96e523bd097603d800b04ba45948cc800b2b9a383470487f3272a1fc43f287f5106e043ca8e93cd27d2501426bc1cb038e00f4b6744d18a46002c8f0916f240e24ec93297dd234508663378218842f3d5410b84d109ba01d43f78889144e3fc2268c21709a1134e0f08bb31b02397a268c4d107ce137454444d19d5e137400595cd0fe64e5486a82272192148cb7244bbab9a1fbc44483f7001212ecb39904489770084257ca27208d085e7aa8cd1042e108e1f395d0842f085c7f896731d5d085e0058423042e432486a804b1202089c045822b29fa050ca6b848586d260b210bc3f721aa3abc83d80092b9a085c86987ef219e2224242802121a112b69039049304a480a252d465100257d224cc71307ad10f60058fb487f30f9421e421984324e341e996dd07f1123e1f483e51e89119e2ac8bfc88c3002c7f944479b2a0e6a21ec3e927e90d2e1a58d44886f19bc64d442f809616ac93283b50cba0d5ca8044239bee383a144c3eb30b10146145828900a210ba20cd5cd1ec10d2e3e7834b0f89105e00590c8882b002c87043ed8d161a521e8d3c52cd10efe0058f568757002c853437daf4260ba1a3d67d2f764992191d5491f1d0c762308c92862f044c73343058d22627a138c0d5166d09369d7977484770ee42d5989111a508d62cd819284074f04ae641a190461fa402e418983ce07e49bb8270824314440d08153060a048411a87490aca42ec0048783064615fc2e083830c2a080c0fc826f21de1d7c6628cbf18c209346648207047608c45f78c4903121a1c414856a849b5cf45108c7f04fe0b944598c6c846b079c2bf86390c6a3404ad886d71b0e144411d82cc83431e0c28e8153060a048418e875f00121e0c191857f034232fc547820303fa07e40ff90bb046a08ecba08bef18c206247bf917d306a457211ac783040e31fc35d97150eaa318438482e518d9080e18280090f060c743af83be8343623c31a81fd2176080c3af8cc5197e332c0d087990e4208ec664917d17de5c540c48c60840707fc00492371f9207f4af190ba8243054c3c1800902424c6c10180690066644404680ff046a130c25d84ed2cd108d618281530f06002428e831d0ebe0fb4126991f0cce42ec78d842320b9080e090830504060c743af85110e9e42ec00487832636054c126866706be08d41d58c7e84e3163418f94b8840700243c182030ebe09c4333841484e3080c3af80090f06048498d8717060a48cc7e2850b151e043cc2991b284070c1418e412182a6002413881ff0a3218d42c487831aa60c5c0908dcf04050c5e31a85890f06354c1a381a11b9e0df2138c00904e21d7c18b851104990c5e1e8827102a6079c18287830012199c71f831687a309c43af878300120f4420ac51d04990f46138875f060a054c004866724663f1423a850b07a20d1e3c18d530c6a068466585890f32373c664427184e214440048347185109c600483051c8a054c0f3878304e20c5e17595b12b4618c428882cd2f3a0c5a175d6b51a0109c618280091f9248dc175847504e20f460fe80f5217509c60a987830012354c31a81a10b12373c13843c381565fdc57143ab847e09c211ac783046a239497a856921362f4c62b818918ee18ac608437d8f0e1e3466343718b1218b2126c783198a5e7498d824c82431e0c09043478f0608fc090c121049b09341664323b19a4c6c31c4317847e06860d092cd18f90c56314948a82a70c548748153062e07fc18a8783001214b4191848d022e4d6c3ad808d025264d41a390bf1b4a0d7c1b8866b18250dc679695a720d90c8e29680b5217e0d7c3ef83230a5a379c448881b02de0dc4766812d011a3a721b8d0832b5202347fc4323811a0c8a05ac1ff0e9e36e46e396fb0236009405a94fa86a70fd4a934153862a43a418b83150f060d4c1bd90bf27de0c54004910102a63d721a9c315001214b41a990bf06be0dc41be810d02063dca1bec3e7217e0d7c29681531d060fec448881b273d0dc67ed91532cfe002c3f99225272a49e4094812d20da49941be91c086a7002418a8317219e371c2a891010cd60f9cbbe4317862a1e0c004851d0a7a0c5c87481ff220219ac6144323a2a63cb4ad4906c862f0c5487483151eba0c5400483172f52054a18bd1ff1fb66374929431586460c143c18009078642ec1af831521de1d7c046800903fe354c18b811726b61d6cc9a946b182d0c5e0048317029e106218ac30506460f0c85d835f0a320024877831500e20d4c7ac810d00ea1fcc9ca9279025224dc86c4353860a0024877875f0a321e0c1b88009077d0c56004830506460f441e190bb21de1d7c1af8783082e1704333835303f20c5420a83aa86a700241a9441786e2105a20ccd53177d105e00490ef082e07e4a348f411efe5dbc7c8441780120f0c85d90ef0ebe0d7c28c87831aa631fca3484371e810fb618b814f17990f0e3c180090a320c743af853f0f0607f46a9874f1bf2371c20c84c519961b243cc81a10c923322191c3c3060a105c85d835f0f0614f428c800907da07fc6a98323246e1d7c63f808d20b210de09b86c117990c8e0ff87830012354c1b990bb06be146423a8111273a227418e875f07e20c8c5468c7f100a18ec11c8c4887870c1420b90bb06be) (q (ReplayFast.packedGroup 6 0x8fc161433b8b12106207dc3e701f60cec22e959e8a030ee4b3e80bd24ce16bc6fb8ae30a22103c0f29517089d1176094849b0f920f9c444845d0fde181c03a8f5088bb222444387ef272e01d47a64357809601ac31b83f70a5214e40448b770a0205441468357175e191422e8ba68a030a4c05e83b508bb16e427286a8867703ec24d81270f92012c6fb806b24ca534c111823904664b6428083b92cfa028c28890c30a422d9c2258d8117f2117419d451187722b8c2bf95390bf1140606a849b024e1f2431b83f70a4e13a428890c289d362fca5285010ca215041da8445229e13a2280c18109fe5294280844529761dec8a7873d0c6903ee24d87c9024e03541fb8537028e14a429c80cd159101f66fb806b093609ac07d94a5002a028430694bb2a5e0e6c20e86cd2d3e2dfc03e449792de25b40a2814707ce18dc23984970f022ebc32086432b4909ae16d871104d514de24d87c9024e03540359265044608e429384932c220b6c38894a48a4f126c1fb85290a7205645aa452187ee14a45cc451187ce5744acf8f9719c23dda1e8c4151a6259cc28881fb323e5d4407f83d10cca0f9cb7588871fd211ec00095d287a3148c1f38ffd315614847f48ffb0b1a11ec33483d08a23105469896730a220f9c33285232dd6222444f929708b63fba288c3e70a4e514407f85111ff9149e7fe98ab0a43033426bcfeb09ae3fea28cd53530d91456464861a8a2351dc20e95890a1b1c5c151450b842a3d421f6c3b915c636242bf83ed09f30044c38961a88471c6c9d54415882a1cac211446f8c0e2fda211c42308dd105620a842300163fcc33283e72dd6221c9428889252e227c0058523169a12ec7c7845b2326002cc8f911a882b0f9c1fb800b09f20f1c20a854b2932222c3f2967320a236c480b44f9882a34c42bf803303fe166220cd4bb0cbd019e03384192d2e12aeae687ef11120be4acf4443847a18d220cc21700ce089c20c8443120e499404681290756148c25584f90a160084448881b019a63c40b6450b8a46126c7ba93032ad113e60a38f5c8957148c11392650252012c04689071bee01ec24d83f7099e0f9423a85392b3e1ca4444888f110e222c44886d10fb222043f2881b320210ecbc783b50b3a12ac285866f019a4f24bd284410bb605c47b48d17039e072427c450ba6064f22255c59d0252148c1f2808d2b3e224440d888711026404444889f2d6e222c3f2888f0fb211d439486d1099e0fdc24d8539044e01ec668822b028653f414d84ab29ae3d7c33780cd0882176c0b881c906b660b468f8f8d09f35b3c4ee954889573d7c7a788d11ea1110e03384430955138e40a881710161f94ab780e68957002c237c08d1ead110e03383ab8a460eaa20cc3f7001202347b0808d07ee002411384190fe64e543f887e50a46043c12943ab844e5734087837d8fe21fcc3f2939504a703349f4950902d908661f285092eb504be10c83b9327a04ba10cc3b911a616acc9e844b088a5e8432b8a7f0ee649a4a0b85f480cf019c10b412f8772628c1be4105ab06100a05fc1cd0bb1019e6988067020a349c05f410580ce2d347ff800b1fe6334427c8ffb00160414291802109c622244458891113e202c3f28897103612acc2e945f27960334a02841f00ba05b40e781c9025e04ac1b1885d112609ec22186cf08dd019e6688067043242241fb8009210d08661fb800b0432438c00490e0843302fc129803b0066289c443888b11224a143f2881b2cb6082c88481ff00f203fc10c425387ee002412984f92209094ec8f83f70012430c088803b144e221c4458891250a1f9440d965b255a082c84e81f7043102fe7ff83f700123ff2033ccd100ce02fc005911b04a6448427c911e84a74014b47825320e902fe0338cd1017e0eaa27cc3b9259615ccbc2806911a608ec1028192817f13e427190b3215e0ee446993632f0a64f405f840f2f42068a27cd91f2145138e291866f00420f8e444889f252e116a033c0672ce63fa2129c00b1fd241f426d908528a203fc0fb80211966222c448820b0fca206c10cc0cd15b25012033c06707c60fa412981111fe61c94291868304320ee47fd425380ce0fa4c8f8fee80cf019c392852302225624349959e80cf647c301806719a2138c0fb908f11a213e412990be89f3002c86290b91b1a4304bd083d889c75d4407f991f0a36567c7f7888711162244066803b250a1f9440d817300ba596c1ad916089bb11ec303806730be20dc407880689af57d4acc8d9889a307fc9ad990f233912ee01d82152cb512be01d86652bfa08548524217842e3aba256c475315d085e10b825d811a59cc7f84253ab3e574c2c28888842f085c7aa424f8b56138c32e4217842e093c76c825311de3a52129c25308463c22129c00b1dfa012c1fb8009044e3c1c93280730fde22241298f050b5619741da971b09f63c0a129c0730fde22243fa93550cde156cb5996ea849f108c129821707ee435400495cd0fde2224005824f144e40f2127c4ad2b9a1fbc444825d095e093cb399024849f16acae687ef11121fd441b824f2a3a082c26844adab9a1fbc44484bb09591346acf83e907ca412caf9904284bb01cc3f78889144e4052129c21708460fdc12e800922de468c1fb80091c3e388cae687f3272a1fc43f2810f0a4601ec9e693e9280a) (ReplayFast.packedGroup 6 0x49940a38df72776524c483804b1ebe19bc05f937712022f740ec8b6b055a11142a883b50c9e5a04282807d0e2e0fb4242811c817f3d7c337860f0a1a0ed42ce864f2d021414201888f0fb202fc7a7426980163ed448383f700123f447e7866f044e002c7da9265025234bc699807b0c6e14a406684031116224444687e5103601740b681710392073c0c98fcd0a720f9410b80af2d9e3112057c03d088202ba0c9c22724ca051cc7b405980b209b205cc04b00d6121c222818107ae182c32894bb24da49943a4814709e209a403b83e10172064c08e96db006e07f400b426da1aa59847aa41e9809601ac22f84452f5659f20a5c32d0f95016602c83bf001601cc3f788892e72438a055c66b06be2bcc11f8b1480b334c403381e909ba612c6688df71ec20624055806b1bee052c28c850500b21d0c175842d085656c422b85772901052e0558df700d6121ca5285210a4e060430595b104da564c0a582690ef65a0428298488a4f5984884452180d6121ca528df71ec2060430595b128ee564c136814b0ef609a4b4085050a333d8c0668f5f0cd2100c44587e51b323d3a134c48704d109b60358487294a37dc0259265046619441da8445229e4baa134c44509e2115c3a484c4815737dc03583b909b602ac1e192672cfa52942d482690c261a6c34684290e22113c14180bd04da499411c8233065230148614515964e2be43208b208a1f4d0cc4a844e84d301ac6fb80ab294a0ee493385a90786033406a86130e1609a488480cd0a1d129e29888c5094d143e1f38b2719be051c04497c115f201d432087f684d314a458d853104d22c8226ec1e909ba13a4bf580730fde22249c891068a1b121c22284f12a7a1314280c73b0239137666884dd09d20ee493385a900d637dc05594a52cfa136c30a86130d361a342148711089e0a0c05e826d24ca08e41198329180a5f8c85f44e988323d8a26ec3b901aa33ea0f4ccd109ba3d6c0f48dd118a907a67ad8df7009601ac28081d909d243dc01a818103d114067ad85012cc2461c92c80cd290a3662280cf5b09d313a4b30925a89d3012c1dc967d0a221404a6941e983f251dc2c6953703d24b4cc1544dd89ba13a4294850d230e01cc3f788890806136c2e5450d9cae394c03d80730fea1fc441b87e527d24f3401f803d039617ba274d7eb09bb0fdc0708fd2894b43d425290aa84bf072c12f44999b122b8c00997f684d309a47f1438d871a4d22151c3a526910a160fc858d03120a14151432da8de246c3a2832c892f18cc12594ba88b754e41d843ed8996092c9ff43a58a1e43fa1c6c50f24a10d5e2879364864f4ab47a742199bce19ac19342178006574a03ec5150805019e033807d0405060e94281828407002c75841a9b0123b9a03ec067042e06a4046821700ce06a41fb807d0012241c75d8e7109ba080a03ec21700ce06a4668807d04323af428d849b31ee0fdc1ab838c8433086424d83ed1d7a39c428d83e71d7219a41d2435786ae3aea1c6c0e11d0d086675e8e7107ce3a9c7568eab2746303203ec3f719a2085c03381a9009637dc035849b00fa0e34629814724ca088c10c845b1d790e360d48cd11d7a0e3422dc3f701c23aea1c6c49b07da0f9c73883ff23860e321ffc49b16e101f675e849b083201f40a3926530de0f8e111826a80fb3aec24d81270f92148c24d83f70a720f8c0a2808916ee125c03e43e3a4ca08cc5b741a999a20ffc24c8e8d1d7a12b409783e3323e116c33781a887c70fa475e84ad025e137428d83e2895b0fdc0048eba893333441ff8499095a3af40978ebb09bb19bc75c44ad9ce25c9c746449987ee002475e43ff9a620ffcc8f84ad09d21262256d91f3156470c24cce8d08b7245c75343ff9a620f9c24c845b0a360ffc3328f3121863b4426d84dc87ff12b41f1cead07c60ffa256cea1122e3b4222dcd31093212b424d851b08b618dc79883b925965e142b985188a130444756445b9d5a0f9c1ff8889252e227c22d8eba89bb3b8426e8ef0895b0f9c25684e98cca3aea256c52307fe222444f8ead1d6e5adc75d4499b1563ae43348e8d0a3600ccc8880ff07ce0ffc24c888928ee227c20e850d096112661f383ff1d5222244198415a8563aaa0c1c137030612b21e8c5c728321624a5d43a587fe22243f7942f1d4d0e3e0fe8745074a0cc21c6ceb70a122e2a1abc66507ce2e2a0c1d6432c8d03eec9e833a80cf085c03383d1011a085c03383d1082a33440c180fa868f1c4424c418387a210642918cd1082a0f440c183e70c6e126c1ab98f7068e04a42a5889110364f1a1a3c49b009637dc03583f724ca088c119834686af0fdc668841507a2060c0258df700d60f9c31b849b028e314c9328223068f0864ae88f6084330fb4274418387ee0f440708cd1082a0f4406a8183019a0fdc24d85390a522cdc334910507722c6a0c1c49b07da060cc7b811f06ae499411c85268307126c1f683f70a7214a40258df700d60f9c31b8183025202242a58889110e1fbc4408537068e086421d83b525a60e3401780a10a410e360fe849b071a0e3ca0c8b2f0dea5c74b9b97ca8a6f57347ae418383fa012c6fb806b24ca087c290869f2c26499c1da869f0d224d0c20780a5300e51dc18981830c6a0e3c01745218676586a22ecb670c52096a07dc0fb08330fdc07042c3847a))) (q (ReplayFast.packedGroup 6 0x16600c80590405019e73e81a91d2d016600c806707ee334402c8eb5030a002475d803305ea0234122945103ee5be474680ff1d5a3a9c75580e32ecd0916097808d1d1a14a41f48eb91d5258ac755418580b200cc03380191d6a0bd40c28245050a3aea122c18503ee023475e80332df23aac74680011d4d06160c282451d7a3aec7548eab011a61ec7468ea7025a539a122cebd1d723aa4294855b31710616ae08ebb011a06120f9c8ad1de5061675e8e8d1d520c3420a40e3825a60e4444405980320fdc6688059001206140718ebb025e089c7388eb9120219bc29484031d56222430187ef252e5ac403a861d1d5a04042a88ea7057a0882071ce7107ee334409780e2830b3a34738812f07ee002475c83e91a823aea071c0091d723aec9988ea880fb20dc40482b280b3334403380191d6a016403e8e8d1ce23af46fb806b07860bea03ecebb1d1a106475e405980323af473883e911fe3aaa000c2150cca17f41f495672bfa2224443800510664a1400081f301c6020a00cc01900b259cc046846080b30064033805904ba0fdc004806919a204bc129807d030a09142468cbd022e183ca28826d1bca09ba122c3f70012023484e945101fe3ff41fb8009019a421c1f4852904890616019812f011a0fdc0048069030a09a42468cbd022e5be4307823305fa09b4137c593326e59a2136c42d18e6132a134cffd019a0fa435c87f884a733440978033011a094c17a826901aa09b408b96f928a208fc84d908f038619bc0668aca84db3344097808d00d209b47f581f728a203347fd866f04de40146aa86030a5212e420183352cd109be01982f5011a01a413742f785922ba2175c32b2f2a5a0a137cfed1fde0b2414a8ae91ff25e54aa3426d825e00cc17a806907d200ec136945101fe09bc33783fd1112221c94b92852b4241dc6c1860309724f52137c3e9210a00ec09695a1215e0e04860426d80760fa484d866f07fa221c94295a120e909a6097808d2ce63fec4688fec84a704bc129909703ee035487a866f019a2bca129c12f04a62344b39906284a740a4b4791ba838709bc216849c80b300640468059001659cc7f941058386053202cc01900ce016408290cd1fe20fa406691ab0ff25964094812d04a608548999207022e1d6c0ff935a84a704a488c811709a24682122c12d29c2549a082cff1095e435202cccd10066016408282f504a603541228269050a3ff2134c0cd09ae3ffa129c0d5048a0fa4129987b019a09a42ab87f884d361ec066852907d21fe49a096c5025a1f9444584030cd2447a129d109019a5b14858424580660bd403495c107724e0419f90c3019a4b2cbc2826f08560ee45808245074a2c6c25e84bf164a0bdc56342458772121cc9e83d7282e10a43888217964a0bb458341059fee43e425298ab24b6419406696c52379016608283f900b2091410b803304a607dca2896f901fe09a4ab3889110363fe49e58fe884d3199401d96452ace221c9429527210509161dc80d5042e19940668b2080b3041402c8ff70a524ea444392852dd243ca082c033020a091406a826903ee5be41368fff07d25d9c4438813211109b601981f72df2514407f82f504da0a8eab38891103614a406681731fde0d7c800853115e109b6332803b2bfa559c10a8887250a0d4c83b4269842e094eab3888b0fca4a24ab3888b0fca033402e8ffb039a3faa122d0f91fee559c4439285097642aa082c105042f59cc7ff410587724b2c2a888ac817f32ac18e8b2080b359cc8334019817e105c00c80bf00b214a438790ce80b3016469880bf044e499402583f7049e0f24b3e8445033214a4b6a40bf80b234c400c800b07ee00240338cd1017e4384113800b020a4e6462a4105820a051c249808b003a00e407b93e901fe542a082cc55079a002c10b82452f1204a40824245890e01ac10283f701164dec00e801100924eec1ca839b00e60f1cb1894170fea197420d935509de111a10bc00b1c6e0726294837d00e902fe1fb8059003234c4113800924ca02fc0e497e507ee002411392650546072609483f70012064e0a397c1020b033429498b2817f0164698822724ca37dc483804b19a2019c00c806b020a02fc62a83e521fa19bc9988193091a085a0c9c3e5079604a40c99377042e13dcb2693fe8327064c88940bf8a5202fc294870f0e0904166fb806b020a121c0e4866f1a82085e039937d0fde1c5c444938b2769072611380730fe21fcc3f2939524ca051c4838529307e094a0c9c101039104161139265028e04a448381050796085c3378529080622243f7819300e9085e981914b039314a4a9d41059a824c0c12240bf8cde0412057d4bd0ff501f61fb800921ed006603380591eaa34c413483bf07ee00247b083f719a20064483822724ca37dc025806b01aa3d7c33780bf006a4ddc48085290806222494b807d091a08ac0a194a52afa535c2fd842b01422dac37d802f0a7e0654952407d8cde14a420188911036222c3f2888d1112089c932812900f618dc066805d02e207240e78f5d07ca085c057826d1a32345c03e426d87ca12047a88d131a1e5524b678924817f3d7c33785290806222c3f28327007a00fc448881b044e4994094807b0c6e03346d8805d02e2347468d81cf00fb5b3c57e401987ee00247b0806b2a8e183c2fd8019044e) (q (ReplayFast.packedGroup 6 0x60c443418d87ee0024b8b40a787ca029a072c607042a07443fd880b1066615c07241719d02052479140d79d1e3a84ace8ea28197148cb8d97b707f502ae1b9959d1d4d029e23a8e8706e65ed41fd40858aea51a2029c0291e4900c61a487ca804300c40468031004200641fb8cd100a60024042800b0156218c05386af07f622243f78867071215440658075021a371c85c40cb80160fdc1c181531f7d029e1fb800910c6002c0538f568157021406580d707060fdc0a983f7001202ac62a40d7814e0fdc00482f8819702141fb838302a63d941fb80092f9a1d0c29483fb11122244433881b070e0e2420e855129026184a0880ff127624da055c3e707ca497a053cdc50381021604283f70012612a042c00b1eae0fdc00483831bee02e40f480851b8e612c1fb800900d6121c1eb85fb1ea23d4c7b18f4f2e72222441980a731ae50f2053c83330be3d32042cdf703d201ac24383d7030207e40ec988f30c24bac724844502fe12f438a405380620064668805300160214870800b07ee05240708fb71a5634a46928fbd07ca338cb2e82272d7e15442b1855f0aa622247dc8f7d106609140ed847d090211fc7c786891eda574c0028039007e00f404594fd05360af44278f9f058e5862042c0190062014c0428f612fc643fa042c149014e02141f285a4814f05240258f5d07ca597428b8887110206a4113976d0b56499421d82290cb902160a48f5c80a70064005805321c2002c0a48f5680a7014c01880210032334404280d72cc20e0c1fb80ab107e076406a80cd07922b74053814724ca089c9628b2124c2174458e40a781560fdc1c183c9019a03546fb97c101962b1c08e81f5014d035e0428f6081974564930967f020214a43f887ef059e1f9444493cd0ba2100a042c03107ee334402981d91bee00640a480e11ec6089c480820329260ab493284cf00f600641c183f70a5203341e4967d09e213ec58d8bd51876327c16093b90366035c3b34053801600c400c808500a64382042c019006202147b096610156032c11392650252064a065d1c7231e565493040ab84064422029c00b00f60dcc1fb814901c23df46948d2500a63e3a042c3f719a20064018804b1bee01ec1c1814901c20214113820328fe499441f8f850b2a04a42da82ad053600641c4886f0fd621ac9ca838307ee14a406693e90792094c0b8803f007a30f469e8d392d9d02161b98f991a8e3e246a1805382ee4ac40428a4110da219406280cb00a6071c41b81d2814f012c1138901040651fc93282ad107e051c15e826106d24c042a296670d1a307a018c021003234c40559673006207fc7fc8ce30aa261841fb838302a64002018d6731a6200640538019004234c40559673031a00c4b7d96f91ff23fbc7f482951fd906367fe8ff9031a3faa053c1fb03ee029c7fe40ab804234c400c967303920fdc00480d51ffe0f9c066966f1112219c1c38197083a3fbcac980ab20010726b3980191a6208ec0fb81c9049d08ee00c80211a6259cc11d806901aa0334005824f00625becb7c8ff31fd23fbc17582f71fd9093e0668ffd1fd635446a680851fd908ee06a81c928a203fcb7d82a31ff908be38f9706810b158c9588831286621b4ab981b3007a20dc12f4021810a0234010418d8ac6338a053cfeb1fde22ac7f6402187ee029c004823b1ffa0064053822f047606340108ffa831b11842d585232846507cb1f818d27d108ee00c9757045f59cc7fb418d80725b82053c0a700320634bde8ffe83933faca058ffc831b0064bab80a78032029cb39852907f6222443397f8814f0fa41f39066810b0fdc11d801900120214b8b83ab07ee00240a480a7071a0f9492840a782920fdc00497170016486c1139265028e46240e44085803208ec66880a707ee00240c680850a4608bc1278be71fb1093e12782538cde119a127c3731fae0f9423a971b1f2a2222117c22f00160fdc0048fb707ca11d4b8d88891f7609161b98322845f148c02585ab076a10ecb1f40858016089c1fb8009070634d47e88fb51f9a012c93283e519c65afc2a88f811f9e07842d5842f010a4dd42f9865d04561844375877c831b002c11383f7001206341178fbb24ca051c2f5422f831a08bc005824500423ee2122c18d045e089c932814707060fdc1e4967d09e2146c0148437260508be1df8203844e012c1279264831b002c11383f700120e0c7e88fb5009649941278fcf107e5afc95d866f0ab216741e6886d17fa4d543ec85050a5a186c2eb8fd50e2e1b7c9b040a7803209141fb801904760024053818d0406006460397570cde3d1a0c6c3f70012080c2e0800b031a3cfc6948d25144e22244338f8f256208ba0c6c5ab2eae06342918425180e03341e596ad08d6186421d82ff28650916122848f2699091624783f70476002400c8d331a5e3d0c7e896bf1f260d5cb3588892f9208ba101d7571e91029e1fb823b001218dc00c8d331a5e3d0c21e8fd107d25afc7e785ab1f26080c10595f31faa19c4bf680a7045d08ee11d84ab2cc243e211dc01904765ef47b1423b9fa60f9cb37888910ce5ffa101c03b0102575401d965901021194abb87fa835305242744021a5764d2c0104059a6c6234c1dc801100361b741ca93bb0475006602c80191d5d02e641f83c925a602e4b3e418583d2371a071c5c51d61) (ReplayFast.packedGroup 6 0x14bccaf43f7a31a657c36292df015702ac27f4001800232921f6c00127ad0fa6000978287cf00048e841578002055a1f2c0010e5d0f860008dee87ab00049ec43cd8002390a1e1c00124910efe00092448757000471e43a5800242ea1c6c0011f910e260008fc6870f00047154381800235a21bec0011c810d5e0008e2686a700047c8434f80023f2a1a6c00121d50d260008e46867f00047224335800219ea197c0010cf90c9e00086788647000492143218002460218ec00124210c36000923c860700049254301800243b217fc0011f810bee000923485f3000491942f7800248e2175c00124610b760008fc2858f000492042bd8002432a15ac00121510ab600090e8854700048774295800243c2142c0011b3509be000923e84d3000478e42618002493212fc00122850976000907e84af000488e425380024512127c0012221092e0009140848b000489f423b8002451a11ac001226d08be000923a845300049234225800238ea10cc0011dd1080600091a483e700048db41f1800246d20f4c00124250766000920c83a7000486c41d1800245c20e4c001241d07060008fb28373000490541b5800238b20d5c001242906a6000917e832f00048be4193800242520c6c0011efd06160009182830700047d2417b80023f120b8c0011fe9052e000905a81cb000482e40d780024062069c0011acd032e0008e988173000482f40b580023aca059c68f046902ae6cb84fc814f0004873408580023d62033c3b30c8e0ec2032c22501665ff2029c14705ba0b2a014c12d2fd1008618088028033124c1eb400badae1152000c0190052019c03d8021014e019405a800100160212000c0b500020194014806707d2008402981fb2df6046cb5f8eef2a9a426a000c02100ce002c00080b500ca00a403d80a7010b5c5c73e81fb2df6046c0424001816a000466880650052008402985ab00d207ec17a96fb02360054008976d049602ac0728ce30ac63aa2055c421090e0814222860f0d4a1ceca9e84cb09e213bc366875b0cba0d34197402980423ad405a806707d2008428d83fb1112219c95880650052349c05582011d4d02ae0108ea8800300840008ebc80cf008433a800b0042014c05381c88003019403380012df602e405a4001816a502c0338065000200841008ea88003032c06980b5004202ac76580011dd502ae05a80210155034e0108637014e0dcc06b8e9a8197023403340b98042102a05ac021014e3aea033c00b0042029c1fb80531e26038403340a78042002c75883f70012008475e8053004202e4032986702365bec00a8011014e034c05a97652f321d6cadf951502520b140a580cb1d3e426c303821503a205dcc35414baf5a371a05ac053017202d403240d3836a57d2065ced72f463bba05cc02101720fdc0298009011a032c75a40b98a520f9c1fd888910ce014c0328069030207ec06983f700120e242a894190a8218d431795db0e96182c38a93792a51029e0468052812b06e4a7f405380ca008400c80b900a639c42c78e710e9e07f41fb80092f7e2224b2e8f2d07ce379c1fd82b51e5d014e05c80650042006402980951d023a0c29180a6812b006401080650172014c0b898dd0031014e1fb809507ee14e40298e81084a3a0c1fb80091d1207f410c8257153a3a2c38b80ff06d6052a029c3f70012014c78f8f25043205ea029d5d1021e0f9c029417b9e3e3c9cca38ce281730194010801919a205ec05c858f1ce102e61c183f7017239c43a781fd07ee0024a3497bf2f262224afa81ab1e6d02e60048df7030a02e20bdc019005300840148eb507fe39c2014c0291d69039676f954d1dd9021676d954d1dcd01960c1808500ca008400c80e51d5a12b408b94510b0d03960c1808500ca008400c8ead022e51440728ebb1d52158c45581f281cb045c24681ff26b603dcadf834f04d50216005802100320fdc0cb800903920fdc0cb800900ca008400c81a91ce2063402582270b4239c41fb8009021a01d43f78889029216da03ec037251d0196010801900ca01f40728ead1d4e0234081808507ee00241b98ea11d3a0f9424093591d21039603e8cd10042060c0328ead00d210842fd83f70012023400580e51d8e3a3c768803107d23b540bd8671045d0396046810300d210842fd8eab1d1a0b241f4812d0b7e1fecad0800500064f4c0f84031890e0a442988265270e1db42258445029a5bb40184085aece0c8475b407d804201947538ead011a040c75582c91d1a04b40728ebc80cb0fdc03e800900ca008400c81a907ee00240c68e731d0e39bc081812d1cee60e4bb4407d80320084032807d1d8639e47498efb1dc659fc09681930fd901f603e8e731d1239dc7378103059204b4072407d9bd201d43f688090fea20dc75380851d460c0c77940658016008400c837307ee065c00481c100ca3b1c73e8f0f1dee372c789810709025aec773406587ee00240d483f700120dcc03e8e73080239dc7418e8700ca1204406860307ca0f5203ec22724ca04a41fb800900f907061fb8009001607040e4ce7d02923c4a0e0c22707ee00249328203025206a403e8e771d0a3a1c30189f480fb37a403a81490fea1fb4768807d1de106a66678e78832f008473896611d79060e01081831d69064e94281d08307006401085090051032e0658e8d1d6e))))) (q (q (q (ReplayFast.packedGroup 6 0x36b4a8f8b250e3a3d9205cd665286e11fa031cf57019a4d043f08871250a147c23e928b2c46082c2ce95f31ebe19b47b2400f811e031c28f812f019a035423582e31a220ef427e840731b63d5c9a087e12e2617ec00798f10171003e1f780cd125a081449785c100c64d043fc87e30fc21f9c094884b250a21c49ca88992f8a4a2cb36843b02ba003c1c9415d819a147c20e966508e22c9424f81bb280904be0478e71011e1002063c093015f02047b14079857a023c05a80a7010a00cc05780ff00f102be28f80cd015e206412e407980f204440fd83a4815f647c24e83a4811f01ecb8b808f015e057475d40af815e023c27480c7025e09d478383c5019a46acb1e91fc84eb13a404782b303ce09d47688cff1e2601b42468879294a3cac308852f0556084415093b484eb4a243f187e10fde09d4b71913d042259d403a4275a5121f8443880cd2356488c73091512e2659b4036860f087610dc133827509650ace0408f33245a03348d5928931a24972097c0c7015e023c86984e9011e079c1db80d505665d3cc9e812f2c7a101c21785b11d760c2403693b1072a00d416c84b286135f04a92915085b301b42468119276209b41cc412f81023ccc931852b23562c6c297925c818f02bc04784e9018e04bc78391df28624a54c6891fc825f0ef4b1e8ebb21c250c487f40c7811e031c27e90d2818f020488440b9823e2b1a057c08f21ee023ca798eba811f117c05c84e9015e023c16c812f093605740968101018e101c1db83f5171a3ac2063c1012d22031a097c15d02020c2427e83b7080e04bc2828035072a107475a847b2c510c26a6a8eb0825f057408084070a0a3ad4067812e85b36104753420da9e63b32047c0af01020834080812d011e510c75e420d81024222014d0f90102147c014908882bb04048d840af815e145c05c84e9308205740f3803500da3ad46789377091a52942fd860f275e10dc133953308763ac443c966d018e21cc94b844682bb52b401a810f1d7257343fa87ed0fe6159c9aa889b250a21c49598eb7092605741db8eb1120a4a2cb369623195e14cc105843b0b3a04a475f82d90eba0c220aec3952d421074aa28ebe82670204a798ebc815f02bc05cd8411d5d02be27481e70a2e02e40ae80af00da3ad4754820d091a01641db94a51d725d3c2fd81331d7d08361fa84ac82bb02e40f384e902ba033475a8eb7018e01cc246963d0fda0edc4828eb082bb4d3c0ae820d1d6e3ad4108c06d023214bc8c6861f277508361db80d500de08241ae8ac100ea049c3f68eb72dc63ac20aec0c7080d04ce3369280818f3ad42978eb6817313a4067810f0a3e031cae687f526aa04cc06680b9025e3ae475583b70ab6180c0bb83f51d6218741f79590826757343f992b3272a1fb44389285019e043c28f80df316605cc09a8133041a0edca79815d1d623adc29998d2841b033c087851f29e604be7548eb91d6e156cb50962f0e3a3afa067c3f309ba01ca063c4e903ce04bc08780df00c6573420f87ed018e033c06680b9250a0fd47588cef1d560dd41f7928b0c060844adc8805041a103220fc3bd021e147c06f95cd31661fb43f9813502664a149ca92b302e61464b5094f302bb043c75483f51d6233bc7558ebf06ea4a2caa283612b72083420f815c8a3353cc75b45178102610475e450d810243e2285c081220114260668ebc89fb079c097437fb0d203f2187c0f701fa0dfc18744f781020a8a014d3eb102a00a2206c40d02b913a605a81ff269d13763f993950fda2204087851f026e188cc3e44d7883a4632268cb2b080a2c5a25dc1e11cbe623c5d99845080d12aea97961a810312ac066934f010102be05796e88973033428f93b6896759d4a9290fe895f14ac28f82f6895b4a1c03944ab81024f7475544a5876e64f41c983972b6212cc0099682872317041c8868f2a7249b45eb40b3876e54cc0598396893b1c94088851f25121f8c44f86b119fa12c2040c07b0101123e06a847c890b10c458b447f963a1864592447d9642101459b446b824e1f2456384051591119e04980a688c35174a1c445f80f65c5a184c52506110e3e1b5838e85130dd414442b3819a3aea083c107056510be1db842e8243133c090445787b6626a22ac4952d4511060488008887b101c00443098cda0c2221bc42d326d0c2e01a830a87eb011401d8eb086ab1f341aa87ce85d3102ca2586390b3607f4a2742158cc61d7c1d040818102024c1fa80b5042a0ad20ffc0cd0169039657b8aeb05d22ba205cc0cd1d5100b601680e50126514408b83f5017202d20d7c0b52a4a0ab2065c0cd1d1900b601680cb01cb024c0b840cb81260fd40ff80b50172045c9ad875b025206ba05cc1af025a0972016c43701263fac06580cd017203940e6855b00ba00b43f14215842a3a9221bc09303260c0415a834d285620d4410855b1bc202d2217c3b331260044a99422d83f214d43a198610c62162c306834b25ba1bcc15d822c883710047384419876e4fdc01a802b2a6615ec207844f052616e4b194417aca2105cb718f56882f1f849f48e70882b502409f8c05218d100e09b84028103020479c440b877a21da201c12d1ee502060408e70880303348d58f5c810300ec1fa92890fc24a1428580808743250c1d08b4687ff2dcc95d43fd8a5e0fee1db840687f3) (q (ReplayFast.packedGroup 6 0x5c4431680192d1652cc0f195fb023a03ec1eb84570b622f7c36484cd080a098c85f94dd1d5903ee00486b70e8614d401940a592ba4c644c4408392c24c644c5403389921334b2484110869006600c803300b1011675e850d2faa435200cc083006602bc00c80810a8604cc0408f252a26487200cc033020a011404181b7015e0204284800f076e64f400c8aa1313215fc00a80110762079c22281992c36600200cc3b72d4201b400c8081005611146d7802b08760edcc9e80810a86182c05980fb297600446d686bf0766107493680a50a3e57343f887f3112e4e54959846d02e612c43ce910c814b2f5c92c404f8a5e4de49de95b12a1a564c314973705e1011601981c3015e0204284804f0102150c0d7804529c6142a027c033020a070c05781bb001e01ec052802b1f0e013a052c00f0102102c20e90f930fa4402027c3b7327a00ac05980110766013c1ed84952a62068c6d682930d1e16e2027c3b7005602cc00883b3268664f403696830c1a182c272829305020a34027844f02aa1a4405280fd0de6049c18383130f8e14ec20341c380f607dc0198105015e02040078509038602040d781d71a0a50c473241f785160a1c0aa8bba83af06bc022848d010201b4a5295b12eca445ca7191008387123401981050376003c1db993d03866264205943f0931070e0078105006606ec1db8cbd0c1a64f4040850901aa01ec0158f872b620e541c98011220254bc31383b3026e1124568995109c906ee040826929ba09ba0dbc03309ed06be04090e2820b00cc0408083020a47dc7d794f31e11041608280810a860592082c0811fa65f547444083810200cc0078083020a14bcbcc80af222e059604080750fe21f949448ebc820b020475e808129ba4402041c081071a6104134403380da003c03d8609001258e41eb8495091a04140418033029a0e6ca99805106750536b4f83710865020e0a6800f0c1201b41eb848d0942059404190cf2faa3ada041c1110a3e182403683d708e604dca9280832aa63aba0b2d0f329ba3ad2082c14d001e04140d7811102ca06ec0db8609094253cc35a8f0e836f1824004806d07ae123424a84a1076e06dc6d180fa8377003c250860900da0f5c24a848d020a06bc0a6811102ca58e47418d370cbe06dc7db97130fc24a520dbc0090c1218b4b4f8dac82cb54940678e70820b0534007860900da0f5c23984a1035e04440db81652aa204120dbc1110a3e04dca9280cf1cf64f3c041889c835f003c250860900da0f5c24681af0299020e1f992851102020c273820b036d06be17187c921e605a6a928eb482cb3a0cbea8fa8829b003c0a6815d812600220a6c00f0c1201b41eb848d0942053485f87c92a4a3ab20a6c00f0c1201b41eb848d092a58e4250814d03ce197cb0d414d81aa003c00486090862171c0fe853b08ae4a7c20385df078a6464c0b411b821e62ca061c0c302d2025a08bc12d026e454a082d4f31e05027e087809f29aa476a05cc0b92a0a3ea4a2a8fa281733dcc43c8f6c813f01ec1778caf224d025e56b8bc502ca2d52047c5130a3e0baa034d18d2bda0fe2032c52f090e1144b78403b880a2b52007c03b001e016604984f68077003c04780ae801f003c02c8069012601941808097074a0fb412e80b5056a04b401d4065822e51440c98301022e01941d288ab0569025e08d96fb032601960fd92b12a9a21bc10c87eb251100ee01d93e930721f8a018c265270e02f40a6809700ca0f7c0184069811e01a404240798e3e232a034c059001e023c20d852f082e62647388f6107fe3d7a02cc15d01720af4668800f00660bd41d2807900b20fb40d74059806601a4b7c81f704660bf4156887903a6016465e860f086e59a4a8f93be80f3003c01982f5074a07fc06a8cd100d201ec243820503760c0414882df056a5d549dd9669013e0f1c018993f2812131403c812d05922c3c5698b0908b213c458540798476097c38f8078813f003c668806900f6121c0dd8291277659a4baa82b5040a00cc17a82df06020354c9c94170bbe17a42f681c30326027c0eb8531020a4e1a0ebc3a507da07fca04825d025a0b24c1c8b0f15fe2c4456d8b0d0fc6096438f928903ad06ee034820500660bd4b7c823305fa4eecb3488a9277e14c4a04415d812602e604780b90109031e2ad8de08173023c09780d5001e01ec0638f5501720edcb1e814f08062b5205cc08f001e02e47ab412f819a39c2063c12f01723d5c063815d037601b424683d70c2234441db8407327a4ec4a998dad002200d418283b1312e143a0aed63d076e3d52097c0b91eae031c097815d0377100473d415daa1e01b424683d70c1e0edcc9e84372e9654cc1c9873b006a0c12097c1192a1e01b424683d70c1e14bc108918d32be187ca9e8e7b0e9a1d1c20980cd25ce3ec42958af0818f13f41dd8e7b2c7a100205cc39d082e0a5a007c08f001e02e42338f5a817302e4bea8093016902e6bea8e7080f31b845a44063985a08fc63e400f801e0c04049800f011e3d82007c079001e433403c809300f2003c0478e7b019a147c06a84312fb21342007c093001e023c7ad400f8126023c738851f019a0354235800f03ea033428f8aed080a2bc2007c08f018e147c09780cd01aa003c03183b7080e5a8423e892d040a02e430785b108d2195a05cc3b70172) (ReplayFast.packedGroup 6 0x62dc42f88df064e0cbc31e85c10ca22cd207dc43100022caa07cc127158103b623986a31bf1038e0308373109a508a05cc0b9019f038c061838d00e20702061d5cd0fe2572c0e940b9b1ee047c04280b501aa147cae680cd0fe64e540b68129126e2b02057c26f00e20762052c51f278d027e0e9964f0699025eaad8c0c81030434b5c407b83fa57ea03cc06f2d4e23b408e84d680cb180c03c4059af2a0cac1eb40518e3e1c9417b404f8d2260a2022c72500ea4d9c3f983d32566094201dc5ab085d00cead192c31b5900a615a871d0cda650a00cc1772525003e036848d07ad002e007800b00b1003e040800b001e03fc0b28f62801f003c01998790016006404093230076142401480ae80770204005850901aa00ec0078033003224740f38045090e013ca52404580f6053c08b8abe8077002c27b40338016020402280810016003c00c84f70a12035403d803300a2053c08b910d0a5600ec56b4051890e00cc29783f680671d0c29a84c9006656d2005c00f02ba003c00c8051023e63dc005806900ca035404b9919014a646404f40a58c12053420781a50d39027e0f38609001258e419983d72abe62fc1c98233080a55d427a8b2e812f00243048ce52d421db41db865701f208cc94f4069801218241de95b70afe4ef431c823d0bf21ef4174406580f600640a7805131ee047c06a80ed157e03340978eb5019e3ada005c01900a263dc08f800f0012182403d806500d2002c06a8097013e2884b9e86bb04fa4d140528159157e030c5a740a5880a258423497a70bcd027e30495fb0c5a17741198658812f003c0288019023e63dc218806500160354304809f012e10f459780a50bbe4a7c11f823302b255d427d81ac814b195c32c84f509f608e449083d6812f18240049457006e01ec04b8405253e2584361857107ae179c275943b1971027e007800b0c1218b42c095fb00a2006408f98f700ca01a404b81fd175a078c11f94b304b6431a005c00f00ca01a402884310c12646406a809f087a2cbc1e283a70752195c32c84fb04722484005409f813e003c00c806500d20144c7b811f001218242028961012e10a4234929f2aea195c361931304721514c0e85e6813f003c00c806500d2646402898f7023e57ec06a84310c12025c21e8b2f04660f141d38658812f0024304840504662584234957480d300243048ce52d4214cc3b6865700d2178c08a406980125a84299876d00d21cf4304865719ca58e41e28237046616c41d3929f0b2e51140cf95ad02b501a630486570c5a1f2c3e285df05760e7a032c0510862003c304801900ca14ec21e8069012e035407d929f047e07f45008246812f003c028991900f600640a798f7023e035407681ac80d3003c02880650a7610f4304862d01f6003c02880650a7601ec00c814f086263dc08f9919175a57ec0fe80a480cb003c034929f01aa019404f807b0032053c028843131ee047c11f82332aea1ecc4d98159035901a606a8065012e01ec00c814f00a210c4c7b811f001e03ec21e87bd00d1019604b809f00a2003c30480192bf618b42a88581296602e40f1806481f7035403d8019029e014421898f7023e003c30485e90bbe03ec0d68659079604b409b820b1d4a3b32032c01931ee047c11f806504b605a485f40fb80f600640a784310bd206b4096813705de55948a440b98466528204bc051086202e403d8019029e63dc08f80d501da06b455f8b510f7a5cf4232809681db04b409b8403041a452205cc09f0f0601ec00c814f00a210c4c7b811f001e0296304862d0c2a5c44a59854d03c60f5c4ac897f12ca25344aa86b3025a04d417682d2813f003c30485c680d31c040d64065803202e40679791013d01460078609001258e400c861501aa014403480ed3232029424384630a5e58f495583b71b72532c0f3811d0dee657c8c6826d0e6e10ac1c580650d4a4a7c3bb9449047e0b0c2d98921145a2f4408140a5801e0144076807b003201a406a814f01f6047405240ed8012182420580ed277902963049919014a1cdc0828013026604ec94f839b033212f4500413b98e21734afc413380120edca9984bd0879041630494a5096a04cc24484b7034d02960f386092c7257ec31685770b12078c9ff83d709960e2c11f823d124e02945189157218e0b9c5ae40fbad16003a034c0090c121adc3a185352e9e0e2c6dc97d280a3035400780090c12006403d8051090e118c2978db9023a03ec8c6806909fe4d1446093fd145a040e0d290c70206422a028c00f0c12002400c968b023a03ec082815500f60354a2b803702c21cdc3a4805102764a7c0cc8a01080a08cc11e95750d9637b20ccd8fb046255d209dc00f0e6e006408e807b029e18ac04186090bda177c09d970e80a358e41eb80511946115a0b0c00f0c1204140049457006e0064b45811d01f6055403d814f0c5a05841ee819909910586304963907ae0144b294155877660ba082c00f00325a2c08e80fb0c1204141e2843d02c21cdc0aa84b482c31824b8881610c59041600780192d16047407d991901aa041439b813302ab055400780192d16047403d814f01aa00245008199880a020a0aad8fb047255d2099c60907ae12d422b84b7302e10f2082c019001e5a2c08e86092bf618b4082801b31da1b2496f964d17bd041600786090012))) (q (ReplayFast.packedGroup 6 0x7e401b405b88ea0fe41619763051208ea01bc1130c5e65642a882cf0585008e24d80f90276007c1f683330046102c20e987c80470fb4199955d003e02d413283ed0666008c0fd98990a0e11d4267849b0a761e0cae6810f014a12e43fa87f108c25aac09888370fca109c16181bf0431008e011806108dd008ebd882c2803f04ec00f83ed06665abc05a401f825a0ba415983ed0936099407c8333016a126c1dd96a1041e0e0403a87f50fe220dc3f2886904220f7410c8023003e0ec401c8036803f0b141dd96a104220b4c199993d07026264222801f00b64c82011c3bb2d420844169993d003a008c1d88181088a4c8400f4037816a0eec25d8333327a083c24d838100ea1fd441b87f10fca5a84108886907ba086416282d30fe64accc4c8505006e154402d932102fe107425883850522064412c405b8c1a060424883d90036048c1d8895109de60f201bc33309360eecb508211058a0b4c1c080750fe21f94c4c8505003e0ebc1d885a90036060424d8431066602d424d838100ea1fc43f2993d02fe1a94a5185f9293a1aec37486350c5a0f2c11f8127019a11745cd93b7159e1e84863401f858a0eecb50821105a60ccc1c0993d0976626405a8445089613bc278801f30de049c051803700720eb4066805a814717e45fc823704820d6201bc0b5016e033401b80a3123a00ba10cd781000a4fa2108c3bb0afe2a8457180110b360ec4a2784430a21083e1dd993d041e079c2bf8aa109f22b8a107c1fd077664f425d82d3041e0a4416195cd019a12e430387f50fe20d6c41b87e5287a082c12181c5150a01542a880392c3611141d8412d87da0ccc05a82112d5e086409681f68423126c07c839d07da0ccc05a8433083e08440f383fb076e00acc9e8435025a14cc277844503c600cc25c835f05ae096c39c84aa886b13cc1064211873a107c1c681cd025a08146de82108867126c07c839d07da0cccbb1838d025a5574102441f835e04b484d441bae96046439d8267014222543ad43f988ea0fe214fc147053d105e29586e10cfd0b861a382e08827183c2dd41ef828e1b1c2e940b5816a02440f74191906e208c0bb8190882310a495742af8a6a1d0c1ed4169893605a2096c12d07da5574199412d84da126c159812d01f1025604a829885530aa463d82af16250aa615382a91671103e04880f8881b56cc3024403980a0ca41d244018d761d421ffc13f05290fe6283961e87ef15446d643db80e65fd43f883db10d2529c31642efab9a4ad4b0542d381221a84177427785a607dc13b81ba87eb054c14a43f39bee5fda1f7c08d07d905360a68b4687db024c0b043e9876e0aca1efc1110a3e58821eed423058500b6199802d04e90f46ad197372a1907961de857f081664142f881e527f90f160fe86350a665a841b583c50bd21f3a1e5d67701b6536cb95430b886e183c007424d86164ddc035842b086e0e2c1268162836b37dc0da43c38a260ab21d4c06b08410e7e086811105fd0a8e24d80f8826f04dc15e82a306ff0024180837f029202121bfc08d02c1032e162837e80b3033402c400b8016032a1ccc00b2d9d0e460058df281d3002c074438d801630d21c0c00b2ef1037600580dc86e3002c964435d801635da199c00b1e710cbe0058d6c8657002c6b7432780160e020a0c00b02810876005821c8613002c82943078016411a17ac00b1ab50bbe0058d5885db002c80042eb8016353a174c00b1ff10b9e0058fe885bf002c6a642d980163542169c00b20a90b2e00590228437002c10d42c380164092159c00b1fe50aae005904c8543002c6b1429780163592148c00b20290a2e0059010850f002c809427d80163faa13ac00b20c509be005906884db002c7f8426980163fea132c00b1ffd098e005903484b7002c81c4259801640ca128c00b2095091e005902c8477002c813423180163fb210cc00b209d0846005902a8297002c0a5420d801641aa102c00b208507ee005903c83ef002c82841ef80163a320f4c00b2061078e005907283af002c82240d78016035a0e1c00b204106ee0059016836f002c82041af8016406a0d6c00b1ae9069e0058d7c834b002c6ab40d38016034a0d1c00b1abd067e0058d70833b002c6b94199801635ea0b8c00b1af1041e0f7956d020d03e600580f882d30fa404241518e8e5d2cae2815082cb0214080825c825f01ac24383d72bba140c2988653025e1dea09bc00b093604da0b0c00b02e10576129807104690296ae687f3272a02920adc30102b3074c00480710545055607081e8829f0384137401f803e548c60a414d968a1e145a1413b80163ff209bc63701f104d60058ff682671824316843d07161312097c4910e160f5a096c5c1005611141db81e7016600442258c15002664f48a783911b59045e2fe929a822b047448e41058bfe1804a164103ab6236e207dc00b20dd03e60b880018002029a02cc2e30592016456140ed878601c418e4001811a0002067c38901c20e32000c00101730c0407082a28003033c04280b503fe043c28f80d51bee012c05c8cd100d6573425c87f3272a05b40948339126e4994a6980ed044603e417180fb0002529408185412ec20f44328819d2d49040e03581811bee0b2c2e9844507a21dea000c43100022bba07dc6150a722cdc56f80fb294a18343c08b3d0f2a) (q (ReplayFast.packedGroup 6 0xca407f835b019a5a2201fc20906de09ac20a4031880e0582011c05b00160584011813b00420ba40b0803100160edc01080b5019a0354ba78265042a0bb2018c0b500570acc010943105d1002e136802105d2058428983ed066602d4005943126160acc17397170dfe00aa010c03f04da007c02d806f02c214bc24380b501aa03340108463094204cc3a78391022900860b080b5019a0354297801f277a079c010806d128624e401883d1128e1e9417640218276058400f852f090e4de40f393bb231a03fc1eb85fb00f202d4066805b076e18dc01080750fea1fc441b87e500ae010485381a30542001203cd63d02c100fe01f805b87da0cca01fc0b502c214bc243801f28421f8c066974d05665c5c30486ff2d1603a403c403d8ab61cca002d3e9279a001401f803d039e58640f6833d06e1010e09f8a31013100de06e826c8047010c01580b5003e099401b8023052e06240514043877a102c215842d0afe079c203974f03ca12f431686db297500de0fb9431041900ae00f8265016a00dc1db81e707f65d3c06a84a5085e15fc962802b0872033428a4037806e1704a34826c806f02d4132801f05d2010c01b838c80870e34157822d05860a440e693cd0fc61fbc40f96b12b1e06f412c4037819a0bb43af8667006e2f8c1d0401f82c2007c016c0930665007e00f80070269007e021802d003e099405a805b00460c2202dc0b504ca007c0b0852f090e4de4021805b0312008c051c1bb047607349e687e30fde207cb588de1037a098a02dc1612c7a007c5c1804382c2007c016963d04ca02d41db990305a6010cbc9826c80870edc2e0852f090e4de41e8803704a207a4a1083db2b2a1f8c39b80ab03864f341d38445038a5b1c5f840378cce105a016c02d003e099405a803700460aca01bc3fd02c100b60a4826c80473144a269294803f058400f800704ca02d40f38023026a14bc24393bd26f200b407d83fb03ee4a543f187ef2d6201d412d80ff02064632011c01f000e099405a80930bfa0ccc0108275019a636c1de93bd04de198c039984d26da1fd4155871726aa18742a89291072600441d880d509de54e40a640218a5e4ef4134401f800e099405a801f0042024c19980232c7a0eec0a4984d03f5008e0a481b68043007c01081b707da51a419940218a5e024c1998407077651a418381fb252a07ec297809306661f8c3f087ef10e233dc21d96b104b21d3c6dc83c50c1a1c5200fc38d0059001e13283ed0666007c0038021004655e40a4803680470084193804304c9008624d80f904ca00840118043803e198405a851f019a123a011c49b01f202d41f68333003e001c021805b0046078c299814903ae101c1db96af03ed008e1f68333003e001c021805b0146052401140a3816a0fb4199801f295a05241288533080e0eecb5781fa80b7052c0d7820d295a0524102404384ca007c331871d0bfa0fb49b683328043099400f83ed066655e41f68333003e0994aac83ed003e00840a483328043001c00f80b507da0ccc13295cd0fea4d5402d8043022e155402d95cd0fe64acc3f887e5021e147c05293cd27d212e418b8b410672071c0e5803d08f2008202dc0d3065e05c40cf98db0349010e05a83ed0666007c13284b9066617f4ae687f526aa016c411804304f209cc0e3817506c6263c0c540438666043c02183390149016e39185610c41010eae687f3272a1fc43f287f51046043c021805b00aa072c1b1885d10b609ec28f816d0152028c38d84792d55028e03095cd0fda2f0c08780a3024a5a52051c061079e11dc3e88179030e22dc391962e80b7001402d81cb053a062a02dcda906c5010e15380c525a900de193832b034e0bd4c6d81ac8047035c0d781c32136636c148400d821e0292003c265003e0fb419980b50046003423a8507062e17f403080730fda1fc43f98a0f0fca4acc1bc800706ee0b7c16c810f019a029425c987d0272582c02a84270846042a006c0610bfa11d41448037093603e400682b3077a17f4030849b00e61fd43f69355141e18744e78551047a0e4c94885f90022116a006c49b01f201842fe8475051200341db975d1496283a006c061037607dc2ad81cd04ee0034bd788c6806f126c07c8475099e17f403094ad0832141c14481f70cc200dcbd78c0c8047008c136403795021014525402387e211d42fe80e2803f04ec01b81fd04ca007c1f8847507da0ccc01180430586141c07195e53291010e0118265003e0fc423a83ed0666181c071826c804702d413283ed0666018409d801f08ea0a8c01b802304d2016c1f4804280b70fc41ba8c5101d621cc425818f0bf6171c0f44043816a09941f68333003e08c4ae687ed19ba0354066892e806f008c00f83ed0666099401b825b00b6075c1b9804280b70fb41998023006e096c08982a3003e04ec13280b500b65d8c84d95e331161fd43f98837272a4acc123980b2f4a50e421382ef037e12e202dc3ed0666008c01b825b04ca007c0fb8375008760d4123403787da0ccc09d82a3003e099405a8037008660d4003811300ea1fc43f293e90169010e23a80eb0c0e0fc4131804301c60962021c49b2ec60edc1fd82870a0a073454283810aa2010cb144037816a0fb4199803705160b2c0e695d9311500de151813b003e0fb419980b500c20b2c089805b0bf6) (ReplayFast.packedGroup 6 0x1cfc3f98af7272a05cc1ad82f304865b245734047800e012c932822b025205441d283e102da4c24b584023800e006c046808500360af4004802a803b006c01182bd06fe0072017c01b07de0212011c013000e006c668801d044e0bf4021800907de1234008830b276a529406a92bd098e1cfc9d780ff04ce0284229804b24ca08ac09480f103fe0214009801b074a3344b5887f3272a05ac1ad802316d600d4a6b802f032a090a011d84f04122ba40658ae6803b006c1f7848d003a5d7c013401d803600441e1801b016a033400e812901fe0fbc0b68817112e009c009848d00221d0c1eb98e30c1a1074bfd834a803b001c023801b023203542468011016a012407e801d2686008c05780cd0a262cc421f81d28047001c0098cd124ca0ed4b3e8223043e08e401184e5294a0f22024c00728de012493282230905012600380b508a602bc066851315ae2cf42708b30808f001c08c80d5091a0044141828f0526011c0a1809d018200f40249511089901260038cd109060882022c0070d4a4ebc2d394128083001c02083228087001c141828f028653fa020c0e1077d00f600381432801006600d8009016a010c00c80070c6e006c05a8061007a01cc3f687f310e24acc02281a9032e07448cb804107d60e8c2fd8f34808b21c403081cd038e0be411283ab045e0724087987d2c16465c02083eb0746585c39184090209010e1c48323063a593c190403f800e089c00d8009016a090c0e28043007a0704020803e807b006c05a80730fe21f9494c81c9007a0742021c38905f60c74a5595cc807f4bec00cc1c102f6063400c83528077001ca7e94fe806f001c14693f108265ff2019c1b500e20cfa018c0ed000d00960888045187e17445ac402386aa60549ef402181aa2ffa00fc313291100460038493028e008c010801d0022012c02380fd00360004113805327264cd434d8031078e007c0198351004900ce32e85df073500c600380230042011c025801b0926000402993930d3e1a4499a8227011a128400e809b01fe012400880330b7657cc2a086ed00620d3c2de817a806300c41ca82bc8067001c0118021008e012c00d84930002014c99a8011072a001c011801b00020084023804b0926014c9c9869b028e089c04684a1003a026c07f80fd057a009416a83a500620e241ef82fe80630524476842505f500960038147092603f49bd869703d60c3c16d4023800e02440038013011a0094249814726f61a5c018808b24ca007400883c701fa0ea40118347072e0e542a393bb0636184a018c013000e124c0a3937b0d2e088c119803100660c6cbb2826b053e0cec9754033800e087c012822700620ea42728615107e056a018c007011a001c11380278172001a012c0070026124c0a3937b0d2e006c01285a1044e088c046802701ee584400a80a1006200b415e812f068e02eca0b8d848063001c0098493028e4dec34b8181264252fa013c007004a16841118493028e0464135802701f900b600380cf0057052418040278026001c04e80f3003600942d08c53044608e408c83a5004e089c10f80d50926051c097802b005a130421485d3310a1ec4178402d800e006c249814726f61a5c20184c5094e360427783fe805712fc26180770805009e00380130926051c9bd869704d604bc14f80fd28024e4c00a83b909b60e5c1ca8f9d0ae610446024025800e006c249814726f61a5c00e80110096011ca46809b01fa04640438023004a004c00383470752046424981471652174c28184bf27260e6c34f857f0c250096009830b16520e6c5fa83948047001c15e80850292056a010c0070b42089c207401f800e012c04883c080370244003401380d6001a005c1cd0341001e00d80b5002609a40668161000e007c176853301aa147c58d800b04da0edc15996af0059002e005838301ba10c4595401f8a4a004c3c18007003e002c0b080d5019a1b8423e866d02760fb425099190666047c7368acc802702d400982b32d5e016a009c00701aa007c06682eb001605841dd971f2876004405980370909001e0b0802d0026006c005800705d211d428383f932920e0438b807b2e2d006e00581348027002c09a826d000e006c174823100160fb40348269016a0ccca65827d039a004cb2782b280270584009841d07ee2a1200dc0b505d204ec23a801b05660dd41f58f6b10e65524118401b85d202d40b083b7007609a41f683330026107411880731b5a0e543fa8551006a208c6f0827c80270584049987d0665002e01181610016004c010803b05d20acca1880b4802702d401581610046002c1db993d004a182421e801329ca12d4244848b0c5a079ca974013801605841db8023004a10f4010974f0066006c00982ed076254cca3184bd051e010c11f95fa804b009c012800b02c20edc9fb857b006a54cc01080232e9e00ccc9e843703320d740ce80d91f0e19b405f40278016058401280352a660edc010801b0762518c05e8031097e020a012c00b02c20edc0108023004e5e140124027809a0ecc01f85b10026009a026c011009a0e5ca3194370b620eba01fd93d07620ecc7c385b1086d00960b0800b00460edc010974f00660e4c182839500220ec41d985b12a3e004c227828f013200c414192f125b60ccc01f974b05c2009411f813f05d9009628280b5004a)))) (q (q (ReplayFast.packedGroup 6 0x114a7e84530a7e00ec06a836909aa2cba023c007007e089c0058017091a00440078019003602d443f803b8a7e081c01d403f800e089c0058017091a004400780190cb6184432e82fd0036002466886bb0bca4ebc3a980a1023260c4c6392e70485006697c805f0089003e0038227007e003c00c801105fa005c005801b008e638c9fe827f2fe25274135804d074900fe008801b001602d401dd103286206aa007c0070022089c17e80170016334401f800f0c2263ec32e85ad009e0d1416d83690075013e00382270016004401f8017001e1844c7d865d0b5a123400d8cd105fa010c022814529fa377c1b482b9074a14fc026c013091a006c66893b503fe0f0410b8b00808f006c005853e807f006c005853f007d01167008006807f0b3403f803f0f461e6c640403f80fe320c3d48cd4802f004400b4037800e05a40a383a530de0d7c3909770802f001c00d8017000100ce01980068043044c73380f50605005e00383ef002e006c005851d0a7a3344004822705fa010c0ea80210cba16b401f823f006d00fe0058cd105320d940938da4806f002c00d827f06d20ac43ab83a504d60952010c0070036089c17e800b31f64be4168802106d20ac41d2823f04a9008e20780068043001c3858cd128261dd42d6803a803b006c00581ab024200c200cc2c100360a14668804301b5005e003801b0016147429e85c119a203e431b8009044e0bf40218017293a0074010960f0031008606680b480332cdc57d8b131606006459d401d88021c0c01b4019866e0bcc3d08044802f001c00d8cd101f2089c17e80430012002c28e853d0b8202d400c80cd04e2005c14d80db055100661668207009e57e4381844f2cee1d443628b2e802f001c00d80f9044e002431b800b0a3a14f405a82f722060c0c19a8475019a236441c801707ca1c8c21384a9114e4e6cae6808d069d005e59c8c7b188e4d4c19b8bed03660872005c007003633443c18011003a03e429c86370012089c17e804307de023c005801711d600842e08023118a4e943b792690076090c14d86eb00321f3c22992d70eb22f84353803f18f6311c660833703660cd410e883911b100fe1f28cbb08b232da011c007044e002431b80b50362077407785ad041219741218c2915e2309c25180d102ae30aa010c0070036007407c822711d6005c00583a50022023c1f78cd105fa010c0048539016a008c9a992cf047a090401f82810042025201fc043007651c415f813d25ae02c43ac40238036007407c801707de002c0048011011e0824003822705fa002466880b504860d9c1b694ff004304a40114017800e006c00583a5002200740478cd101f2089c17e8043001214e400b804b24ca240411594fd118a535cc01824300320084b8e86e703be1d646ee80378c22196a010c7cf0f9a1da496b87590d22008200cc8eb0b561bac2f981670f9d005e003801b003a03e411382fd19a2002c008808f0086002429c8453002e23ac0ed88c5274a1dbc01d86eb0f9e4b5cb424017800e0e9411382fd0c6e334401b83c729ae30ec5ea8c910daa00641b69271047e2c64b8e86f30d7a005a00cc1b3016a600c6378c65066e0a9412482e506e23164064932f1635002e003801b19a2007407c822705fa010c1b5800b24ca0064c1681e1006e535a00cc0070036007407c8227001649941f78011007e011c2e08018808f001c00d801d01f2089c005801119a20bf4021926508a60dac171808f07de002431b85390f06037c0238a2318ea30e463c80ad06820cd446c88111072050410d843f09b2137c0e081b9012e0c72023c339008e311419a88e30fba057c1b1804d15f5011e19c8045008e087441c885902be659459b804d8536036a023c1b317d64d4c0be403f800e002c1b582e30036004400e808f01f2089c31b85390f062f2c5e28bc1066e00fc022c33511b2238c41c87dd043a09cccb2403f800e006c00e80f9044e002c932836b0022023c1f780090b82011c01f400b800e02d400d801d07de04a4022800d028a03e4008808f19a2089c17e80430012011cc2194d70015011e05a81f50015011600380470e821cd40a2801b19a2007407c822705fa010c9349843008a0c4419280a10425011e1b5801b003a03e4008853906321f2c3b48047000e006c00e80f9044e0bf466886e5008a1b7c00883ef009a241c09b80a6809b04a404780b5112a115420e804d05fe0b74c2881c0809b01cc3f8889703fe11c2023c01b003a0dac07c83190252004404783ef001202d4b8e8e6903ea008e005800d85f200340bd400b80460e241a9818d018e0334005402380e61fc43f280cd279a046c0e68196803b001c00e801b008e0af4011808d0059007601180110e8600740fe836b02320cb4198838f2d9a5aa415b401d80360e9402680b5019a0fbc02382bd003a14140428007021a0b3cc598551025224dcc30404d800e012600d8158808f004c003801b091a33440248615008e0fcc0ad404987de006c01180268063001c0aa8030808f12343a184cb01fe006cbb283ef0c2a0214003801b074a07fc06a801d0a0a01d43f9939502da05cc094835b02b6001c49b926507c60392011c013000e123401194a50c1e006c06a8cd1044e0bf41858043011a002400e8505002207fc017804708a6058c20d826704120e941f093af2d62) (q (ReplayFast.packedGroup 5 0x40405a8481279604c4271400f816a00bc0e695d900e9002e00d83008013001c0ae80018036002c1f7800100120d3c008801b07de00040048183001e05ec005834f002e0e941c4855900ca0d4a004c0070002006c00b83a50016006400482bd021a01d43f99395003a04a40a3814906061784186401d800e006c00b83a50032043405a80750fe21f941138e308033006c00082bd07de00b4000801b0032004600881528033006c00582948003002c00d8cd10002007401080230032009c0128348804f058c0034025803600740118035081a0074007801b004615b4005838b002214fc06a81ff1659008e1f7801b001e02d4042809f032500860038049003b004c0038001091a0fbc00d8017001e334400e83f328ee007e1d280b5010a064c1a696b1039a1fc43f281ff00b9007600380130096006411385a1003633446fb804300020c2c2468017001e002c29f80d5276a1894b9b8bfe80330fbc00d80268003001c00d80190012000200cc0070036005c1f7800b003214140f7851c8033001c1f7801b002e0e94007800b016a0064070801d05ee08a4130834f062e0094113847503566354163401d8036002c0078017074a0fbc00c80510eae00740bd866d0a82330a00ec01b002e0e9400583ef06be01441cf80750fea1fcc42a9395010205bc162812930de14f403140198036005c1d283ef073e002c1c4830305f6008403a84750fea0c3442a8036802f001c04680170036021200bc0130032005c00d80090016334400e8285052a0c0401582b50cda0af4ca1830b27f50076007801b0699006600b801b0012003c0058295069a029c0148300802f01bc00d80270036008c008800b06f5003e003800f002e006c00580b5002214fc05783ef2862007200bc0070036003c005801107de005cb3e83b9057a0fd40164017800e00449a180170032088c01d803f0112123407e801f0eb500ee0039343091a518c0a1803d0eb604641354019800e00449a1800b003614fc0078033002e33440219265089e518c0a2869f24d200ec2d783a70442011400c98e2808b001c00b800b0036004429f83ef001e00cc2468cd12f321264269807c80331a6c348800b0ea60064b4d403b8026001c00d800f006633440219265028a49a400b83ef091a499c1dc82bd007600fc276802c807f002c00d80110a7e638a01dc691002e002c00d80110a7e0fbc007803319a217cc37882bb048600ec680802c8077004c34f831500331a6c348875325ce60c2007c0070016089c007804b0b564994bb692c10cb9003e00380130036334411382fd0086005c004848d001602d4008800f003219742d6803f008e) (ReplayFast.packedGroup 4 0xdf405a810100ea1fc43f287f5106e136c020800503e1000e0098007003600bc0058149057a089c05a8019020201d43f993950fe21f943fa883700de038400b81b500223344066800303b20e1c1ab800d0372058c21081d10bf608040bb943d29da0b241d28343035614acc598173025204ac1b0808b073200e40d98054801b006c01780c30169000e00380b5019a006c017800b02920af41138019020201d43f9939500de241c9328129014a05b40b5850506b6000c04784af001a23ac3b6801d2c0e4e942c181968007001c009802f001602d400c810100ea1fcc9ca80cd044e4994094816d0a0a006c0a482bd120e1fd49aa8017036a334403780010006008c2438421277600849da84c70c1e00540bf85008047004400d800b045e00740d440218026121c21093bb0bf6111a001c007005e040400580b500ea1fcc9ca80cd02da14143f887e50fda20243fa93550036334401a824d26ee2dac9f4857b00064ffc07383d3088d00660038013001600bc037801b01c2005c0da801119a200041258253046a05241138203057a499412f8129003a093c01a82570032180c03985050a3e1fd41229355090e4eec2234017805e613405a40118022005a00ec02f2ae202d200cc01b000202d401780cd00de0594c5940178002006c12e4011805e))) (q (ReplayFast.packedGroup 3 0x2c1d485fb00de000400683a507ce58d43fa87f3106e4e54bc9968d016a03340f9852b30e90036003802f00de0004001844101f20594b908dc68017004415640058026001c001844101f233442c89477063e16349bb81f900960fcc25b84968007004c003801b002e06d4008802f001602d403780e10032040403a87f50fe220dc3f2800301f2053c018837d079a052424382bd294a17ec006820b03e20014a1e804109b60612006c013000e006c07c8487294a17ec02580b5019a00bc005810100ea1fcc9ca806f01c23344932812902da14ac130800d030a007402083b900cd0036003801b001600bc03780e1079a) (q (ReplayFast.packedGroup 2 0x1c0098003088203e4005803319a2003418d8005005e01bc0048ae3003d0036000825d000e02d4001844100160af407c802f001a0ad400883a503fa03540c980cd24fa5e4c1e4834d0212066c14a4011800e00bc037800107aa02d403a87f50fda1fc441b88090fca5a1c083400d800e000c220802f01f2) (ReplayFast.packedGroup 1 0x1c048800700061104017806f000203e40068005001205941d285650326003c1a6400980260b8c004802f00de00041ea80b501aa047402c82b48013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38707 : (runProg 6 (evenMask 217) (s38707,get4 s38707 0) p38707).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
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
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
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
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3914 := (m.poolC true [21] [4, 32] 0 1 (by decide))
  have Z3951 := (m.poolC true [49] [4, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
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
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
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
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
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
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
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
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5938 := (m.poolC false [51] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [58] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6033 := (m.poolC false [5, 9] [24] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [58] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 12] [24] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [58] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [58] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6151 := (m.poolC false [6, 46] [58] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 51] [58] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [58] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 54] [58] 0 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6433 := (m.poolC false [20, 51] [24] 0 0 (by decide))
  have Z6435 := (m.poolC false [20, 51] [58] 0 0 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6445 := (m.poolC false [20, 63] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [58] 0 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6675 := (m.poolC false [46, 51] [58] 0 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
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
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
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
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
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
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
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
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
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
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h2 h8 h10 h16 h22 h24 h36 h38 h44 h68 h72 h74 h80 h85 h88 h102 h103 h108 h120
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s38707 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3390,(R (R Z7052 u10 10) u74 74),(R u1 Z8 1)⟩,⟨Z1138,Z4470,Z7763,Z1138⟩,⟨(R (R Z2036 u8 8) u36 36),(R (R Z5433 u22 22) u36 36),(R (R Z2036 u8 8) u36 36),(R (R Z2036 u8 8) u36 36)⟩,⟨(R u37 Z2708 37),Z6509,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R Z323 u8 8),Z3666,(R (R Z7182 u10 10) u74 74),(R Z323 u8 8)⟩,⟨(R u91 Z1380 91),(R Z4659 u120 120),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u37 Z2291 37),(R Z5747 u120 120),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z2915 57),(R Z6725 u68 68),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u16 Z673 16),Z3868,(R (R Z7285 u10 10) u74 74),(R u16 Z673 16)⟩,⟨(R Z1526 u22 22),(R Z4981 u36 36),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R Z2432 u103 103),(R Z6021 u68 68),(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨(R u57 Z3124 57),(R Z6842 u68 68),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨(R u65 Z866 65),Z4184,Z7543,(R u65 Z866 65)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5125,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2580,(R (R Z6170 u10 10) u74 74),Z2580,Z2580⟩,⟨Z3263,Z6953,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3491,Z7094,(R u65 Z27 65)⟩,⟨(R u88 Z1181 88),Z4526,Z7787,(R u88 Z1181 88)⟩,⟨(R u44 Z2119 44),(R (R Z5472 u22 22) u36 36),(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6562,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z450 65),Z3745,(R (R Z7214 u10 10) u74 74),(R u65 Z450 65)⟩,⟨(R u27 Z1397 27),Z4690,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2341,(R (R Z5775 u36 36) u120 120),Z2341,Z2341⟩,⟨(R u121 Z2943 121),(R Z6745 u68 68),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z720 u74 74) u80 80),Z4054,(R Z7330 u85 85),(R (R Z720 u74 74) u80 80)⟩,⟨Z1544,(R (R Z5017 u36 36) u120 120),Z1544,Z1544⟩,⟨Z2449,Z6062,Z2449,Z2449⟩,⟨Z3174,(R Z6870 u68 68),Z3174,Z3174⟩⟩,⟨⟨Z927,Z4272,(R Z7594 u85 85),Z927⟩,⟨(R Z1787 u36 36),(R Z5156 u36 36),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2606,(R (R Z6212 u10 10) u74 74),Z2606,Z2606⟩,⟨Z3279,Z6986,Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3563,Z7131,(R u1 Z92 1)⟩,⟨(R u88 (R u72 Z1244 72) 88),(R Z4566 u36 36),Z7811,(R u88 (R u72 Z1244 72) 88)⟩,⟨(R u44 Z2177 44),(R Z5549 u36 36),(R u44 Z2177 44),(R u44 Z2177 44)⟩,⟨Z2815,Z6621,Z2815,Z2815⟩⟩,⟨⟨Z560,Z3787,(R (R Z7244 u10 10) u74 74),Z560⟩,⟨(R u91 Z1430 91),(R Z4906 u22 22),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2371,(R Z5847 u120 120),Z2371,Z2371⟩,⟨(R u121 Z2976 121),(R (R Z6766 u68 68) u85 85),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z750,Z4100,Z7372,Z750⟩,⟨(R u27 Z1570 27),(R Z5047 u120 120),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R (R Z2487 u80 80) u108 108),Z6090,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3197,Z6893,Z3197,Z3197⟩⟩,⟨⟨(R u91 Z980 91),(R Z4328 u22 22),(R Z7625 u85 85),(R u91 Z980 91)⟩,⟨(R (R Z1866 u68 68) u108 108),Z5228,(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨Z2647,Z6269,Z2647,Z2647⟩,⟨Z3306,Z7010,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3619,Z7158,(R u37 (R u1 Z201 1) 37)⟩,⟨Z1344,Z4604,Z7849,Z1344⟩,⟨(R u44 Z2233 44),Z5637,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨Z2860,Z6680,Z2860,Z2860⟩⟩,⟨⟨Z622,Z3830,(R (R Z7262 u10 10) u74 74),Z622⟩,⟨(R Z1499 u85 85),Z4946,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2401,Z5922,Z2401,Z2401⟩,⟨(R u44 Z3069 44),(R Z6803 u68 68),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R u16 Z784 16),(R Z4150 u36 36),(R Z7499 u85 85),(R u16 Z784 16)⟩,⟨(R u16 Z1625 16),Z5083,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨Z2559,Z6134,Z2559,Z2559⟩,⟨Z3220,(R (R Z6914 u10 10) u74 74),Z3220,Z3220⟩⟩,⟨⟨(R u88 Z1028 88),Z4400,Z7739,(R u88 Z1028 88)⟩,⟨(R (R (R u101 Z1904 101) u102 102) u103 103),Z5382,(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R (R u101 Z1904 101) u102 102) u103 103)⟩,⟨Z2677,Z6385,Z2677,Z2677⟩,⟨Z3351,Z7033,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3441,Z7059,(R u1 Z15 1)⟩,⟨(R Z1146 u85 85),Z4480,Z7768,(R Z1146 u85 85)⟩,⟨(R u57 Z2067 57),(R (R Z5444 u22 22) u36 36),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u101 Z2729 101),Z6533,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u72 Z334 72),Z3690,(R (R Z7186 u10 10) u74 74),(R u72 Z334 72)⟩,⟨(R u91 Z1384 91),Z4666,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2307 101),Z5751,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z2929 57),(R Z6729 u68 68),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z680,Z3876,(R (R Z7290 u10 10) u74 74),Z680⟩,⟨Z1530,Z4993,Z1530,Z1530⟩,⟨Z2437,(R Z6026 u68 68),Z2437,Z2437⟩,⟨(R u121 Z3138 121),(R Z6846 u68 68),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z898,Z4210,Z7557,Z898⟩,⟨(R (R (R Z1735 u2 2) u36 36) u38 38),(R Z5134 u120 120),(R (R (R Z1735 u2 2) u36 36) u38 38),(R (R (R Z1735 u2 2) u36 36) u38 38)⟩,⟨Z2584,(R (R (R Z6182 u10 10) u74 74) u85 85),Z2584,Z2584⟩,⟨Z3267,Z6957,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3509,(R Z7101 u85 85),(R u65 Z31 65)⟩,⟨Z1193,Z4532,Z7792,Z1193⟩,⟨(R u44 Z2131 44),(R (R Z5490 u22 22) u120 120),(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨Z2788,Z6570,Z2788,Z2788⟩⟩,⟨⟨(R u27 Z524 27),Z3750,(R (R (R Z7219 u10 10) u74 74) u85 85),(R u27 Z524 27)⟩,⟨(R u27 Z1401 27),Z4704,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2350 u38 38),(R Z5780 u36 36),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u57 Z2947 57),(R (R (R Z6750 u10 10) u68 68) u74 74),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z724,Z4078,Z7354,Z724⟩,⟨Z1548,Z5021,Z1548,Z1548⟩,⟨(R u44 (R u16 Z2453 16) 44),Z6067,(R u44 (R u16 Z2453 16) 44),(R u44 (R u16 Z2453 16) 44)⟩,⟨Z3180,(R Z6874 u68 68),Z3180,Z3180⟩⟩,⟨⟨Z932,Z4288,(R Z7600 u85 85),Z932⟩,⟨Z1800,(R Z5174 u120 120),Z1800,Z1800⟩,⟨Z2623,(R (R Z6222 u10 10) u74 74),Z2623,Z2623⟩,⟨Z3283,Z6996,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3572,Z7135,(R u65 Z126 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z4574 u36 36) u120 120),Z7815,(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2211,Z5571,Z2211,Z2211⟩,⟨Z2829,Z6653,Z2829,Z2829⟩⟩,⟨⟨(R u44 Z574 44),Z3811,(R (R Z7248 u10 10) u74 74),(R u44 Z574 44)⟩,⟨Z1455,Z4914,Z1455,Z1455⟩,⟨(R Z2379 u102 102),Z5851,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨(R u121 Z2980 121),(R Z6771 u68 68),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z768,Z4112,Z7383,Z768⟩,⟨(R u91 Z1585 91),Z5054,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u121 Z2525 121),Z6098,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3201,Z6898,Z3201,Z3201⟩⟩,⟨⟨Z999,(R Z4346 u22 22),Z7688,Z999⟩,⟨(R (R Z1870 u68 68) u108 108),(R Z5276 u36 36),(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨Z2652,Z6282,Z2652,Z2652⟩,⟨Z3313,Z7014,Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3635,Z7162,(R u101 (R u65 Z227 65) 101)⟩,⟨Z1355,Z4620,Z1355,Z1355⟩,⟨(R u44 Z2242 44),(R Z5671 u36 36),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨Z2865,Z6693,Z2865,Z2865⟩⟩,⟨⟨Z642,Z3837,(R (R Z7267 u10 10) u74 74),Z642⟩,⟨Z1504,(R Z4954 u22 22),Z1504,Z1504⟩,⟨Z2407,(R Z5954 u68 68),Z2407,Z2407⟩,⟨Z3093,(R (R Z6810 u68 68) u85 85),Z3093,Z3093⟩⟩,⟨⟨(R u16 Z796 16),Z4158,Z7525,(R u16 Z796 16)⟩,⟨(R u88 Z1643 88),(R Z5090 u22 22),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2563,Z6139,Z2563,Z2563⟩,⟨Z3239,(R Z6919 u85 85),Z3239,Z3239⟩⟩,⟨⟨Z1053,Z4420,Z7744,Z1053⟩,⟨(R u37 Z1962 37),Z5394,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2687,(R Z6405 u85 85),Z2687,Z2687⟩,⟨Z3357,(R (R Z7037 u10 10) u74 74),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3460,(R Z7082 u85 85),(R u65 Z19 65)⟩,⟨Z1162,Z4492,Z7773,Z1162⟩,⟨(R u121 Z2096 121),(R Z5457 u22 22),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u101 Z2740 101),Z6538,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),Z3696,(R (R Z7205 u10 10) u74 74),(R u88 (R u72 Z389 72) 88)⟩,⟨(R u91 Z1389 91),Z4672,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2316 101),(R Z5761 u36 36),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2933 121),(R (R Z6735 u68 68) u85 85),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u16 Z687 16),Z3883,Z7312,(R u16 Z687 16)⟩,⟨Z1535,Z5000,Z1535,Z1535⟩,⟨(R u44 Z2441 44),(R (R Z6034 u10 10) u74 74),(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨(R u121 Z3149 121),(R Z6852 u68 68),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R (R Z908 u2 2) u22 22),Z4228,(R Z7578 u85 85),(R (R Z908 u2 2) u22 22)⟩,⟨Z1758,Z5141,Z1758,Z1758⟩,⟨Z2588,(R (R Z6196 u10 10) u74 74),Z2588,Z2588⟩,⟨Z3271,(R Z6963 u85 85),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3517,(R Z7106 u85 85),(R u65 Z67 65)⟩,⟨(R u88 Z1229 88),Z4542,Z7803,(R u88 Z1229 88)⟩,⟨(R (R Z2165 u74 74) u108 108),(R (R Z5503 u22 22) u120 120),(R (R Z2165 u74 74) u108 108),(R (R Z2165 u74 74) u108 108)⟩,⟨(R (R Z2803 u102 102) u120 120),Z6593,(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩⟩,⟨⟨(R u91 Z541 91),Z3756,(R (R (R Z7224 u10 10) u74 74) u85 85),(R u91 Z541 91)⟩,⟨(R u91 Z1421 91),(R Z4714 u120 120),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2355 u38 38),(R Z5788 u36 36),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u57 Z2951 57),(R (R (R Z6755 u10 10) u68 68) u74 74),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u16 Z728 16),(R Z4084 u36 36),Z7359,(R u16 Z728 16)⟩,⟨Z1552,Z5029,Z1552,Z1552⟩,⟨Z2464,Z6078,Z2464,Z2464⟩,⟨Z3186,(R Z6878 u68 68),Z3186,Z3186⟩⟩,⟨⟨Z936,(R Z4300 u120 120),(R Z7607 u85 85),Z936⟩,⟨(R Z1813 u103 103),(R Z5183 u120 120),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2632,(R (R Z6227 u10 10) u74 74),Z2632,Z2632⟩,⟨Z3291,Z7000,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3589,Z7141,(R Z139 u68 68)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4580 u36 36),Z7834,(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2220 u108 108),(R Z5594 u120 120),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z2845,Z6662,Z2845,Z2845⟩⟩,⟨⟨(R u44 Z585 44),Z3817,(R (R Z7253 u10 10) u74 74),(R u44 Z585 44)⟩,⟨Z1469,(R Z4922 u22 22),Z1469,Z1469⟩,⟨Z2388,(R Z5857 u120 120),Z2388,Z2388⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z6776 u68 68),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z773 u80 80),(R Z4130 u22 22),Z7389,(R Z773 u80 80)⟩,⟨(R u91 Z1592 91),Z5064,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2541,(R (R Z6103 u10 10) u74 74),Z2541,Z2541⟩,⟨Z3205,(R (R (R Z6904 u10 10) u74 74) u85 85),Z3205,Z3205⟩⟩,⟨⟨(R Z1010 u24 24),(R (R Z4356 u22 22) u120 120),Z7696,(R Z1010 u24 24)⟩,⟨(R u37 Z1883 37),Z5340,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2660,(R Z6349 u85 85),Z2660,Z2660⟩,⟨Z3317,Z7024,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u8 8) u38 38),Z3642,Z7168,(R (R (R Z269 u2 2) u8 8) u38 38)⟩,⟨(R u27 Z1362 27),(R Z4636 u120 120),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u44 (R Z2249 u36 36) 44),(R Z5716 u36 36),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨Z2873,(R (R (R Z6714 u10 10) u68 68) u74 74),Z2873,Z2873⟩⟩,⟨⟨Z647,Z3854,(R (R Z7271 u10 10) u74 74),Z647⟩,⟨Z1512,(R Z4959 u22 22),Z1512,Z1512⟩,⟨Z2415,(R (R (R Z5964 u10 10) u68 68) u74 74),Z2415,Z2415⟩,⟨(R Z3101 u108 108),(R (R Z6815 u68 68) u85 85),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u16 (R Z802 u8 8) 16),Z4164,Z7531,(R u16 (R Z802 u8 8) 16)⟩,⟨Z1659,(R (R Z5098 u22 22) u120 120),Z1659,Z1659⟩,⟨Z2568,Z6153,Z2568,Z2568⟩,⟨Z3247,Z6926,Z3247,Z3247⟩⟩,⟨⟨(R Z1067 u22 22),Z4440,Z7754,(R Z1067 u22 22)⟩,⟨(R u37 Z1972 37),Z5403,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R Z2694 u120 120),(R Z6425 u85 85),(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3375,(R (R Z7043 u10 10) u74 74),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3472,Z7087,(R u65 Z23 65)⟩,⟨(R Z1170 u24 24),Z4512,Z7783,(R Z1170 u24 24)⟩,⟨(R u121 Z2109 121),(R (R Z5464 u22 22) u36 36),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2764,Z6554,Z2764,Z2764⟩⟩,⟨⟨(R u1 Z417 1),Z3729,(R (R Z7210 u10 10) u74 74),(R u1 Z417 1)⟩,⟨(R u91 Z1393 91),Z4682,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2325,(R Z5769 u36 36),Z2325,Z2325⟩,⟨(R u121 Z2939 121),(R Z6740 u68 68),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z707,(R Z3914 u22 22),(R Z7322 u85 85),Z707⟩,⟨Z1540,(R Z5013 u36 36),Z1540,Z1540⟩,⟨(R u16 Z2445 16),Z6039,(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3160,(R Z6858 u68 68),Z3160,Z3160⟩⟩,⟨⟨Z920,(R Z4256 u22 22),(R Z7588 u85 85),Z920⟩,⟨Z1762,(R Z5150 u36 36),Z1762,Z1762⟩,⟨Z2592,(R (R Z6203 u10 10) u74 74),Z2592,Z2592⟩,⟨Z3275,(R Z6969 u85 85),Z3275,Z3275⟩⟩⟩,⟨⟨⟨Z88,Z3536,Z7124,Z88⟩,⟨(R u88 (R u72 Z1235 72) 88),Z4552,Z7807,(R u88 (R u72 Z1235 72) 88)⟩,⟨(R (R Z2169 u74 74) u108 108),Z5535,(R (R Z2169 u74 74) u108 108),(R (R Z2169 u74 74) u108 108)⟩,⟨Z2808,Z6611,Z2808,Z2808⟩⟩,⟨⟨(R u91 Z550 91),Z3778,(R (R Z7239 u10 10) u74 74),(R u91 Z550 91)⟩,⟨(R u91 Z1426 91),Z4724,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2362,Z5799,Z2362,Z2362⟩,⟨(R u57 Z2956 57),(R (R (R Z6760 u10 10) u68 68) u74 74),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u16 Z734 16),Z4094,Z7364,(R u16 Z734 16)⟩,⟨(R u27 Z1559 27),Z5039,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6085,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3193,(R (R Z6884 u10 10) u74 74),Z3193,Z3193⟩⟩,⟨⟨(R u91 Z967 91),(R Z4316 u22 22),(R Z7618 u85 85),(R u91 Z967 91)⟩,⟨Z1847,Z5190,Z1847,Z1847⟩,⟨Z2642,Z6249,Z2642,Z2642⟩,⟨Z3297,Z7005,Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u8 8) u36 36),Z3614,Z7146,(R (R (R Z164 u2 2) u8 8) u36 36)⟩,⟨Z1325,Z4592,Z7838,Z1325⟩,⟨(R u44 Z2226 44),(R Z5610 u36 36),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R (R Z2855 u103 103) u120 120),Z6669,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨(R (R (R Z615 u68 68) u74 74) u108 108),Z3826,(R (R Z7257 u10 10) u74 74),(R (R (R Z615 u68 68) u74 74) u108 108)⟩,⟨(R Z1494 u85 85),(R Z4933 u120 120),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2395,(R Z5871 u120 120),Z2395,Z2395⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z6796 u68 68),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u16 Z778 16),Z4142,Z7395,(R u16 Z778 16)⟩,⟨Z1603,Z5072,Z1603,Z1603⟩,⟨Z2553,Z6130,Z2553,Z2553⟩,⟨Z3209,(R (R Z6909 u10 10) u74 74),Z3209,Z3209⟩⟩,⟨⟨(R u88 Z1016 88),Z4372,Z7735,(R u88 Z1016 88)⟩,⟨(R u101 Z1899 101),(R Z5377 u36 36),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z2670 u36 36),Z6368,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3326,Z7028,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R Z298 u102 102),Z3651,(R (R Z7177 u10 10) u74 74),(R Z298 u102 102)⟩,⟨(R u27 Z1371 27),Z4650,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u37 Z2284 37),(R Z5734 u120 120),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R Z2883 u24 24),(R Z6720 u68 68),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨Z668,Z3861,(R (R Z7281 u10 10) u74 74),Z668⟩,⟨(R Z1521 u22 22),(R Z4969 u36 36),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨Z2424,(R Z5998 u68 68),Z2424,Z2424⟩,⟨(R u57 Z3106 57),(R Z6833 u68 68),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u1 Z840 1),(R Z4176 u120 120),Z7537,(R u1 Z840 1)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5115,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2574,Z6165,Z2574,Z2574⟩,⟨Z3258,Z6931,Z3258,Z3258⟩⟩,⟨⟨(R u88 Z1134 88),(R Z4456 u120 120),Z7758,(R u88 Z1134 88)⟩,⟨(R (R Z2032 u36 36) u38 38),Z5409,(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,⟨(R Z2699 u120 120),(R Z6445 u85 85),(R Z2699 u120 120),(R Z2699 u120 120)⟩,⟨Z3382,(R (R Z7048 u10 10) u74 74),Z3382,Z3382⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3403,Z7054,(R u1 Z9 1)⟩,⟨Z1139,Z4472,Z7764,Z1139⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),(R Z5436 u22 22),(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,⟨(R u37 Z2710 37),Z6510,(R u37 Z2710 37),(R u37 Z2710 37)⟩⟩,⟨⟨(R Z324 u8 8),Z3668,(R (R Z7183 u10 10) u74 74),(R Z324 u8 8)⟩,⟨(R u91 Z1381 91),(R Z4660 u120 120),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u37 Z2296 37),(R Z5748 u120 120),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u57 Z2916 57),(R Z6726 u68 68),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u16 Z674 16),Z3873,(R (R Z7286 u10 10) u74 74),(R u16 Z674 16)⟩,⟨Z1527,Z4984,Z1527,Z1527⟩,⟨(R Z2434 u103 103),(R Z6022 u68 68),(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨(R u121 Z3132 121),(R Z6843 u68 68),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z878 u85 85),Z4188,Z7544,(R Z878 u85 85)⟩,⟨Z1712,Z5127,Z1712,Z1712⟩,⟨Z2581,(R (R Z6172 u10 10) u74 74),Z2581,Z2581⟩,⟨Z3264,Z6954,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3495,(R Z7096 u85 85),(R u65 Z28 65)⟩,⟨(R u88 Z1182 88),Z4527,Z7788,(R u88 Z1182 88)⟩,⟨Z2122,(R Z5474 u22 22),Z2122,Z2122⟩,⟨(R (R Z2779 u22 22) u38 38),Z6563,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R Z455 u74 74),Z3746,(R (R (R Z7216 u10 10) u74 74) u85 85),(R Z455 u74 74)⟩,⟨(R u27 Z1398 27),Z4692,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2342,(R Z5776 u36 36),Z2342,Z2342⟩,⟨(R u121 Z2944 121),(R Z6746 u68 68),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z721 u80 80),(R Z4064 u22 22),(R Z7331 u85 85),(R Z721 u80 80)⟩,⟨Z1545,(R Z5018 u36 36),Z1545,Z1545⟩,⟨(R u16 Z2450 16),Z6064,(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨Z3175,(R Z6871 u68 68),Z3175,Z3175⟩⟩,⟨⟨Z929,(R Z4276 u36 36),(R Z7595 u85 85),Z929⟩,⟨(R Z1788 u36 36),Z5165,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2616,(R (R Z6214 u10 10) u74 74),Z2616,Z2616⟩,⟨Z3280,Z6992,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3564,Z7132,(R u1 Z99 1)⟩,⟨(R (R u88 Z1249 88) u120 120),(R Z4568 u36 36),Z7812,(R (R u88 Z1249 88) u120 120)⟩,⟨Z2196,(R Z5550 u36 36),Z2196,Z2196⟩,⟨Z2821,Z6623,Z2821,Z2821⟩⟩,⟨⟨Z565,Z3789,(R (R Z7245 u10 10) u74 74),Z565⟩,⟨Z1446,Z4909,Z1446,Z1446⟩,⟨Z2374,(R Z5848 u120 120),Z2374,Z2374⟩,⟨(R u121 Z2977 121),(R Z6768 u68 68),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z761,(R Z4106 u120 120),Z7373,Z761⟩,⟨(R u27 Z1571 27),(R Z5051 u120 120),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u57 Z2490 57),Z6093,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3198,Z6895,Z3198,Z3198⟩⟩,⟨⟨Z985,(R (R Z4332 u22 22) u36 36),(R Z7628 u85 85),Z985⟩,⟨(R Z1867 u68 68),(R Z5248 u36 36),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2648,Z6270,Z2648,Z2648⟩,⟨Z3309,Z7011,Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3620,Z7159,(R u37 (R u1 Z207 1) 37)⟩,⟨Z1348,(R Z4608 u120 120),Z7852,Z1348⟩,⟨(R u44 Z2235 44),Z5656,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨Z2861,Z6681,Z2861,Z2861⟩⟩,⟨⟨Z634,Z3832,(R (R Z7263 u10 10) u74 74),Z634⟩,⟨Z1500,(R Z4948 u120 120),Z1500,Z1500⟩,⟨Z2403,Z5938,Z2403,Z2403⟩,⟨Z3074,(R (R Z6807 u68 68) u85 85),Z3074,Z3074⟩⟩,⟨⟨(R u16 Z787 16),(R Z4152 u36 36),Z7512,(R u16 Z787 16)⟩,⟨(R Z1628 u24 24),(R Z5084 u120 120),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2560,Z6135,Z2560,Z2560⟩,⟨Z3233,(R (R Z6915 u10 10) u74 74),Z3233,Z3233⟩⟩,⟨⟨Z1030,Z4404,Z7740,Z1030⟩,⟨(R u37 Z1959 37),Z5383,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2681,Z6387,Z2681,Z2681⟩,⟨Z3352,Z7034,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3443,Z7060,(R u1 Z16 1)⟩,⟨Z1148,Z4484,Z7770,Z1148⟩,⟨(R u57 Z2074 57),(R Z5447 u22 22),(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u101 Z2732 101),Z6534,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R Z352 u103 103),Z3691,(R (R Z7187 u10 10) u74 74),(R Z352 u103 103)⟩,⟨(R u91 Z1385 91),Z4668,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2310 101),Z5752,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2930 121),(R Z6730 u68 68),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z681,Z3879,(R (R Z7291 u10 10) u74 74),Z681⟩,⟨Z1531,Z4994,Z1531,Z1531⟩,⟨Z2438,(R Z6027 u68 68),Z2438,Z2438⟩,⟨(R u121 Z3142 121),(R Z6847 u68 68),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R (R Z904 u2 2) u22 22),(R Z4214 u36 36),Z7559,(R (R Z904 u2 2) u22 22)⟩,⟨Z1752,Z5135,Z1752,Z1752⟩,⟨Z2585,(R (R Z6190 u10 10) u74 74),Z2585,Z2585⟩,⟨Z3268,Z6958,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3510,(R Z7102 u85 85),(R u65 Z32 65)⟩,⟨Z1194,Z4536,Z7793,Z1194⟩,⟨Z2148,(R Z5491 u22 22),Z2148,Z2148⟩,⟨Z2797,Z6571,Z2797,Z2797⟩⟩,⟨⟨(R u27 Z528 27),Z3752,(R (R (R Z7221 u10 10) u74 74) u85 85),(R u27 Z528 27)⟩,⟨(R u27 Z1402 27),Z4708,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2351 u38 38),(R (R Z5783 u36 36) u120 120),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u57 Z2948 57),(R (R (R (R Z6751 u10 10) u68 68) u74 74) u85 85),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u16 Z725 16),Z4080,Z7356,(R u16 Z725 16)⟩,⟨Z1549,Z5022,Z1549,Z1549⟩,⟨(R u44 (R u16 Z2454 16) 44),Z6068,(R u44 (R u16 Z2454 16) 44),(R u44 (R u16 Z2454 16) 44)⟩,⟨Z3181,(R Z6875 u68 68),Z3181,Z3181⟩⟩,⟨⟨Z933,Z4290,(R Z7603 u85 85),Z933⟩,⟨Z1801,Z5175,Z1801,Z1801⟩,⟨Z2626,(R (R Z6224 u10 10) u74 74),Z2626,Z2626⟩,⟨Z3284,Z6997,Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3574,Z7136,(R u65 Z127 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z4575 u36 36) u120 120),Z7816,(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2214,Z5587,Z2214,Z2214⟩,⟨Z2830,Z6654,Z2830,Z2830⟩⟩,⟨⟨(R u16 Z582 16),Z3813,(R (R Z7249 u10 10) u74 74),(R u16 Z582 16)⟩,⟨Z1456,(R Z4917 u120 120),Z1456,Z1456⟩,⟨(R Z2380 u102 102),Z5852,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨(R u121 Z2981 121),(R Z6773 u68 68),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z770,Z4116,Z7384,Z770⟩,⟨(R u91 Z1586 91),Z5055,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u121 Z2529 121),Z6100,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3202,Z6900,Z3202,Z3202⟩⟩,⟨⟨Z1003,(R Z4348 u22 22),Z7691,Z1003⟩,⟨(R u37 Z1879 37),(R Z5294 u120 120),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2654,Z6285,Z2654,Z2654⟩,⟨(R Z3314 u120 120),Z7015,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3637,Z7163,(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1356 u74 74),Z4624,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u44 (R Z2245 u36 36) 44),Z5691,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨Z2867,Z6696,Z2867,Z2867⟩⟩,⟨⟨Z643,Z3839,(R (R Z7268 u10 10) u74 74),Z643⟩,⟨Z1506,(R Z4955 u22 22),Z1506,Z1506⟩,⟨Z2409,(R (R (R Z5961 u10 10) u68 68) u74 74),Z2409,Z2409⟩,⟨Z3096,(R (R Z6812 u68 68) u85 85),Z3096,Z3096⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z4160,Z7526,(R u16 (R Z798 u8 8) 16)⟩,⟨(R u88 Z1647 88),(R Z5091 u22 22),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2564,Z6146,Z2564,Z2564⟩,⟨Z3240,Z6921,Z3240,Z3240⟩⟩,⟨⟨(R Z1063 u22 22),Z4424,Z7745,(R Z1063 u22 22)⟩,⟨(R u37 Z1969 37),(R Z5399 u120 120),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2688,(R Z6412 u85 85),Z2688,Z2688⟩,⟨Z3359,(R (R Z7039 u10 10) u74 74),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3469,Z7084,(R u65 Z20 65)⟩,⟨Z1163,Z4496,Z7774,Z1163⟩,⟨(R u121 Z2100 121),(R (R Z5460 u22 22) u120 120),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R Z2748 u85 85),Z6540,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),Z3719,(R (R Z7206 u10 10) u74 74),(R u88 (R u72 Z395 72) 88)⟩,⟨(R u91 Z1390 91),Z4676,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2317 101),(R (R Z5764 u36 36) u120 120),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2934 121),(R Z6737 u68 68),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z691,Z3884,Z7315,Z691⟩,⟨Z1536,Z5005,Z1536,Z1536⟩,⟨(R u44 (R u16 Z2442 16) 44),(R (R Z6035 u10 10) u74 74),(R u44 (R u16 Z2442 16) 44),(R u44 (R u16 Z2442 16) 44)⟩,⟨(R u121 Z3150 121),(R Z6853 u68 68),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z913,(R Z4240 u120 120),(R Z7579 u85 85),Z913⟩,⟨(R Z1759 u102 102),(R Z5144 u120 120),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2589,(R (R Z6198 u10 10) u74 74),Z2589,Z2589⟩,⟨Z3272,(R Z6965 u85 85),Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3519,Z7118,(R u65 Z68 65)⟩,⟨(R u88 (R u72 Z1230 72) 88),Z4544,Z7804,(R u88 (R u72 Z1230 72) 88)⟩,⟨(R (R Z2166 u74 74) u108 108),(R (R Z5505 u22 22) u120 120),(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨(R Z2804 u102 102),Z6595,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u91 Z544 91),Z3763,(R (R (R Z7225 u10 10) u74 74) u85 85),(R u91 Z544 91)⟩,⟨(R u91 Z1422 91),(R Z4716 u120 120),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2356,Z5789,Z2356,Z2356⟩,⟨(R u57 Z2952 57),(R (R (R Z6756 u10 10) u68 68) u74 74),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u16 Z729 16),Z4088,Z7360,(R u16 Z729 16)⟩,⟨Z1553,Z5033,Z1553,Z1553⟩,⟨Z2469,Z6079,Z2469,Z2469⟩,⟨Z3187,(R Z6881 u68 68),Z3187,Z3187⟩⟩,⟨⟨(R u27 Z941 27),Z4304,(R Z7608 u85 85),(R u27 Z941 27)⟩,⟨(R Z1814 u103 103),Z5184,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2633,(R (R Z6228 u10 10) u74 74),Z2633,Z2633⟩,⟨Z3293,Z7001,Z3293,Z3293⟩⟩⟩,⟨⟨⟨Z149,Z3599,Z7142,Z149⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z4584 u36 36),Z7835,(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2221 u108 108),Z5595,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z2847,Z6665,Z2847,Z2847⟩⟩,⟨⟨(R (R (R Z612 u68 68) u74 74) u80 80),Z3818,(R (R Z7254 u10 10) u74 74),(R (R (R Z612 u68 68) u74 74) u80 80)⟩,⟨Z1470,Z4925,Z1470,Z1470⟩,⟨Z2389,(R Z5863 u120 120),Z2389,Z2389⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z6777 u68 68),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R Z774 u80 80),(R Z4132 u22 22),Z7390,(R Z774 u80 80)⟩,⟨(R u91 Z1596 91),Z5065,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2547,Z6106,Z2547,Z2547⟩,⟨Z3206,(R (R Z6906 u10 10) u74 74),Z3206,Z3206⟩⟩,⟨⟨(R Z1011 u24 24),(R Z4360 u22 22),Z7699,(R Z1011 u24 24)⟩,⟨(R u37 Z1885 37),Z5366,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2662,Z6362,Z2662,Z2662⟩,⟨Z3319,Z7025,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R (R (R (R Z270 u2 2) u8 8) u22 22) u38 38),Z3644,Z7169,(R (R (R (R Z270 u2 2) u8 8) u22 22) u38 38)⟩,⟨(R u27 Z1364 27),Z4640,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2276,Z5718,Z2276,Z2276⟩,⟨Z2876,(R Z6715 u68 68),Z2876,Z2876⟩⟩,⟨⟨Z650,Z3858,(R (R Z7278 u10 10) u74 74),Z650⟩,⟨Z1513,(R (R Z4962 u22 22) u120 120),Z1513,Z1513⟩,⟨Z2418,(R Z5992 u68 68),Z2418,Z2418⟩,⟨(R Z3102 u108 108),(R (R Z6816 u68 68) u85 85),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z4166,Z7533,(R u16 (R Z803 u8 8) 16)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5100 u22 22),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2570,Z6154,Z2570,Z2570⟩,⟨Z3251,Z6927,Z3251,Z3251⟩⟩,⟨⟨Z1068,Z4444,Z7755,Z1068⟩,⟨(R u37 Z1973 37),(R Z5404 u120 120),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R Z2695 u120 120),(R Z6433 u85 85),(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3376,(R (R Z7044 u10 10) u74 74),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3475,Z7090,(R u65 Z24 65)⟩,⟨(R Z1172 u24 24),(R Z4516 u36 36),Z7784,(R Z1172 u24 24)⟩,⟨Z2112,(R (R Z5466 u22 22) u36 36),Z2112,Z2112⟩,⟨(R Z2774 u38 38),Z6556,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R Z429 u10 10),Z3738,(R (R Z7211 u10 10) u74 74),(R Z429 u10 10)⟩,⟨Z1394,Z4684,Z1394,Z1394⟩,⟨Z2329,(R (R Z5770 u36 36) u120 120),Z2329,Z2329⟩,⟨(R u121 Z2940 121),(R Z6742 u68 68),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z717,Z3951,(R Z7323 u85 85),Z717⟩,⟨Z1541,(R Z5014 u36 36),Z1541,Z1541⟩,⟨(R u44 Z2446 44),Z6045,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3166,(R Z6859 u68 68),Z3166,Z3166⟩⟩,⟨⟨Z922,Z4260,(R Z7589 u85 85),Z922⟩,⟨(R Z1763 u102 102),(R (R Z5153 u36 36) u120 120),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2593,(R (R Z6204 u10 10) u74 74),Z2593,Z2593⟩,⟨Z3276,(R Z6970 u85 85),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3538,Z7127,(R u1 Z89 1)⟩,⟨(R u88 Z1238 88),(R Z4556 u36 36),Z7808,(R u88 Z1238 88)⟩,⟨Z2170,(R Z5544 u36 36),Z2170,Z2170⟩,⟨Z2810,Z6613,Z2810,Z2810⟩⟩,⟨⟨(R u91 Z554 91),Z3780,(R (R Z7240 u10 10) u74 74),(R u91 Z554 91)⟩,⟨(R u91 Z1427 91),Z4728,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2365,(R Z5819 u120 120),Z2365,Z2365⟩,⟨(R u121 Z2973 121),(R (R (R Z6761 u10 10) u68 68) u74 74),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z739,Z4095,Z7365,Z739⟩,⟨(R u27 Z1560 27),Z5040,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6086,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3194,(R Z6888 u85 85),Z3194,Z3194⟩⟩,⟨⟨(R u91 Z971 91),(R Z4320 u22 22),(R Z7619 u85 85),(R u91 Z971 91)⟩,⟨Z1850,(R Z5210 u22 22),Z1850,Z1850⟩,⟨Z2644,Z6257,Z2644,Z2644⟩,⟨Z3300,Z7006,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u36 36),Z3615,Z7147,(R (R Z165 u2 2) u36 36)⟩,⟨Z1329,Z4596,Z7840,Z1329⟩,⟨(R u44 Z2227 44),(R Z5615 u36 36),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R (R Z2856 u103 103) u120 120),Z6673,(R (R Z2856 u103 103) u120 120),(R (R Z2856 u103 103) u120 120)⟩⟩,⟨⟨(R (R (R Z616 u68 68) u80 80) u108 108),Z3827,(R (R Z7259 u10 10) u74 74),(R (R (R Z616 u68 68) u80 80) u108 108)⟩,⟨(R Z1495 u85 85),Z4940,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2398,Z5872,Z2398,Z2398⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z6797 u68 68),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u16 Z780 16),Z4144,(R Z7491 u85 85),(R u16 Z780 16)⟩,⟨Z1606,Z5076,Z1606,Z1606⟩,⟨Z2554,Z6131,Z2554,Z2554⟩,⟨Z3210,(R (R Z6911 u10 10) u74 74),Z3210,Z3210⟩⟩,⟨⟨Z1019,(R Z4384 u36 36),Z7736,Z1019⟩,⟨(R u101 Z1901 101),(R (R Z5378 u36 36) u120 120),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2672 u36 36),Z6369,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3327,Z7029,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z300,Z3661,(R (R Z7178 u10 10) u74 74),Z300⟩,⟨(R u27 Z1377 27),Z4652,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u37 Z2285 37),Z5735,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R Z2884 u24 24),(R Z6721 u68 68),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨Z669,Z3862,(R (R Z7282 u10 10) u74 74),Z669⟩,⟨Z1523,Z4972,Z1523,Z1523⟩,⟨Z2427,(R Z6010 u68 68),Z2427,Z2427⟩,⟨(R u57 Z3111 57),(R Z6837 u68 68),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u1 Z842 1),Z4178,Z7538,(R u1 Z842 1)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5116,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2577,Z6166,Z2577,Z2577⟩,⟨Z3259,(R Z6946 u85 85),Z3259,Z3259⟩⟩,⟨⟨(R u88 Z1135 88),Z4460,Z7759,(R u88 Z1135 88)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z5412 u120 120),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2700,Z6494,Z2700,Z2700⟩,⟨Z3384,(R (R Z7049 u10 10) u74 74),Z3384,Z3384⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3408,(R Z7055 u85 85),(R u1 Z10 1)⟩,⟨Z1140,(R Z4474 u36 36),Z7765,Z1140⟩,⟨(R u72 Z2055 72),(R Z5441 u22 22),(R u72 Z2055 72),(R u72 Z2055 72)⟩,⟨(R u37 Z2714 37),Z6517,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u72 Z331 72),Z3670,(R (R Z7184 u10 10) u74 74),(R u72 Z331 72)⟩,⟨(R u91 Z1382 91),Z4662,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2299,(R Z5749 u120 120),Z2299,Z2299⟩,⟨(R u57 Z2918 57),(R Z6727 u68 68),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u16 Z675 16),Z3874,(R (R Z7287 u10 10) u74 74),(R u16 Z675 16)⟩,⟨Z1528,(R Z4987 u120 120),Z1528,Z1528⟩,⟨Z2435,(R Z6024 u68 68),Z2435,Z2435⟩,⟨(R u121 Z3136 121),(R Z6844 u68 68),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z883,Z4192,Z7552,Z883⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5128 u36 36),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2582,(R (R Z6178 u10 10) u74 74),Z2582,Z2582⟩,⟨Z3265,Z6955,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3496,(R Z7097 u85 85),(R u65 Z29 65)⟩,⟨(R u88 Z1183 88),Z4528,Z7789,(R u88 Z1183 88)⟩,⟨(R u44 Z2128 44),(R Z5478 u22 22),(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨Z2784,Z6564,Z2784,Z2784⟩⟩,⟨⟨Z512,Z3747,(R (R (R Z7217 u10 10) u74 74) u85 85),Z512⟩,⟨(R u27 Z1399 27),(R Z4696 u120 120),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2345,(R Z5778 u36 36),Z2345,Z2345⟩,⟨(R u121 Z2945 121),(R Z6747 u68 68),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z722 u74 74),Z4067,Z7343,(R Z722 u74 74)⟩,⟨Z1546,(R Z5019 u36 36),Z1546,Z1546⟩,⟨(R u16 Z2451 16),Z6065,(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3178,(R Z6872 u68 68),Z3178,Z3178⟩⟩,⟨⟨Z930,Z4280,(R Z7597 u85 85),Z930⟩,⟨Z1791,Z5171,Z1791,Z1791⟩,⟨Z2618,(R (R Z6218 u10 10) u74 74),Z2618,Z2618⟩,⟨Z3281,Z6993,Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3566,Z7133,(R u1 Z101 1)⟩,⟨Z1254,(R Z4570 u36 36),Z7813,Z1254⟩,⟨Z2207,(R Z5568 u120 120),Z2207,Z2207⟩,⟨Z2824,Z6624,Z2824,Z2824⟩⟩,⟨⟨(R u16 Z570 16),Z3799,(R (R Z7246 u10 10) u74 74),(R u16 Z570 16)⟩,⟨Z1447,Z4910,Z1447,Z1447⟩,⟨(R Z2376 u102 102),(R Z5849 u120 120),(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R u121 Z2978 121),(R Z6769 u68 68),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z764,(R Z4108 u120 120),Z7375,Z764⟩,⟨(R u91 Z1580 91),(R Z5052 u120 120),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u121 Z2516 121),Z6094,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3199,Z6896,Z3199,Z3199⟩⟩,⟨⟨Z989,(R Z4336 u22 22),(R Z7629 u85 85),Z989⟩,⟨(R (R Z1868 u68 68) u108 108),Z5261,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨Z2649,Z6273,Z2649,Z2649⟩,⟨(R Z3311 u120 120),Z7012,(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3632,Z7160,(R u37 (R u1 Z212 1) 37)⟩,⟨Z1351,Z4612,Z1351,Z1351⟩,⟨(R u44 Z2236 44),(R Z5665 u36 36),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨Z2862,Z6684,Z2862,Z2862⟩⟩,⟨⟨Z639,Z3833,(R (R Z7264 u10 10) u74 74),Z639⟩,⟨Z1501,Z4949,Z1501,Z1501⟩,⟨Z2404,Z5946,Z2404,Z2404⟩,⟨Z3089,(R (R Z6808 u68 68) u85 85),Z3089,Z3089⟩⟩,⟨⟨(R u16 Z789 16),Z4154,Z7522,(R u16 Z789 16)⟩,⟨(R u88 Z1634 88),Z5085,(R u88 Z1634 88),(R u88 Z1634 88)⟩,⟨Z2561,Z6136,Z2561,Z2561⟩,⟨Z3234,(R (R Z6916 u10 10) u74 74),Z3234,Z3234⟩⟩,⟨⟨(R u88 Z1033 88),(R Z4408 u120 120),Z7742,(R u88 Z1033 88)⟩,⟨(R u37 Z1960 37),Z5387,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2682,Z6392,Z2682,Z2682⟩,⟨Z3353,Z7035,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3446,Z7062,(R u1 Z17 1)⟩,⟨Z1160,Z4488,Z7771,Z1160⟩,⟨(R u57 Z2083 57),(R Z5452 u22 22),(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨(R u101 Z2734 101),Z6535,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z3692,(R (R (R Z7202 u10 10) u74 74) u85 85),(R u88 (R u72 Z382 72) 88)⟩,⟨(R u91 Z1387 91),Z4669,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2311 101),(R Z5754 u36 36),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2931 121),(R (R (R Z6731 u10 10) u68 68) u74 74),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u16 Z685 16),Z3880,(R (R Z7292 u10 10) u74 74),(R u16 Z685 16)⟩,⟨Z1533,Z4997,Z1533,Z1533⟩,⟨(R u16 Z2439 16),(R Z6028 u68 68),(R u16 Z2439 16),(R u16 Z2439 16)⟩,⟨(R u121 Z3143 121),(R Z6850 u68 68),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R (R Z906 u2 2) u22 22),Z4224,Z7562,(R (R Z906 u2 2) u22 22)⟩,⟨Z1753,Z5136,Z1753,Z1753⟩,⟨Z2586,(R (R Z6192 u10 10) u74 74),Z2586,Z2586⟩,⟨Z3269,(R Z6960 u85 85),Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3512,(R Z7103 u85 85),(R u65 Z33 65)⟩,⟨(R Z1200 u85 85),(R Z4538 u120 120),Z7794,(R Z1200 u85 85)⟩,⟨Z2160,(R Z5492 u22 22),Z2160,Z2160⟩,⟨(R (R Z2800 u102 102) u120 120),Z6572,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨(R u27 Z531 27),Z3753,(R (R (R Z7222 u10 10) u74 74) u85 85),(R u27 Z531 27)⟩,⟨(R u27 Z1403 27),(R Z4710 u120 120),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2353 u38 38),(R (R Z5785 u36 36) u120 120),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u57 Z2949 57),(R (R (R Z6753 u10 10) u68 68) u74 74),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u16 Z726 16),(R Z4082 u36 36),Z7357,(R u16 Z726 16)⟩,⟨Z1550,Z5023,Z1550,Z1550⟩,⟨(R u16 Z2455 16),Z6070,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3182,(R Z6876 u68 68),Z3182,Z3182⟩⟩,⟨⟨Z934,Z4292,(R Z7604 u85 85),Z934⟩,⟨Z1811,Z5176,Z1811,Z1811⟩,⟨Z2627,(R (R Z6225 u10 10) u74 74),Z2627,Z2627⟩,⟨Z3285,Z6998,Z3285,Z3285⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3575,Z7139,(R u65 Z129 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z4576 u36 36) u120 120),Z7817,(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2217 u108 108),(R Z5588 u36 36),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z2831,Z6657,Z2831,Z2831⟩⟩,⟨⟨(R u44 (R u16 Z583 16) 44),Z3814,(R (R Z7251 u10 10) u74 74),(R u44 (R u16 Z583 16) 44)⟩,⟨Z1461,Z4918,Z1461,Z1461⟩,⟨(R Z2381 u102 102),(R Z5853 u120 120),(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨(R u121 Z2982 121),(R Z6774 u68 68),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z771 u80 80),Z4122,Z7385,(R Z771 u80 80)⟩,⟨(R u91 Z1590 91),Z5061,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u121 Z2532 121),(R (R Z6101 u10 10) u74 74),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3203,(R (R Z6901 u10 10) u74 74),Z3203,Z3203⟩⟩,⟨⟨Z1005,(R Z4352 u22 22),Z7693,Z1005⟩,⟨(R u37 Z1880 37),Z5297,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2656,Z6289,Z2656,Z2656⟩,⟨(R Z3315 u120 120),Z7022,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3639,Z7165,(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1357 u74 74),Z4628,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u44 Z2246 44),Z5692,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z2870,Z6697,Z2870,Z2870⟩⟩,⟨⟨Z644,Z3840,(R (R Z7269 u10 10) u74 74),Z644⟩,⟨Z1507,(R (R Z4956 u22 22) u36 36),Z1507,Z1507⟩,⟨Z2411,(R (R (R Z5962 u10 10) u68 68) u74 74),Z2411,Z2411⟩,⟨(R Z3099 u108 108),(R (R Z6813 u68 68) u85 85),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z4161,Z7528,(R u16 (R Z799 u8 8) 16)⟩,⟨(R u88 Z1650 88),(R (R Z5092 u22 22) u36 36),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2565,Z6149,Z2565,Z2565⟩,⟨Z3245,Z6923,Z3245,Z3245⟩⟩,⟨⟨(R Z1065 u22 22),Z4428,Z7746,(R Z1065 u22 22)⟩,⟨(R u37 Z1970 37),Z5400,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2689,(R Z6417 u85 85),Z2689,Z2689⟩,⟨Z3372,(R (R (R Z7040 u10 10) u74 74) u85 85),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3470,Z7085,(R u65 Z21 65)⟩,⟨Z1164,(R Z4500 u120 120),Z7775,Z1164⟩,⟨(R u121 Z2102 121),(R Z5462 u22 22),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2753,Z6550,Z2753,Z2753⟩⟩,⟨⟨(R (R u72 (R Z401 u68 68) 72) u80 80),Z3726,(R (R Z7207 u10 10) u74 74),(R (R u72 (R Z401 u68 68) 72) u80 80)⟩,⟨(R u91 Z1391 91),(R Z4678 u120 120),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2320 101),(R Z5765 u36 36),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2937 121),(R Z6738 u68 68),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z705,Z3886,Z7316,Z705⟩,⟨Z1538,(R Z5008 u120 120),Z1538,Z1538⟩,⟨Z2443,(R (R Z6036 u10 10) u74 74),Z2443,Z2443⟩,⟨Z3155,(R Z6855 u68 68),Z3155,Z3155⟩⟩,⟨⟨Z916,Z4248,(R Z7584 u85 85),Z916⟩,⟨(R Z1760 u102 102),Z5145,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2590,(R (R Z6201 u10 10) u74 74),Z2590,Z2590⟩,⟨Z3273,(R Z6967 u85 85),Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3521,Z7119,(R u65 Z71 65)⟩,⟨(R u88 Z1232 88),Z4546,Z7805,(R u88 Z1232 88)⟩,⟨(R (R Z2167 u74 74) u108 108),(R Z5507 u22 22),(R (R Z2167 u74 74) u108 108),(R (R Z2167 u74 74) u108 108)⟩,⟨(R (R Z2805 u102 102) u120 120),Z6600,(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩⟩,⟨⟨(R u91 Z546 91),Z3775,(R (R (R Z7226 u10 10) u74 74) u85 85),(R u91 Z546 91)⟩,⟨(R u91 Z1423 91),(R Z4720 u120 120),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2358,Z5793,Z2358,Z2358⟩,⟨(R u57 Z2953 57),(R (R (R Z6758 u10 10) u68 68) u74 74),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u16 Z732 16),Z4092,Z7361,(R u16 Z732 16)⟩,⟨(R u27 Z1554 27),Z5037,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2475,Z6080,Z2475,Z2475⟩,⟨Z3188,(R Z6882 u68 68),Z3188,Z3188⟩⟩,⟨⟨(R u27 Z945 27),Z4308,(R Z7610 u85 85),(R u27 Z945 27)⟩,⟨(R Z1817 u103 103),(R Z5187 u120 120),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2639,(R (R Z6230 u10 10) u74 74),Z2639,Z2639⟩,⟨Z3294,Z7003,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u8 8),Z3603,Z7143,(R (R Z162 u2 2) u8 8)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z4586 u36 36),Z7836,(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2222,Z5596,Z2222,Z2222⟩,⟨Z2850,Z6666,Z2850,Z2850⟩⟩,⟨⟨(R (R (R (R Z613 u68 68) u74 74) u80 80) u108 108),Z3823,(R (R Z7255 u10 10) u74 74),(R (R (R (R Z613 u68 68) u74 74) u80 80) u108 108)⟩,⟨Z1476,(R Z4927 u36 36),Z1476,Z1476⟩,⟨Z2392,(R Z5869 u120 120),Z2392,Z2392⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z6778 u68 68),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R Z775 u80 80),Z4138,Z7393,(R Z775 u80 80)⟩,⟨(R u91 Z1597 91),Z5066,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2548,Z6108,Z2548,Z2548⟩,⟨Z3207,(R (R Z6907 u10 10) u74 74),Z3207,Z3207⟩⟩,⟨⟨Z1013,(R Z4364 u22 22),Z7701,Z1013⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z5375 u36 36),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2665,Z6364,Z2665,Z2665⟩,⟨Z3322,Z7026,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u22 22) u38 38),Z3645,(R (R Z7174 u10 10) u74 74),(R (R (R Z272 u2 2) u22 22) u38 38)⟩,⟨(R u27 Z1367 27),Z4644,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u37 Z2278 37),Z5725,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R Z2881 u24 24),(R Z6717 u68 68),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z665,Z3859,(R (R Z7279 u10 10) u74 74),Z665⟩,⟨Z1516,(R Z4963 u22 22),Z1516,Z1516⟩,⟨Z2420,(R Z5994 u68 68),Z2420,Z2420⟩,⟨(R Z3103 u108 108),(R Z6829 u68 68),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u1 Z833 1),Z4168,Z7534,(R u1 Z833 1)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5105 u36 36),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2571,Z6155,Z2571,Z2571⟩,⟨Z3252,Z6928,Z3252,Z3252⟩⟩,⟨⟨(R u88 Z1132 88),Z4446,Z7756,(R u88 Z1132 88)⟩,⟨(R u37 Z1974 37),Z5405,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R Z2696 u120 120),(R Z6435 u85 85),(R Z2696 u120 120),(R Z2696 u120 120)⟩,⟨Z3378,(R (R Z7045 u10 10) u74 74),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3488,Z7091,(R u65 Z25 65)⟩,⟨(R Z1173 u24 24),Z4520,Z7785,(R Z1173 u24 24)⟩,⟨Z2117,(R (R (R Z5469 u22 22) u36 36) u120 120),Z2117,Z2117⟩,⟨(R (R Z2776 u22 22) u38 38),Z6558,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z443 65),Z3742,(R (R Z7212 u10 10) u74 74),(R u65 Z443 65)⟩,⟨(R u27 Z1395 27),Z4686,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2335,(R Z5771 u36 36),Z2335,Z2335⟩,⟨(R u121 Z2941 121),(R Z6743 u68 68),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R Z718 u74 74) u80 80),Z4050,(R Z7324 u85 85),(R (R Z718 u74 74) u80 80)⟩,⟨Z1542,(R Z5015 u36 36),Z1542,Z1542⟩,⟨(R u44 Z2447 44),Z6047,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3172,(R Z6861 u68 68),Z3172,Z3172⟩⟩,⟨⟨Z924,Z4264,(R Z7592 u85 85),Z924⟩,⟨Z1765,(R Z5154 u36 36),Z1765,Z1765⟩,⟨Z2594,(R (R Z6209 u10 10) u74 74),Z2594,Z2594⟩,⟨Z3277,Z6982,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3539,Z7128,(R u1 Z90 1)⟩,⟨(R u88 (R u72 Z1239 72) 88),(R Z4560 u36 36),Z7809,(R u88 (R u72 Z1239 72) 88)⟩,⟨(R u44 Z2172 44),(R Z5545 u36 36),(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨Z2811,Z6615,Z2811,Z2811⟩⟩,⟨⟨(R u91 Z557 91),Z3784,(R (R Z7242 u10 10) u74 74),(R u91 Z557 91)⟩,⟨(R u91 Z1428 91),Z4732,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2367,Z5820,Z2367,Z2367⟩,⟨(R u121 Z2974 121),(R (R (R Z6762 u10 10) u68 68) u74 74),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z742,Z4096,Z7367,Z742⟩,⟨(R u27 Z1564 27),Z5041,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2485 u80 80),Z6087,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3195,Z6891,Z3195,Z3195⟩⟩,⟨⟨(R u91 Z973 91),(R Z4322 u22 22),(R Z7620 u85 85),(R u91 Z973 91)⟩,⟨Z1856,(R Z5215 u22 22),Z1856,Z1856⟩,⟨Z2645,Z6261,Z2645,Z2645⟩,⟨Z3302,Z7007,Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R (R (R Z167 u2 2) u8 8) u36 36),Z3616,Z7148,(R (R (R Z167 u2 2) u8 8) u36 36)⟩,⟨(R Z1330 u10 10),Z4598,Z7846,(R Z1330 u10 10)⟩,⟨(R u44 Z2229 44),(R Z5616 u36 36),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R (R Z2857 u103 103) u120 120),Z6675,(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨(R (R (R (R Z617 u68 68) u74 74) u80 80) u108 108),Z3828,(R (R Z7260 u10 10) u74 74),(R (R (R (R Z617 u68 68) u74 74) u80 80) u108 108)⟩,⟨Z1496,(R Z4942 u36 36),Z1496,Z1496⟩,⟨Z2399,(R Z5874 u68 68),Z2399,Z2399⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z6800 u68 68),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u16 Z781 16),Z4146,(R Z7493 u85 85),(R u16 Z781 16)⟩,⟨(R u16 Z1609 16),(R Z5078 u36 36),(R u16 Z1609 16),(R u16 Z1609 16)⟩,⟨Z2557,Z6132,Z2557,Z2557⟩,⟨Z3211,(R (R Z6912 u10 10) u74 74),Z3211,Z3211⟩⟩,⟨⟨(R u88 Z1022 88),Z4395,Z7737,(R u88 Z1022 88)⟩,⟨(R u101 Z1902 101),(R Z5379 u36 36),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2675,Z6370,Z2675,Z2675⟩,⟨Z3339,Z7030,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R Z321 u8 8),Z3663,(R (R Z7179 u10 10) u74 74),(R Z321 u8 8)⟩,⟨(R u91 Z1378 91),Z4656,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u37 Z2287 37),Z5736,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R Z2885 u24 24),(R Z6722 u68 68),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨Z670,Z3864,(R (R Z7283 u10 10) u74 74),Z670⟩,⟨(R Z1524 u22 22),(R Z4975 u120 120),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R Z2429 u103 103),(R Z6018 u68 68),(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨(R u57 Z3112 57),(R Z6839 u68 68),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u1 Z849 1),Z4180,Z7540,(R u1 Z849 1)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5117 u36 36),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2578,Z6167,Z2578,Z2578⟩,⟨Z3260,Z6950,Z3260,Z3260⟩⟩,⟨⟨(R u88 Z1136 88),Z4464,Z7760,(R u88 Z1136 88)⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),(R Z5431 u22 22),(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,⟨(R u37 Z2703 37),Z6497,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3385,(R (R Z7050 u10 10) u74 74),Z3385,Z3385⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3427,Z7058,(R u1 Z11 1)⟩,⟨Z1141,(R Z4476 u36 36),Z7766,Z1141⟩,⟨(R (R (R Z2058 u102 102) u103 103) u120 120),(R Z5443 u22 22),(R (R (R Z2058 u102 102) u103 103) u120 120),(R (R (R Z2058 u102 102) u103 103) u120 120)⟩,⟨(R u37 Z2716 37),Z6525,(R u37 Z2716 37),(R u37 Z2716 37)⟩⟩,⟨⟨(R u72 Z332 72),Z3689,(R (R Z7185 u10 10) u74 74),(R u72 Z332 72)⟩,⟨(R u91 Z1383 91),Z4664,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2304 101),Z5750,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z2925 57),(R Z6728 u68 68),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z679,Z3875,(R (R Z7288 u10 10) u74 74),Z679⟩,⟨Z1529,(R Z4992 u36 36),Z1529,Z1529⟩,⟨(R u44 Z2436 44),(R Z6025 u68 68),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨(R u121 Z3137 121),(R Z6845 u68 68),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z887,Z4206,Z7555,Z887⟩,⟨(R (R (R Z1734 u2 2) u36 36) u38 38),Z5131,(R (R (R Z1734 u2 2) u36 36) u38 38),(R (R (R Z1734 u2 2) u36 36) u38 38)⟩,⟨Z2583,(R (R (R Z6181 u10 10) u74 74) u85 85),Z2583,Z2583⟩,⟨Z3266,Z6956,Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3508,(R Z7098 u85 85),(R u65 Z30 65)⟩,⟨(R u88 Z1184 88),Z4530,Z7790,(R u88 Z1184 88)⟩,⟨(R u44 Z2129 44),(R Z5489 u22 22),(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨Z2786,Z6569,Z2786,Z2786⟩⟩,⟨⟨(R u27 Z518 27),Z3749,(R (R (R Z7218 u10 10) u74 74) u85 85),(R u27 Z518 27)⟩,⟨(R u27 Z1400 27),Z4700,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2348,(R (R Z5779 u36 36) u120 120),Z2348,Z2348⟩,⟨Z2946,(R (R (R Z6748 u10 10) u68 68) u74 74),Z2946,Z2946⟩⟩,⟨⟨(R (R Z723 u74 74) u80 80),Z4074,Z7353,(R (R Z723 u74 74) u80 80)⟩,⟨Z1547,(R Z5020 u36 36),Z1547,Z1547⟩,⟨(R u44 Z2452 44),Z6066,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3179,(R Z6873 u68 68),Z3179,Z3179⟩⟩,⟨⟨Z931,Z4284,(R Z7599 u85 85),Z931⟩,⟨Z1799,Z5173,Z1799,Z1799⟩,⟨Z2621,(R (R Z6220 u10 10) u74 74),Z2621,Z2621⟩,⟨Z3282,Z6995,Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3568,Z7134,(R u65 Z125 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4572 u36 36),Z7814,(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2209,Z5569,Z2209,Z2209⟩,⟨Z2827,Z6628,Z2827,Z2827⟩⟩,⟨⟨(R u44 (R u16 Z572 16) 44),Z3810,(R (R Z7247 u10 10) u74 74),(R u44 (R u16 Z572 16) 44)⟩,⟨Z1449,(R Z4911 u36 36),Z1449,Z1449⟩,⟨(R Z2377 u102 102),Z5850,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨(R u121 Z2979 121),(R Z6770 u68 68),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z765,Z4110,Z7376,Z765⟩,⟨(R u91 Z1584 91),(R Z5053 u120 120),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u121 Z2519 121),Z6095,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3200,Z6897,Z3200,Z3200⟩⟩,⟨⟨Z992,(R Z4344 u22 22),(R Z7630 u85 85),Z992⟩,⟨(R (R Z1869 u68 68) u108 108),(R Z5270 u36 36),(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨Z2651,Z6277,Z2651,Z2651⟩,⟨(R Z3312 u120 120),Z7013,(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),Z3633,Z7161,(R u37 (R u1 Z213 1) 37)⟩,⟨(R Z1354 u74 74),Z4616,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u44 Z2239 44),(R Z5670 u36 36),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨Z2864,Z6686,Z2864,Z2864⟩⟩,⟨⟨Z640,Z3835,(R (R Z7266 u10 10) u74 74),Z640⟩,⟨Z1503,(R Z4953 u22 22),Z1503,Z1503⟩,⟨Z2406,Z5950,Z2406,Z2406⟩,⟨Z3091,(R (R Z6809 u68 68) u85 85),Z3091,Z3091⟩⟩,⟨⟨(R u16 Z793 16),Z4156,Z7523,(R u16 Z793 16)⟩,⟨(R u88 Z1641 88),(R Z5089 u22 22),(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨Z2562,Z6137,Z2562,Z2562⟩,⟨Z3236,Z6918,Z3236,Z3236⟩⟩,⟨⟨(R Z1039 u68 68),Z4412,Z7743,(R Z1039 u68 68)⟩,⟨(R u37 Z1961 37),Z5390,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2683,Z6393,Z2683,Z2683⟩,⟨Z3355,Z7036,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3447,Z7064,(R (R u1 Z18 1) u2 2)⟩,⟨Z1161,Z4490,Z7772,Z1161⟩,⟨(R u121 Z2093 121),(R (R Z5454 u22 22) u36 36),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u101 Z2738 101),Z6536,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u72 Z383 72),Z3694,(R (R Z7204 u10 10) u74 74),(R u72 Z383 72)⟩,⟨(R u91 Z1388 91),Z4671,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2313 101),(R Z5760 u36 36),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2932 121),(R Z6732 u68 68),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u16 Z686 16),Z3881,Z7310,(R u16 Z686 16)⟩,⟨Z1534,Z4999,Z1534,Z1534⟩,⟨(R u44 Z2440 44),(R (R Z6033 u10 10) u74 74),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨(R u121 Z3144 121),(R Z6851 u68 68),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R Z907 u2 2),Z4226,Z7564,(R Z907 u2 2)⟩,⟨Z1754,Z5137,Z1754,Z1754⟩,⟨Z2587,(R (R Z6194 u10 10) u74 74),Z2587,Z2587⟩,⟨Z3270,(R Z6962 u85 85),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3515,(R Z7104 u85 85),(R u65 Z34 65)⟩,⟨(R u88 Z1228 88),(R Z4540 u120 120),Z7795,(R u88 Z1228 88)⟩,⟨(R Z2164 u108 108),(R Z5493 u22 22),(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R (R Z2802 u102 102) u120 120),Z6578,(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩⟩,⟨⟨Z534,Z3754,(R (R (R Z7223 u10 10) u74 74) u85 85),Z534⟩,⟨(R u27 Z1404 27),(R Z4712 u120 120),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2354 u38 38),(R Z5787 u36 36),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u57 Z2950 57),(R (R (R Z6754 u10 10) u68 68) u74 74),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u16 Z727 16),(R Z4083 u36 36),Z7358,(R u16 Z727 16)⟩,⟨Z1551,Z5026,Z1551,Z1551⟩,⟨Z2463,Z6077,Z2463,Z2463⟩,⟨Z3184,(R Z6877 u68 68),Z3184,Z3184⟩⟩,⟨⟨Z935,Z4296,(R Z7606 u85 85),Z935⟩,⟨(R Z1812 u103 103),Z5177,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2630,(R (R Z6226 u10 10) u74 74),Z2630,Z2630⟩,⟨Z3288,Z6999,Z3288,Z3288⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3579,Z7140,(R u65 Z130 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4578 u36 36),Z7833,(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2219 u108 108),Z5591,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z2843,Z6658,Z2843,Z2843⟩⟩,⟨⟨(R u44 (R u16 Z584 16) 44),Z3816,(R (R Z7252 u10 10) u74 74),(R u44 (R u16 Z584 16) 44)⟩,⟨Z1467,Z4919,Z1467,Z1467⟩,⟨Z2382,Z5854,Z2382,Z2382⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z6775 u68 68),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z772 u80 80),Z4128,Z7387,(R Z772 u80 80)⟩,⟨(R u91 Z1591 91),Z5062,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2537,(R (R Z6102 u10 10) u74 74),Z2537,Z2537⟩,⟨Z3204,(R (R Z6903 u10 10) u74 74),Z3204,Z3204⟩⟩,⟨⟨Z1009,(R (R Z4355 u22 22) u120 120),Z7695,Z1009⟩,⟨(R u37 Z1882 37),(R Z5309 u120 120),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2658,Z6290,Z2658,Z2658⟩,⟨(R Z3316 u120 120),Z7023,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩,⟨⟨⟨Z247,Z3641,Z7167,Z247⟩,⟨(R Z1358 u74 74),Z4632,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u44 (R Z2248 u36 36) 44),(R Z5710 u36 36),(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨Z2871,(R Z6713 u68 68),Z2871,Z2871⟩⟩,⟨⟨Z645,Z3841,(R (R Z7270 u10 10) u74 74),Z645⟩,⟨Z1510,(R Z4957 u22 22),Z1510,Z1510⟩,⟨Z2414,(R (R (R Z5963 u10 10) u68 68) u74 74),Z2414,Z2414⟩,⟨Z3100,(R (R Z6814 u68 68) u85 85),Z3100,Z3100⟩⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z4163,Z7529,(R u16 (R Z801 u8 8) 16)⟩,⟨(R Z1655 u80 80),(R Z5095 u22 22),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2567,Z6151,Z2567,Z2567⟩,⟨Z3246,Z6924,Z3246,Z3246⟩⟩,⟨⟨(R Z1066 u22 22),(R Z4432 u36 36),Z7747,(R Z1066 u22 22)⟩,⟨(R u37 Z1971 37),Z5402,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2693,(R Z6419 u85 85),Z2693,Z2693⟩,⟨Z3373,(R (R Z7042 u10 10) u74 74),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3471,Z7086,(R u65 Z22 65)⟩,⟨(R Z1169 u24 24),Z4504,Z7782,(R Z1169 u24 24)⟩,⟨(R u121 Z2106 121),(R Z5463 u22 22),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2755,Z6552,Z2755,Z2755⟩⟩,⟨⟨Z406,Z3727,(R (R Z7209 u10 10) u74 74),Z406⟩,⟨(R u91 Z1392 91),(R Z4680 u120 120),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u101 Z2322 101),(R Z5767 u36 36),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2938 121),(R Z6739 u68 68),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z706,Z3891,Z7318,Z706⟩,⟨Z1539,(R Z5012 u36 36),Z1539,Z1539⟩,⟨(R u16 Z2444 16),Z6037,(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3158,(R Z6857 u68 68),Z3158,Z3158⟩⟩,⟨⟨Z918,Z4252,(R Z7587 u85 85),Z918⟩,⟨(R Z1761 u102 102),Z5146,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2591,(R (R Z6202 u10 10) u74 74),Z2591,Z2591⟩,⟨Z3274,(R Z6968 u85 85),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),Z3524,Z7122,(R (R Z87 u68 68) u74 74)⟩,⟨(R u88 (R u72 Z1233 72) 88),Z4548,Z7806,(R u88 (R u72 Z1233 72) 88)⟩,⟨(R Z2168 u74 74),Z5509,(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨Z2806,Z6605,Z2806,Z2806⟩⟩,⟨⟨(R u91 Z548 91),Z3776,(R (R Z7238 u10 10) u74 74),(R u91 Z548 91)⟩,⟨(R u91 Z1424 91),Z4722,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2361,(R Z5798 u120 120),Z2361,Z2361⟩,⟨(R u57 Z2954 57),(R (R (R Z6759 u10 10) u68 68) u74 74),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u16 Z733 16),Z4093,Z7362,(R u16 Z733 16)⟩,⟨(R u27 Z1558 27),(R Z5038 u120 120),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2482 u108 108),Z6082,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3192,(R Z6883 u68 68),Z3192,Z3192⟩⟩,⟨⟨(R u27 Z954 27),Z4312,(R Z7611 u85 85),(R u27 Z954 27)⟩,⟨Z1845,(R Z5188 u120 120),Z1845,Z1845⟩,⟨Z2641,Z6237,Z2641,Z2641⟩,⟨Z3296,Z7004,Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u8 8) u36 36),Z3613,Z7144,(R (R (R Z163 u2 2) u8 8) u36 36)⟩,⟨Z1307,(R Z4588 u36 36),Z7837,Z1307⟩,⟨(R u44 Z2224 44),Z5601,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R (R Z2853 u103 103) u120 120),Z6667,(R (R Z2853 u103 103) u120 120),(R (R Z2853 u103 103) u120 120)⟩⟩,⟨⟨(R (R (R Z614 u74 74) u80 80) u108 108),Z3824,(R (R Z7256 u10 10) u74 74),(R (R (R Z614 u74 74) u80 80) u108 108)⟩,⟨Z1483,Z4930,Z1483,Z1483⟩,⟨Z2394,(R Z5870 u120 120),Z2394,Z2394⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z6793 u68 68) u85 85),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z776,Z4140,Z7394,Z776⟩,⟨(R u91 Z1598 91),Z5070,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2551,Z6129,Z2551,Z2551⟩,⟨Z3208,(R (R Z6908 u10 10) u74 74),Z3208,Z3208⟩⟩,⟨⟨(R Z1014 u24 24),(R Z4368 u22 22),Z7733,(R Z1014 u24 24)⟩,⟨(R u101 Z1898 101),(R Z5376 u36 36),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2668 u36 36),Z6366,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3325,Z7027,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u72 Z287 72),Z3647,(R (R (R Z7175 u10 10) u74 74) u85 85),(R u72 Z287 72)⟩,⟨(R u27 Z1368 27),Z4648,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u37 Z2281 37),Z5732,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R Z2882 u24 24),(R (R Z6718 u68 68) u85 85),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨Z666,Z3860,(R (R Z7280 u10 10) u74 74),Z666⟩,⟨Z1519,(R Z4964 u22 22),Z1519,Z1519⟩,⟨Z2421,(R Z5997 u68 68),Z2421,Z2421⟩,⟨Z3105,(R Z6830 u68 68),Z3105,Z3105⟩⟩,⟨⟨(R u1 Z836 1),Z4172,Z7535,(R u1 Z836 1)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5108,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2573,Z6158,Z2573,Z2573⟩,⟨Z3257,Z6929,Z3257,Z3257⟩⟩,⟨⟨(R u88 Z1133 88),Z4452,Z7757,(R u88 Z1133 88)⟩,⟨Z2011,(R Z5408 u120 120),Z2011,Z2011⟩,⟨(R Z2698 u120 120),(R Z6441 u85 85),(R Z2698 u120 120),(R Z2698 u120 120)⟩,⟨Z3380,(R (R Z7047 u10 10) u74 74),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3489,Z7092,(R u65 Z26 65)⟩,⟨(R u88 Z1180 88),Z4524,Z7786,(R u88 Z1180 88)⟩,⟨(R u44 Z2118 44),(R (R Z5471 u22 22) u36 36),(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6561,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z447 65),Z3743,(R (R Z7213 u10 10) u74 74),(R u65 Z447 65)⟩,⟨(R u27 Z1396 27),Z4688,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2339,(R Z5773 u36 36),Z2339,Z2339⟩,⟨(R u121 Z2942 121),(R Z6744 u68 68),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z719 u74 74) u80 80),Z4052,(R Z7328 u85 85),(R (R Z719 u74 74) u80 80)⟩,⟨Z1543,(R Z5016 u36 36),Z1543,Z1543⟩,⟨(R u44 (R u16 Z2448 16) 44),Z6057,(R u44 (R u16 Z2448 16) 44),(R u44 (R u16 Z2448 16) 44)⟩,⟨Z3173,(R Z6869 u68 68),Z3173,Z3173⟩⟩,⟨⟨Z925,Z4268,(R Z7593 u85 85),Z925⟩,⟨(R Z1786 u36 36),(R Z5155 u36 36),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2600,(R (R Z6210 u10 10) u74 74),Z2600,Z2600⟩,⟨Z3278,Z6983,Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3540,Z7129,(R u1 Z91 1)⟩,⟨(R u88 (R u72 Z1241 72) 88),(R Z4564 u36 36),Z7810,(R u88 (R u72 Z1241 72) 88)⟩,⟨(R u44 Z2175 44),(R (R Z5547 u36 36) u120 120),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨Z2813,Z6616,Z2813,Z2813⟩⟩,⟨⟨(R u91 Z558 91),Z3786,(R (R Z7243 u10 10) u74 74),(R u91 Z558 91)⟩,⟨(R u91 Z1429 91),Z4904,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2368,Z5842,Z2368,Z2368⟩,⟨(R u121 Z2975 121),(R (R (R Z6763 u10 10) u68 68) u74 74),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z744,Z4098,Z7371,Z744⟩,⟨(R u27 Z1566 27),(R Z5043 u120 120),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R (R Z2486 u80 80) u108 108),Z6088,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3196,Z6892,Z3196,Z3196⟩⟩,⟨⟨(R u91 Z977 91),(R Z4324 u22 22),(R Z7621 u85 85),(R u91 Z977 91)⟩,⟨(R Z1865 u108 108),(R Z5221 u22 22),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2646,Z6263,Z2646,Z2646⟩,⟨Z3303,Z7008,Z3303,Z3303⟩⟩⟩,⟨⟨⟨Z194,Z3617,Z7149,Z194⟩,⟨(R Z1331 u10 10),Z4600,Z7848,(R Z1331 u10 10)⟩,⟨(R u44 Z2230 44),Z5636,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R Z2858 u103 103),Z6678,(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨Z618,Z3829,(R (R Z7261 u10 10) u74 74),Z618⟩,⟨(R Z1498 u85 85),Z4945,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2400,Z5918,Z2400,Z2400⟩,⟨Z3052,(R Z6801 u68 68),Z3052,Z3052⟩⟩,⟨⟨(R u16 Z783 16),Z4148,(R Z7497 u85 85),(R u16 Z783 16)⟩,⟨(R u16 Z1622 16),Z5082,(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨Z2558,Z6133,Z2558,Z2558⟩,⟨Z3219,(R (R Z6913 u10 10) u74 74),Z3219,Z3219⟩⟩,⟨⟨(R u88 Z1026 88),Z4398,Z7738,(R u88 Z1026 88)⟩,⟨(R u101 Z1903 101),(R Z5381 u36 36),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2676,Z6382,Z2676,Z2676⟩,⟨Z3341,Z7031,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R Z322 u8 8),Z3665,(R (R Z7180 u10 10) u74 74),(R Z322 u8 8)⟩,⟨(R u91 Z1379 91),(R Z4658 u120 120),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u37 Z2290 37),Z5737,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 Z2914 57),(R Z6723 u68 68),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z671,Z3866,(R (R Z7284 u10 10) u74 74),Z671⟩,⟨(R Z1525 u22 22),Z4979,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R Z2430 u103 103),(R Z6020 u68 68),(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨(R u57 Z3118 57),(R Z6840 u68 68),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u65 Z859 65),Z4182,Z7541,(R u65 Z859 65)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5120,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2579,Z6168,Z2579,Z2579⟩,⟨Z3262,Z6951,Z3262,Z3262⟩⟩,⟨⟨(R u88 Z1137 88),Z4468,Z7761,(R u88 Z1137 88)⟩,⟨(R (R Z2035 u8 8) u38 38),(R Z5432 u22 22),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u37 Z2706 37),Z6499,(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3386,(R (R Z7051 u10 10) u74 74),Z3386,Z3386⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38707 ok38707)
