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
private def s16064 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 1153019920293822476) (lf 90119) (lf 90119)) (node (lf 3825541145) (lf 120959567364166) (lf 3825541145) (lf 3825541145)) (lf 61029942616135) (lf 3195211)) (node (node (lf 14429659287) (lf 1044956066809086003) (lf 14429659287) (lf 14429659287)) (node (lf 17114325151) (lf 1071984262045827114) (lf 17114325151) (lf 17114325151)) (lf 62129856946257) (lf 8412471985918548705304)) (node (node (lf 6509813785) (lf 999907975236206600) (lf 6509813785) (lf 6509813785)) (lf 1513271053890756686) (lf 68727329366109) (lf 1026930677478359080)) (node (node (lf 130304812884133) (lf 8191345237617185357836) (lf 130304812884133) (lf 130304812884133)) (lf 105785658228184424664186958) (lf 3547567) (lf 1008922878186094676))) (node (node (node (lf 107763146522757) (lf 16577790056) (lf 107763146522757) (lf 107763146522757)) (node (lf 34638576050203) (lf 129757271130206) (lf 34638576050203) (lf 34638576050203)) (lf 66528037642343) (lf 3342685)) (node (node (lf 1507481) (lf 990868890009567240) (lf 1507481) (lf 1507481)) (node (lf 1459221260487139394) (lf 8781641078763290329156) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 2007219) (lf 1008916277895102488)) (node (node (lf 99517145063587) (lf 84671790792716) (lf 99517145063587) (lf 99517145063587)) (lf 134154714497220) (lf 9445872513900345000124) (lf 1008908582655885370)) (node (node (lf 131403384938639) (lf 130851414065166) (lf 131403384938639) (lf 131403384938639)) (lf 794719) (lf 3326223) (lf 1144050658216755320))) (node (node (node (lf 106507) (lf 891811143516471332) (lf 106507) (lf 106507)) (node (lf 11658900734477227950108) (lf 9445723842328297963546) (lf 11658900734477227950108) (lf 11658900734477227950108)) (lf 1049465172316979368) (lf 3162479)) (node (node (lf 4093878299) (lf 12616957960) (lf 4093878299) (lf 4093878299)) (node (lf 114362699792580) (lf 9445723872015111913552) (lf 114362699792580) (lf 114362699792580)) (lf 16712114357) (lf 864785696924631068)) (node (node (lf 3154452519) (lf 738667307521572876) (lf 3154452519) (lf 3154452519)) (lf 8120885333) (lf 2105473) (lf 1026930677881012270)) (node (node (lf 1532083) (lf 8707908115977032499214) (lf 1532083) (lf 1532083)) (lf 140752589668560) (lf 3424553) (lf 135802974158899))) (node (node (node (lf 1171597) (lf 1071960072789655603) (lf 1171597) (lf 1171597)) (node (lf 9298010295745849426076) (lf 8560289139485441769508) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 16980484325) (lf 3473785)) (node (node (lf 120958896808076) (lf 990882084149297160) (lf 120958896808076) (lf 120958896808076)) (lf 1810573) (lf 141303956283625) (lf 8412724189696705167388)) (node (node (lf 128104447402149) (lf 8191237151226128269324) (lf 128104447402149) (lf 128104447402149)) (lf 6376087579) (lf 70926084087873) (lf 1008916280176803898)) (node (node (lf 1564857) (lf 15972810794) (lf 1564857) (lf 1564857)) (lf 107598678058756990325784612) (lf 3375425) (lf 9396215820)))) (node (node (node (node (lf 286739) (lf 12013830180) (lf 286739) (lf 286739)) (node (lf 12416622761) (lf 130855172161606) (lf 12416622761) (lf 12416622761)) (lf 131407277777123) (lf 3211601)) (node (node (lf 14429708439) (lf 1071978764487606323) (lf 14429708439) (lf 14429708439)) (node (lf 8657575997) (lf 8781641074365243818044) (lf 8657575997) (lf 8657575997)) (lf 62129722695761) (lf 954857689203769368)) (node (node (lf 6510092313) (lf 1062970465587003400) (lf 6510092313) (lf 6510092313)) (lf 5839167571) (lf 114852675792889672658288700) (lf 1144024267790204968)) (node (node (lf 25841409253391) (lf 9445723834631716569100) (lf 25841409253391) (lf 25841409253391)) (lf 123710025162911) (lf 3227913) (lf 1144031966519083094))) (node (node (node (lf 2617319431) (lf 15972884590) (lf 2617319431) (lf 2617319431)) (node (lf 9224227824150620029082) (lf 8560027925209495666714) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 62129454227497) (lf 3318163)) (node (node (lf 85231410240267290920763402) (lf 1071933684510195720) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1630279) (lf 8781713136357328388164) (lf 1630279) (lf 1630279)) (lf 2056371) (lf 1144024266716463128)) (node (node (lf 99517145063557) (lf 108861046964236) (lf 99517145063557) (lf 99517145063557)) (lf 6376054855) (lf 115457138711701987074490430) (lf 138551888281724)) (node (node (lf 1433769) (lf 882783596853936142) (lf 1433769) (lf 1433769)) (lf 794717) (lf 3195163) (lf 1008922872280514644))) (node (node (node (lf 1155085) (lf 1044925280483172388) (lf 1155085) (lf 1155085)) (node (lf 139100906021045) (lf 7305793448880598712356) (lf 139100906021045) (lf 139100906021045)) (lf 7449976939) (lf 3441009)) (node (node (lf 4093878285) (lf 14764703752) (lf 4093878285) (lf 4093878285)) (node (lf 745551) (lf 9445795929609149972560) (lf 745551) (lf 745551)) (lf 16443547829) (lf 7084360458003596869660)) (node (node (lf 15503532199) (lf 8560027917512914272268) (lf 15503532199) (lf 15503532199)) (lf 8120885273) (lf 70927023743073) (lf 9150593962542034059310)) (node (node (lf 134702591025317) (lf 127553684439066) (lf 134702591025317) (lf 134702591025317)) (lf 15504007331) (lf 3244331) (lf 98415686025224))) (node (node (node (lf 13959807116) (lf 1071964470836232243) (lf 13959807116) (lf 13959807116)) (node (lf 4362592303) (lf 1044938474622779434) (lf 4362592303) (lf 4362592303)) (lf 1957999) (lf 3391869)) (node (node (lf 6375596047) (lf 120952453414920) (lf 6375596047) (lf 6375596047)) (lf 7449747535) (lf 1153058410315284664) (lf 1116978477548830748)) (node (node (lf 128105521160357) (lf 7674737324360576057356) (lf 128105521160357) (lf 128105521160357)) (lf 68725987057693) (lf 141304358969537) (lf 1144024269400817728)) (node (node (lf 1466535) (lf 127555966140476) (lf 1466535) (lf 1466535)) (lf 130307766132933) (lf 3178821) (lf 891811141905858572)))) (node (node (node (node (lf 1204357) (lf 13289021510) (lf 1204357) (lf 1204357)) (node (lf 16711688377) (lf 127557308317776) (lf 16711688377) (lf 16711688377)) (lf 128108608413863) (lf 3342673)) (node (node (lf 3825410057) (lf 9395339272) (lf 3825410057) (lf 3825410057)) (node (lf 12953559225) (lf 8707755023276515573828) (lf 12953559225) (lf 12953559225)) (lf 958563) (lf 8264925054926368129048)) (node (node (lf 1297089473536032792) (lf 639588115719241740) (lf 1297089473536032792) (lf 1297089473536032792)) (lf 117661972979858) (lf 141304224719085) (lf 8265105207707556298792)) (node (node (lf 11142328850567594852390) (lf 8707908114877520871436) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 139653010940062) (lf 3195149) (lf 1144037464077221984))) (node (node (node (lf 11208351879) (lf 936833390257528858) (lf 11208351879) (lf 11208351879)) (node (lf 35738222026781) (lf 7674728324857902694426) (lf 35738222026781) (lf 35738222026781)) (lf 13282196226605860044840) (lf 3408231)) (node (node (lf 102815008792731) (lf 846754799297871880) (lf 102815008792731) (lf 102815008792731)) (node (lf 127008023060679) (lf 9445669823322025230406) (lf 127008023060679) (lf 127008023060679)) (lf 9224480056518695862450) (lf 8265105198911463276568)) (node (node (lf 125906229436549) (lf 127552744914956) (lf 125906229436549) (lf 125906229436549)) (lf 118211661586583) (lf 140204578824415) (lf 1117015864433901664)) (node (node (lf 1581225) (lf 8117450176030667472910) (lf 1581225) (lf 1581225)) (lf 8657838161) (lf 3244321) (lf 1117015860944175200))) (node (node (node (lf 1171471) (lf 114354578415658) (lf 1171471) (lf 1171471)) (node (lf 139101174472885) (lf 8191246171619522560036) (lf 139101174472885) (lf 139101174472885)) (lf 8255299691) (lf 3391859)) (node (node (lf 103914386186381) (lf 15972810760) (lf 103914386186381) (lf 103914386186381)) (node (lf 1712325) (lf 8781695135152958406748) (lf 1712325) (lf 1712325)) (lf 974951) (lf 7084387479601361141788)) (node (node (lf 1384489) (lf 891789696731267084) (lf 1384489) (lf 1384489)) (lf 8120967193) (lf 70926889590881) (lf 837768494254080052)) (node (node (lf 1098979476296319140) (lf 108862657576996) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 59930162520101) (lf 3440943) (lf 108863664209928))) (node (node (node (lf 14161240211) (lf 1071965570347876403) (lf 14161240211) (lf 14161240211)) (node (lf 8523341871) (lf 990900775847247914) (lf 8523341871) (lf 8523341871)) (lf 110620845065368920025317422) (lf 3473791)) (node (node (lf 105014032031887) (lf 891820483057057800) (lf 105014032031887) (lf 105014032031887)) (lf 5302181903) (lf 8389615675) (lf 8264925058224903012382)) (node (node (lf 10994736874783047434250) (lf 8707754992490189996044) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 15101304989) (lf 1157564759124213952) (lf 9150593972437638709312)) (node (node (lf 1368215) (lf 114362363281476) (lf 1368215) (lf 1368215)) (lf 128108474179749) (lf 3293509) (lf 990890333708189708)))) (node (node (node (node (lf 1335443) (lf 14764703795) (lf 1335443) (lf 1335443)) (node (lf 1531963) (lf 129757136912476) (lf 1531963) (lf 1531963)) (lf 9076843046387410583718) (lf 3178845)) (node (node (lf 1253526) (lf 846753699786227720) (lf 1253526) (lf 1253526)) (node (lf 565315) (lf 8191291225207982391364) (lf 565315) (lf 565315)) (lf 111830139851395718072385586) (lf 8265006119719660945432)) (node (node (lf 1351717) (lf 8117206980551277395980) (lf 1351717) (lf 1351717)) (lf 7852499029) (lf 139104664527037) (lf 837768498280611892)) (node (node (lf 16040452263) (lf 114358739402766) (lf 16040452263) (lf 16040452263)) (lf 53332690051153) (lf 3326221) (lf 126457259884646))) (node (node (node (lf 22541666164743) (lf 1044919782925033498) (lf 22541666164743) (lf 22541666164743)) (node (lf 35738221977629) (lf 8117504225823265783834) (lf 35738221977629) (lf 35738221977629)) (lf 136904835899593) (lf 3195245)) (node (node (lf 102265051635858) (lf 1071934784021839880) (lf 102265051635858) (lf 102265051635858)) (node (lf 126458200121478) (lf 9445777909713082318918) (lf 126458200121478) (lf 126458200121478)) (lf 8121131061) (lf 9298167903037351002136)) (node (node (lf 8412526037914533249156) (lf 693631311247785996) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1108003719927611542) (lf 9445881521099734106302) (lf 7084360467899201519662)) (node (node (lf 483379) (lf 8781532962685419290638) (lf 483379) (lf 483379)) (lf 141302345490653) (lf 3227941) (lf 9372063005305799114848))) (node (node (node (lf 9961593105864873598986) (lf 127551335628842) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 139100905906333) (lf 8117504231320823922724) (lf 139100905906333) (lf 139100905906333)) (lf 68727060930661) (lf 3252619)) (node (node (lf 103364630364300) (lf 990876586591076360) (lf 103364630364300) (lf 103364630364300)) (lf 1810629) (lf 2023655) (lf 9371783744745506291740)) (node (node (lf 57727112224777) (lf 1071933684510441484) (lf 57727112224777) (lf 57727112224777)) (lf 6376104027) (lf 70926889394241) (lf 1008916279774150708)) (node (node (lf 417831) (lf 13959299114) (lf 417831) (lf 417831)) (lf 57731139018789) (lf 3424567) (lf 130853897093128))) (node (node (node (lf 84023517438318590189256710) (lf 1044949469739221043) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12819325103) (lf 999913472794427434) (lf 12819325103) (lf 12819325103)) (lf 17047609518) (lf 1008911876090257472)) (node (node (lf 855771350710796430) (lf 1044942872669356040) (lf 855771350710796430) (lf 855771350710796430)) (lf 1712209) (lf 139654890217658) (lf 9150593953745941037086)) (node (node (lf 15906218149) (lf 8560226075896518934540) (lf 15906218149) (lf 15906218149)) (lf 1826911) (lf 3195139) (lf 1135012667536048192)) (node (node (lf 8120639541) (lf 129755526299716) (lf 8120639541) (lf 8120639541)) (lf 8707908163813707907236) (lf 3227975) (lf 1062947927746248716))))) (node (node (node (node (node (lf 155655) (lf 9529876494) (lf 155655) (lf 155655)) (node (lf 8120639529) (lf 122059079008326) (lf 8120639529) (lf 8120639529)) (lf 61029808365639) (lf 3260747)) (node (node (lf 10671546515) (lf 1071977664975962163) (lf 10671546515) (lf 10671546515)) (node (lf 1581121) (lf 1071986461069115434) (lf 1581121) (lf 1581121)) (lf 62129856913489) (lf 756688307798474776)) (node (node (lf 6510092319) (lf 1062958370958917640) (lf 6510092319) (lf 6510092319)) (lf 1513271053890756686) (lf 68726792364093) (lf 1035937876733116456)) (node (node (lf 130304812884109) (lf 8560280119092047478796) (lf 130304812884109) (lf 130304812884109)) (lf 105784551419033653416149022) (lf 3383707) (lf 1144030867007455316))) (node (node (node (lf 1105927) (lf 15839158380) (lf 1105927) (lf 1105927)) (node (lf 67623924883483) (lf 140752387571806) (lf 67623924883483) (lf 67623924883483)) (lf 62129454243881) (lf 3162463)) (node (node (lf 1269787) (lf 999876089398525960) (lf 1269787) (lf 1269787)) (node (lf 178126521409602) (lf 9445723865418042146884) (lf 178126521409602) (lf 178126521409602)) (lf 2023603) (lf 1026930676404617240)) (node (node (lf 125905424130211) (lf 90169349013516) (lf 125905424130211) (lf 125905424130211)) (lf 134155184283844) (lf 9335178535360133824700) (lf 1008911881190768704)) (node (node (lf 131404458745999) (lf 7231862345302922264590) (lf 131404458745999) (lf 131404458745999)) (lf 6510338129) (lf 3490067) (lf 1144052857240010876))) (node (node (node (lf 122891) (lf 1112497970618089508) (lf 122891) (lf 122891)) (node (lf 106115557187765) (lf 8781713113267584204826) (lf 106115557187765) (lf 106115557187765)) (lf 9150634525732254580904) (lf 3285391)) (node (node (lf 6241361947) (lf 13153894408) (lf 6241361947) (lf 6241361947)) (node (lf 1044949476249747652) (lf 8560289163674697580624) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 16980549861) (lf 109962706780188)) (node (node (lf 6912548903) (lf 7305649320498383061004) (lf 6912548903) (lf 6912548903)) (lf 5839167513) (lf 70927023808625) (lf 1117002670428586030)) (node (node (lf 1466531) (lf 107762474844186) (lf 1466531) (lf 1466531)) (lf 140752589652176) (lf 3457321) (lf 135803645329459))) (node (node (node (lf 14026924173) (lf 891820483057057843) (lf 14026924173) (lf 14026924173)) (node (lf 9298023808193998979228) (lf 8781650068370359042084) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 139104127590573) (lf 3539321)) (node (node (lf 1302559) (lf 999889283538255880) (lf 1302559) (lf 1302559)) (lf 1941645) (lf 141303956185273) (lf 1008892085954936860)) (node (node (lf 15637749927) (lf 8560172032700990390284) (lf 15637749927) (lf 15637749927)) (lf 8255135771) (lf 141304359002361) (lf 1144024268998164538)) (node (node (lf 1515687) (lf 107764756545596) (lf 1515687) (lf 1515687)) (lf 128108474425541) (lf 3440961) (lf 693631311851765772)))) (node (node (node (node (lf 548883) (lf 1466410) (lf 548883) (lf 548883)) (node (lf 12416622745) (lf 140750776959046) (lf 12416622745) (lf 12416622745)) (lf 128108608643271) (lf 3244369)) (node (node (lf 14429642887) (lf 1071984262045827123) (lf 14429642887) (lf 14429642887)) (node (lf 11806492703664705601592) (lf 8117459212916736180292) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 70926084186193) (lf 1008900884732313624)) (node (node (lf 1297071879068287000) (lf 1044957166320730120) (lf 1297071879068287000) (lf 1297071879068287000)) (lf 5704933395) (lf 141304224768237) (lf 7896161319033439420456)) (node (node (lf 34637770743823) (lf 8560289126291302236172) (lf 34637770743823) (lf 34637770743823)) (lf 140202833862815) (lf 3293449) (lf 1026943873765376096))) (node (node (node (lf 4764803079) (lf 738675004706947098) (lf 4764803079) (lf 4764803079)) (node (lf 1126004372998078618) (lf 8781388854094412939290) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 66527500738601) (lf 3514795)) (node (node (lf 85232590831888008332066826) (lf 1152998479010824200) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12027664488512300269574) (lf 8117504250012521594950) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 1859795) (lf 7896161310237346398232)) (node (node (lf 125906229469349) (lf 114358605185036) (lf 125906229469349) (lf 125906229469349)) (lf 6376054807) (lf 141304358985967) (lf 139651399909502)) (node (node (lf 1581231) (lf 990869989521440782) (lf 1581231) (lf 1581231)) (lf 70925010313297) (lf 3277083) (lf 9150593983432754987092))) (node (node (node (lf 147336437276682) (lf 1044925281490239524) (lf 147336437276682) (lf 147336437276682)) (node (lf 103916399599773) (lf 8781532974780047196196) (lf 103916399599773) (lf 103916399599773)) (lf 7315742819) (lf 3482023)) (node (node (lf 6241361933) (lf 14898937864) (lf 6241361933) (lf 6241361933)) (node (lf 876623) (lf 8560289170271767347292) (lf 876623) (lf 876623)) (lf 16443416757) (lf 8412526031313100505116)) (node (node (lf 15503515811) (lf 8707601870102859120652) (lf 15503515811) (lf 15503515811)) (lf 8120967253) (lf 70927023743041) (lf 7084387492795500675124)) (node (node (lf 846777897163571364) (lf 129752707727386) (lf 846777897163571364) (lf 846777897163571364)) (lf 126459139874978) (lf 3309867) (lf 417800))) (node (node (node (lf 10109185075051814371347) (lf 1071964471440556100) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 4362592287) (lf 891820483057057834) (lf 4362592287) (lf 4362592287)) (lf 69826572574827) (lf 3416479)) (node (node (lf 52228882915343) (lf 129749620178952) (lf 52228882915343) (lf 52228882915343)) (lf 5436465167) (lf 1121531563521933496) (lf 1134992876326748188)) (node (node (lf 15637881001) (lf 8117459182130410602508) (lf 15637881001) (lf 15637881001)) (lf 12839492374438441861204) (lf 1157564759124410592) (lf 8265105220901695832128)) (node (node (lf 1466519) (lf 129754989428796) (lf 1466519) (lf 1466519)) (lf 130307766132901) (lf 3195205) (lf 891789700019830796)))) (node (node (node (node (lf 1335429) (lf 13960110160) (lf 1335429) (lf 1335429)) (node (lf 12416524441) (lf 129756331606096) (lf 12416524441) (lf 12416524441)) (lf 131407143526599) (lf 3424599)) (node (node (lf 204809) (lf 693631310173929480) (lf 204809) (lf 204809)) (node (lf 17248559293) (lf 8781541999571487998020) (lf 17248559293) (lf 17248559293)) (lf 958515) (lf 6862999526919656341528)) (node (node (lf 2885984291) (lf 7231763265011608305676) (lf 2885984291) (lf 2885984291)) (lf 1744981) (lf 141304224719037) (lf 9150548923247225389096)) (node (node (lf 11142328850567594852366) (lf 9445777877827245113356) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 139652943757470) (lf 3244301) (lf 125357748256868))) (node (node (node (lf 13355835527) (lf 936833392875012122) (lf 13355835527) (lf 13355835527)) (node (lf 68723839311931) (lf 8117450182627737239578) (lf 68723839311931) (lf 68723839311931)) (lf 128108608659625) (lf 3424615)) (node (node (lf 837756402579759250) (lf 882783596853706760) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 126458200129735) (lf 8560280150977884684358) (lf 126458200129735) (lf 126458200129735)) (lf 2007157) (lf 9150548914451132366872)) (node (node (lf 6641602578041397330052) (lf 129751768203276) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 122609976533143) (lf 140204578824383) (lf 1135030262943416416)) (node (node (lf 105564794618024) (lf 8191237152325639897102) (lf 105564794618024) (lf 105564794618024)) (lf 794705) (lf 3277089) (lf 1135030259722092640))) (node (node (node (lf 25840603750407) (lf 114357195898922) (lf 25840603750407) (lf 25840603750407)) (node (lf 103915996946589) (lf 8560181053094384680996) (lf 103915996946589) (lf 103915996946589)) (lf 7449960491) (lf 3473779)) (node (node (lf 121506572230797) (lf 17180917768) (lf 121506572230797) (lf 121506572230797)) (node (lf 1810641) (lf 8781713149551467921500) (lf 1810641) (lf 1810641)) (lf 974935) (lf 8264979100320919928860)) (node (node (lf 22542605918217) (lf 936825693676060684) (lf 22542605918217) (lf 22542605918217)) (lf 1549291054145634328) (lf 70926889590849) (lf 9150422829054728552500)) (node (node (lf 466995) (lf 114360215797796) (lf 466995) (lf 466995)) (lf 55531981545509) (lf 3457327) (lf 114354578415624))) (node (node (node (lf 2080579607) (lf 1071965570952183878) (lf 2080579607) (lf 2080579607)) (node (lf 12953575599) (lf 999907975236206634) (lf 12953575599) (lf 12953575599)) (lf 140203773452463) (lf 1008889885857349643)) (node (node (lf 122606218076303) (lf 936856480001851400) (lf 122606218076303) (lf 122606218076303)) (lf 7449862223) (lf 17114833147) (lf 8265006123018195828766)) (node (node (lf 10994736881380117200906) (lf 8781541968785162420236) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 14832803997) (lf 1157564758855778496) (lf 9298167925027583557696)) (node (node (lf 9076653869361316282518) (lf 120959433146436) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 134706081079461) (lf 3342661) (lf 990868891822161932)))) (node (node (node (node (lf 89070240841860) (lf 14765416540) (lf 89070240841860) (lf 89070240841860)) (node (lf 34638710399019) (lf 130856648556636) (lf 34638710399019) (lf 34638710399019)) (lf 9076870068535266164902) (lf 3195229)) (node (node (lf 12349284502) (lf 882782497342062600) (lf 12349284502) (lf 12349284502)) (node (lf 581699) (lf 8560226106682844512324) (lf 581699) (lf 581699)) (lf 2056437) (lf 864774698855563288)) (node (node (lf 1315106069458231330) (lf 8190993956846249820172) (lf 1315106069458231330) (lf 1315106069458231330)) (lf 1098999269653364932) (lf 139104664395965) (lf 864790096044884020)) (node (node (lf 12819226767) (lf 120955809267726) (lf 12819226767) (lf 12819226767)) (lf 6510338141) (lf 3162383) (lf 1117019164847833190))) (node (node (node (lf 145137145552902) (lf 1071941381091909658) (lf 145137145552902) (lf 145137145552902)) (node (lf 68723839311925) (lf 8781587012478017601562) (lf 68723839311925) (lf 68723839311925)) (lf 136904835899561) (lf 3244397)) (node (node (lf 102265185853586) (lf 10334978056) (lf 102265185853586) (lf 102265185853586)) (node (lf 114912455614661) (lf 8191345275000580702288) (lf 114912455614661) (lf 114912455614661)) (lf 8389566565) (lf 6862945485923151052828)) (node (node (lf 8412526040113556504708) (lf 7305604284502109274124) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1108007568553853078) (lf 9445881521099733975230) (lf 900825490267832366)) (node (node (lf 417827) (lf 9445615749340171108366) (lf 417827) (lf 417827)) (lf 1153045214564942032) (lf 3309861) (lf 1135043453861691504))) (node (node (node (lf 10671480967) (lf 130849266098218) (lf 10671480967) (lf 10671480967)) (node (lf 7084401006900703232156) (lf 8191291207615796346916) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 13429788193594314408036) (lf 3408249)) (node (node (lf 120956816408716) (lf 1044919782924828680) (lf 120956816408716) (lf 120956816408716)) (lf 1941701) (lf 2023639) (lf 8265006121918684200988)) (node (node (lf 57728185999369) (lf 7305757406889440149516) (lf 57728185999369) (lf 57728185999369)) (lf 6241869851) (lf 70926621089889) (lf 1144024268595511348)) (node (node (lf 417815) (lf 14764703786) (lf 417815) (lf 417815)) (lf 64328745918533) (lf 3522871) (lf 140749501890568))) (node (node (node (lf 10268893331) (lf 1044949470746050640) (lf 10268893331) (lf 10268893331)) (node (lf 12819325087) (lf 999920069864292394) (lf 12819325087) (lf 12819325087)) (lf 139654017630382) (lf 900805697581842456)) (node (node (lf 999903581552459926) (lf 1062957271447273480) (lf 999903581552459926) (lf 999903581552459926)) (lf 1513271053890756686) (lf 2072701) (lf 1144001175227334686)) (node (node (lf 12684992653) (lf 8707800028486463782924) (lf 12684992653) (lf 12684992653)) (lf 69825364451415) (lf 3252619) (lf 1144019866925006912)) (node (node (lf 4362543145) (lf 130855037943876) (lf 4362543145) (lf 4362543145)) (lf 9003056068993060733092) (lf 3260743) (lf 1071933684510515212))))) (node (node (node (node (node (lf 286727) (lf 12013649934) (lf 286727) (lf 286727)) (node (lf 8120639513) (lf 127556637229126) (lf 8120639513) (lf 8120639513)) (lf 108203214782563847118798886) (lf 3293515)) (node (node (lf 14429642899) (lf 1071977665580089436) (lf 14429642899) (lf 14429642899)) (node (lf 4362592317) (lf 7305793462074738245692) (lf 4362592317) (lf 4362592317)) (lf 70926084202577) (lf 9150341748868272947224)) (node (node (lf 4362313753) (lf 999920069864292360) (lf 4362313753) (lf 4362313753)) (lf 184725470445649) (lf 114852675792889672658419804) (lf 109962437984296)) (node (node (lf 1062952877763625100) (lf 8707854071681992327180) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 105785658228184424664121374) (lf 3178761) (lf 1008923977697722454))) (node (node (node (lf 1006706695) (lf 16577822828) (lf 1006706695) (lf 1006706695)) (node (lf 138001394393243) (lf 130857453863016) (lf 138001394393243) (lf 138001394393243)) (lf 66527500754985) (lf 3211615)) (node (node (lf 50029859676187) (lf 1044912086343319560) (lf 50029859676187) (lf 50029859676187)) (node (lf 178127595151426) (lf 8781695121958818873412) (lf 178127595151426) (lf 178127595151426)) (lf 2056419) (lf 109961364242456)) (node (node (lf 125906229436579) (lf 9395585036) (lf 125906229436579) (lf 125906229436579)) (lf 1761367) (lf 2089087) (lf 123158725492832)) (node (node (lf 1433773) (lf 8560027918612425900046) (lf 1433773) (lf 1433773)) (lf 6510321745) (lf 3277079) (lf 8265105231896812109908))) (node (node (node (lf 221195) (lf 936838887815667748) (lf 221195) (lf 221195)) (node (lf 106115557187741) (lf 1044925280483098660) (lf 106115557187741) (lf 106115557187741)) (lf 1117020816129196200) (lf 3309935)) (node (node (lf 33537051025421) (lf 13288128520) (lf 33537051025421) (lf 33537051025421)) (node (lf 127557309112518) (lf 9445732879214366670928) (lf 127557309112518) (lf 127557309112518)) (lf 16980549845) (lf 6641611578635998052380)) (node (node (lf 6912598055) (lf 7674584201973245181964) (lf 6912598055) (lf 6912598055)) (lf 8120967255) (lf 70927023808609) (lf 1144024268192858158)) (node (node (lf 1466515) (lf 114359544709146) (lf 1466515) (lf 1466515)) (lf 6913040483) (lf 3162411) (lf 135805658841139))) (node (node (node (lf 1712271) (lf 891820486345408580) (lf 1712271) (lf 1712271)) (node (lf 1564735) (lf 8781695104366632828964) (lf 1564735) (lf 1564735)) (lf 15906676909) (lf 3187075)) (node (node (lf 2080595983) (lf 103358119886856) (lf 2080595983) (lf 2080595983)) (lf 5436465223) (lf 1153058410315284712) (lf 9150593952646429409308)) (node (node (lf 12416524453) (lf 8781532961585907662860) (lf 12416524453) (lf 12416524453)) (lf 1810525) (lf 141304359002337) (lf 9298167921729048674362)) (node (node (lf 1515671) (lf 108864268189756) (lf 1515671) (lf 1515671)) (lf 128108474425509) (lf 3522881) (lf 846753699786547212)))) (node (node (node (node (lf 9518817198302440800262) (lf 12617932860) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 16711622837) (lf 120960238452816) (lf 16711622837) (lf 16711622837)) (lf 131407277777095) (lf 3260753)) (node (node (lf 1677910025) (lf 1153049056546455603) (lf 1677910025) (lf 1677910025)) (node (lf 12953575613) (lf 8191246189211708604484) (lf 12953575613) (lf 12953575613)) (lf 70926084153425) (lf 94568201453592)) (node (node (lf 1297089471254331416) (lf 1062971565098647560) (lf 1297089471254331416) (lf 1297089471254331416)) (lf 6107586579) (lf 141304224768189) (lf 8265096200508301541416)) (node (node (lf 61026049810447) (lf 8707863078881247084556) (lf 61026049810447) (lf 61026049810447)) (lf 140202699579551) (lf 3326217) (lf 123158725001312))) (node (node (node (lf 4764852231) (lf 846761396367941658) (lf 4764852231) (lf 4764852231)) (node (lf 1548349) (lf 891797393312661530) (lf 1548349) (lf 1548349)) (lf 66528037642281) (lf 3375461)) (node (node (lf 85232590957989897477251082) (lf 9529573384) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12027736546106338197510) (lf 8560226107782356140102) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1859763) (lf 8265096191712208519192)) (node (node (lf 125905424130181) (lf 120955675049996) (lf 125905424130181) (lf 125905424130181)) (lf 103367511432038389123694614) (lf 141304358887647) (lf 1035951071141085280)) (node (node (lf 1417385) (lf 7305793436785970806798) (lf 1417385) (lf 1417385)) (lf 6510321745) (lf 3359007) (lf 1008923971792142422))) (node (node (node (lf 17985282058) (lf 1071946878650048548) (lf 17985282058) (lf 17985282058)) (node (lf 139100906021037) (lf 7674737337554715590692) (lf 139100906021037) (lf 139100906021037)) (lf 8255283307) (lf 3539313)) (node (node (lf 6241624093) (lf 15570108424) (lf 6241624093) (lf 6241624093)) (node (lf 876635) (lf 8707863122861712195676) (lf 876635) (lf 876635)) (lf 991351) (lf 810733702350274588)) (node (node (lf 15503581351) (lf 8781388846397831544844) (lf 15503581351) (lf 15503581351)) (lf 6510256153) (lf 70927023611969) (lf 7896044232040197341236)) (node (node (lf 9002857885867424759972) (lf 140747824168986) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1876069) (lf 3359023) (lf 1466376))) (node (node (node (lf 10403111059) (lf 936857579513495603) (lf 10403111059) (lf 10403111059)) (node (lf 4228341807) (lf 936856480001851434) (lf 4228341807) (lf 4228341807)) (lf 62129856897071) (lf 3539325)) (node (node (lf 86441664369572064459407374) (lf 891816085010481160) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 6375989319) (lf 1153058410315186360) (lf 9298275991627431346204)) (node (node (lf 1044936279962468516) (lf 8191246158425383026700) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 12839366271999406669852) (lf 1157564759124410560) (lf 8412724209487914467392)) (node (node (lf 1564839) (lf 140750105870396) (lf 1564839) (lf 1564839)) (lf 134705812644037) (lf 3227973) (lf 1112497969007476748)))) (node (node (node (node (lf 1204359) (lf 13959618640) (lf 1204359) (lf 1204359)) (node (lf 16711622825) (lf 130855843250256) (lf 16711622825) (lf 16711622825)) (lf 131407143297191) (lf 3211609)) (node (node (lf 3825410057) (lf 738667307118723080) (lf 3825410057) (lf 3825410057)) (node (lf 17248559289) (lf 9445624786226239815748) (lf 17248559289) (lf 17248559289)) (lf 1007667) (lf 8264952076524132401176)) (node (node (lf 11208532131) (lf 7305550241306580729868) (lf 11208532131) (lf 11208532131)) (lf 5704933445) (lf 141304224653533) (lf 1008898683024703528)) (node (node (lf 11142328850567594819598) (lf 107761669537806) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 1843297) (lf 3260685) (lf 1117018065336205412))) (node (node (node (lf 13355901063) (lf 990876586591281178) (lf 13355901063) (lf 13355901063)) (node (lf 33539064504349) (lf 7674737332057157451802) (lf 33539064504349) (lf 33539064504349)) (lf 136904835915977) (lf 3457383)) (node (node (lf 86871888846994) (lf 990869989521211400) (lf 86871888846994) (lf 86871888846994)) (node (lf 117661167575174) (lf 8707854103567829532742) (lf 117661167575174) (lf 117661167575174)) (lf 8389599349) (lf 1008889886931681304)) (node (node (lf 8412526040113757855906) (lf 130851279847436) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 1108007568553951430) (lf 140203773386943) (lf 1144037462198173792)) (node (node (lf 1466419) (lf 8560172033800502018062) (lf 1466419) (lf 1466419)) (lf 1056865) (lf 3326241) (lf 1144037459111051360))) (node (node (node (lf 9961593097067773902854) (lf 120952453488682) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 139100905971885) (lf 8781541981979301953572) (lf 139100905971885) (lf 139100905971885)) (lf 1941613) (lf 3506547)) (node (node (lf 121508719730843) (lf 846761396367736840) (lf 121508719730843) (lf 121508719730843)) (node (lf 1941713) (lf 8781713156148537688168) (lf 1941713) (lf 1941713)) (lf 2040055) (lf 837755300114546716)) (node (node (lf 57727112241161) (lf 990868890009813004) (lf 57727112241161) (lf 57727112241161)) (lf 1549304248956272664) (lf 70926889525345) (lf 9297996781644673400884)) (node (node (lf 466983) (lf 120957285662756) (lf 466983) (lf 466983)) (lf 59930430971973) (lf 3359031) (lf 122057803939848))) (node (node (node (lf 5838659603) (lf 990906273405468723) (lf 5838659603) (lf 5838659603)) (node (lf 12953575583) (lf 1071965570347876394) (lf 12953575583) (lf 12953575583)) (lf 17047609574) (lf 1008889885857701912)) (node (node (lf 122606218043535) (lf 990899676335603720) (lf 122606218043535) (lf 122606218043535)) (lf 6375989263) (lf 16980598971) (lf 1144024267119116318)) (node (node (lf 90068884532267569981440010) (lf 8117504218126684389388) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 139103053717661) (lf 1157563659344150720) (lf 9371954901322555981888)) (node (node (lf 1515577) (lf 122058944790596) (lf 1515577) (lf 1515577)) (lf 9003074085041039229124) (lf 3162439) (lf 1044912086343639052)))) (node (node (node (node (lf 11074117765) (lf 14899634270) (lf 11074117765) (lf 11074117765)) (node (lf 33539064422427) (lf 140752253354076) (lf 33539064422427) (lf 33539064422427)) (lf 1908841) (lf 3244381)) (node (node (lf 12349284502) (lf 891789696731021320) (lf 12349284502) (lf 12349284502)) (node (lf 680003) (lf 8191345268403510935620) (lf 680003) (lf 680003)) (lf 2007267) (lf 954873082366558232)) (node (node (lf 10773348927599102173218) (lf 8559928838321111941132) (lf 10773348927599102173218) (lf 10773348927599102173218)) (lf 120960574963908) (lf 139104127525053) (lf 1008905284121002036)) (node (node (lf 16040583343) (lf 127552879132686) (lf 16040583343) (lf 16040583343)) (lf 6510338129) (lf 3211535) (lf 136352864600176))) (node (node (node (lf 145138219294726) (lf 1153006175592538138) (lf 145138219294726) (lf 145138219294726)) (node (lf 68723839311901) (lf 8560280126788628873242) (lf 68723839311901) (lf 68723839311901)) (lf 128108474212521) (lf 3309933)) (node (node (lf 1286173) (lf 11006148616) (lf 1286173) (lf 1286173)) (node (lf 128106595147973) (lf 8560280156475442823248) (lf 128106595147973) (lf 128106595147973)) (lf 16980582645) (lf 810742501396086812)) (node (node (lf 8412526040113757855876) (lf 8559982881516640485388) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 9076798001593970114710) (lf 9445881518900173848766) (lf 8265006131814288850990)) (node (node (lf 417811) (lf 8707854072781503954958) (lf 417811) (lf 417811)) (lf 123709958095056) (lf 3326245) (lf 1144050653250650224))) (node (node (node (lf 11745353871) (lf 891816085010481203) (lf 11745353871) (lf 11745353871)) (node (lf 9298023808194401697964) (lf 8707800041680603316260) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 1639371844329750628) (lf 3424633)) (node (node (lf 990895282651873420) (lf 1062934181702746120) (lf 990895282651873420) (lf 990895282651873420)) (lf 1613965) (lf 2039929) (lf 1008916278163537948)) (node (node (lf 10920940896786378440740) (lf 7674728317161321299980) (lf 10920940896786378440740) (lf 10920940896786378440740)) (lf 6376087635) (lf 70926621089857) (lf 9298167918430513791028)) (node (node (lf 93696104730989123072213014) (lf 15570108458) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 59930162274341) (lf 3309885) (lf 9395658764))) (node (node (node (lf 10671562903) (lf 1071971067906097203) (lf 10671562903) (lf 10671562903)) (node (lf 17114325179) (lf 1062970465587003434) (lf 17114325179) (lf 17114325179)) (lf 62129856946281) (lf 711652311524687896)) (node (node (lf 4362330141) (lf 1071964470836232200) (lf 4362330141) (lf 4362330141)) (lf 184724396580942) (lf 70926889492573) (lf 6862999535715749363752)) (node (node (lf 15906349229) (lf 8781587004781436207116) (lf 15906349229) (lf 15906349229)) (lf 52232909938719) (lf 3318163) (lf 9298276011418640646208)) (node (node (lf 4362543129) (lf 140750642741316) (lf 4362543129) (lf 4362543129)) (lf 9003074085041038983332) (lf 3342663) (lf 1071955127001006092))))) (node (node (node (node (node (lf 548871) (lf 12013748250) (lf 548871) (lf 548871)) (node (lf 12953526453) (lf 129755660517446) (lf 12953526453) (lf 12953526453)) (lf 108203214755541699262988326) (lf 3178833)) (node (node (lf 10671546503) (lf 1153042459476590643) (lf 10671546503) (lf 10671546503)) (node (lf 4362575929) (lf 8560181066288524214332) (lf 4362575929) (lf 4362575929)) (lf 70926084186217) (lf 109962706747416)) (node (node (lf 6510092317) (lf 1044956066809085960) (lf 6510092317) (lf 6510092317)) (lf 15101206729) (lf 114852675792889672658419772) (lf 1117002670025932840)) (node (node (lf 1433647) (lf 8781641047976964751372) (lf 1433647) (lf 1433647)) (lf 105785658228184424395685918) (lf 3211529) (lf 1117010368754810966))) (node (node (node (lf 1543577607) (lf 15972810803) (lf 1543577607) (lf 1543577607)) (node (lf 1126004373065261234) (lf 130857722298476) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 66528037642341) (lf 3277151)) (node (node (lf 50031738740763) (lf 1062926485121237000) (lf 50031738740763) (lf 50031738740763)) (node (lf 1026937276696404100) (lf 9445777908613570691140) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 2056403) (lf 1117002668952191000)) (node (node (lf 99517413531813) (lf 107761535320076) (lf 99517413531813) (lf 99517413531813)) (lf 5839151175) (lf 70927023726687) (lf 13423181936)) (node (node (lf 12953444521) (lf 8707601871202370748430) (lf 12953444521) (lf 12953444521)) (lf 8657838173) (lf 3162395) (lf 9150548947436481200212))) (node (node (node (lf 352267) (lf 999897534573559844) (lf 352267) (lf 352267)) (node (lf 103916399665325) (lf 1071946878649974820) (lf 103916399665325) (lf 103916399665325)) (lf 1117020815994978472) (lf 3375473)) (node (node (lf 51129237069837) (lf 13959299080) (lf 51129237069837) (lf 51129237069837)) (node (lf 127557309112516) (lf 8707908152260916215888) (lf 127557309112516) (lf 127557309112516)) (lf 16980549813) (lf 8264925057125391384604)) (node (node (lf 11745435815) (lf 8191093036038052151308) (lf 11745435815) (lf 11745435815)) (lf 6510272537) (lf 70927023808577) (lf 1008901981559586862)) (node (node (lf 103916265447589) (lf 120956614574106) (lf 103916265447589) (lf 103916265447589)) (lf 15504023779) (lf 3195179) (lf 140754065293363))) (node (node (node (lf 1712269) (lf 1112497972765573188) (lf 1712269) (lf 1712269)) (node (lf 4362592315) (lf 8781713118765142343716) (lf 4362592315) (lf 4362592315)) (lf 138554371768492) (lf 3219847)) (node (node (lf 6375596059) (lf 108856349114376) (lf 6375596059) (lf 6375596059)) (lf 6376005711) (lf 9445854497302812360888) (lf 9298167905236374257692)) (node (node (lf 15637749925) (lf 9445615748240659480588) (lf 15637749925) (lf 15637749925)) (lf 68725718605909) (lf 141304359002305) (lf 1008916280579457088)) (node (node (lf 1564851) (lf 114361826410556) (lf 1564851) (lf 1564851)) (lf 130307497681061) (lf 3547567) (lf 891789696731340812)))) (node (node (node (node (lf 1106053) (lf 13154803780) (lf 1106053) (lf 1106053)) (node (lf 12953526425) (lf 122059750096976) (lf 12953526425) (lf 12953526425)) (lf 131407277777063) (lf 3293521)) (node (node (lf 1677910025) (lf 639588113840177160) (lf 1677910025) (lf 1677910025)) (node (lf 17248559295) (lf 8560181070686570725444) (lf 17248559295) (lf 17248559295)) (lf 13577380161132323209296) (lf 6641611576436974796824)) (node (node (lf 1297089473536049176) (lf 78074720927756) (lf 1297089473536049176) (lf 1297089473536049176)) (lf 14430150867) (lf 139105067180221) (lf 9150539916047970631720)) (node (node (lf 11142112669538808283150) (lf 9445732841830971326476) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 123160269340830) (lf 3178765) (lf 1117015866312949856))) (node (node (node (lf 10134610055) (lf 891797393312735258) (lf 10134610055) (lf 10134610055)) (node (lf 35738222026805) (lf 7305793443383040573466) (lf 35738222026805) (lf 35738222026805)) (lf 13282196226605860044900) (lf 3359079)) (node (node (lf 85232590957988797898440714) (lf 693632409685573640) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 98531217821735768159698950) (lf 8707800060372300988486) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1728691) (lf 9150539907251877609496)) (node (node (lf 125906229502117) (lf 122055186694156) (lf 125906229502117) (lf 125906229502117)) (lf 122609976631495) (lf 141304358887615) (lf 123156845953120)) (node (node (lf 1581229) (lf 7674728318260832927758) (lf 1581229) (lf 1581229)) (lf 8657838173) (lf 3211553) (lf 9150593984532266614870))) (node (node (node (lf 147336437276682) (lf 103358119960618) (lf 147336437276682) (lf 147336437276682)) (node (lf 139100906021021) (lf 8117459195324550135844) (lf 139100906021021) (lf 139100906021021)) (lf 7315742763) (lf 3359091)) (node (node (lf 51131384569869) (lf 15838576648) (lf 51131384569869) (lf 51131384569869)) (node (lf 12175328519692063621130) (lf 9445732885811436437596) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 1040503) (lf 9150395794262824747036)) (node (node (lf 8486285992611741450374) (lf 846753699786473484) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 8120868889) (lf 70926889590897) (lf 8264979113515059462196)) (node (node (lf 1098981675520925874) (lf 107763145932836) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 59930162520133) (lf 3408175) (lf 2023432))) (node (node (node (lf 14161207443) (lf 936857586157355078) (lf 14161207443) (lf 14161207443)) (node (lf 4228243487) (lf 1071964470836232234) (lf 4228243487) (lf 4228243487)) (lf 110621361578709332567834702) (lf 3383707)) (node (node (lf 87421577519247) (lf 1071960072789655560) (lf 87421577519247) (lf 87421577519247)) (lf 7449731143) (lf 8389615707) (lf 837764099294576670)) (node (node (lf 10994520702000933650442) (lf 8560181039900245147660) (lf 10994520702000933650442) (lf 10994520702000933650442)) (lf 12839492374438441861148) (lf 9482770506747171569856) (lf 1008911877164236864)) (node (node (lf 1564823) (lf 108864805060676) (lf 1564823) (lf 1564823)) (lf 134705812644005) (lf 3260741) (lf 990868890009886732)))) (node (node (node (node (lf 1335431) (lf 16577593424) (lf 1335431) (lf 1335431)) (node (lf 16711622809) (lf 140751448047696) (lf 16711622809) (lf 16711622809)) (lf 9076870068535266394278) (lf 3227993)) (node (node (lf 12349284502) (lf 76968632614920) (lf 12349284502) (lf 12349284502)) (node (lf 1153027620231151800) (lf 8117504248913009967172) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 679987) (lf 900825488791437336)) (node (node (lf 15235063971) (lf 7674485122781442850828) (lf 15235063971) (lf 15235063971)) (lf 6241820741) (lf 141304224653501) (lf 9150593959243499175976)) (node (node (lf 11745419407) (lf 108861181181966) (lf 11745419407) (lf 11745419407)) (lf 6510338141) (lf 3293453) (lf 1144039663100477540))) (node (node (node (lf 13356032135) (lf 999883785980239898) (lf 13356032135) (lf 13356032135)) (node (lf 68723570860085) (lf 8117459189826991996954) (lf 68723570860085) (lf 68723570860085)) (lf 128108608430249) (lf 3309929)) (node (node (lf 102265185861787) (lf 1062927584632881160) (lf 102265185861787) (lf 102265185861787)) (node (lf 126457260597382) (lf 8560289158177139441734) (lf 126457260597382) (lf 126457260597382)) (lf 8121131109) (lf 9150593950447406153752)) (node (node (lf 8412490009117514285188) (lf 140746884644876) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1108007568553951382) (lf 9445881521099734106334) (lf 6862999539014284247086)) (node (node (lf 434227) (lf 8707745986390446866446) (lf 434227) (lf 434227)) (lf 8657838161) (lf 3195173) (lf 9298276029010826690656))) (node (node (node (lf 9961593105863866925062) (lf 127550328561706) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 139100905971869) (lf 9445624768634053771300) (lf 139100905971869) (lf 139100905971869)) (lf 68727060930667) (lf 3539315)) (node (node (lf 121508719730829) (lf 891797393312530440) (lf 121508719730829) (lf 121508719730829)) (lf 1712269) (lf 2089207) (lf 9150422815860589019164)) (node (node (lf 31338833158153) (lf 1044912086343565324) (lf 31338833158153) (lf 31338833158153)) (lf 1549304248956256280) (lf 70926889525313) (lf 8265006135112823734324)) (node (node (lf 516147) (lf 13153894442) (lf 516147) (lf 516147)) (lf 59930430971941) (lf 3408183) (lf 130849266098184))) (node (node (node (lf 5838725143) (lf 999913474472263760) (lf 5838725143) (lf 5838725143)) (node (lf 17114341567) (lf 1153030364848504874) (lf 17114341567) (lf 17114341567)) (lf 16040902830) (lf 1008901980485607470)) (node (node (lf 122608365592719) (lf 999906875724562440) (lf 122608365592719) (lf 122608365592719)) (lf 7449731087) (lf 17114816699) (lf 1008893185466564638)) (node (node (lf 12684992677) (lf 8191291194421656813580) (lf 12684992677) (lf 12684992677)) (lf 1135030266232471708) (lf 3162371) (lf 1116998268758130752)) (node (node (lf 4362543157) (lf 127556503011396) (lf 4362543157) (lf 4362543157)) (lf 9003074085041039229092) (lf 3211591) (lf 1044912087350706188)))) (node (node (node (node (lf 13221798021) (lf 15570722920) (lf 13221798021) (lf 13221798021)) (node (lf 67624059232299) (lf 127558247841886) (lf 67624059232299) (lf 67624059232299)) (lf 57731273498665) (lf 3277149)) (node (node (lf 12349284502) (lf 936825693675814920) (lf 12349284502) (lf 12349284502)) (node (lf 1613893) (lf 8560280149878373056580) (lf 1613893) (lf 1613893)) (lf 2007251) (lf 963880281621315608)) (node (node (lf 1315106070263537698) (lf 8707502790911056789516) (lf 1315106070263537698) (lf 1315106070263537698)) (lf 134155184283858) (lf 9445872513900345131228) (lf 864793394579767354)) (node (node (lf 16040452239) (lf 129751902421006) (lf 16040452239) (lf 16040452239)) (lf 8657838175) (lf 3260687) (lf 139651399532656))) (node (node (node (lf 145138219417609) (lf 90163376373796) (lf 145138219417609) (lf 145138219417609)) (node (lf 11658630518499585720348) (lf 8707854079378573721626) (lf 11658630518499585720348) (lf 11658630518499585720348)) (lf 1117020816129425576) (lf 3342701)) (node (node (lf 1946378253) (lf 344072) (lf 1946378253) (lf 1946378253)) (node (lf 128107132035271) (lf 8707854109065387671632) (lf 128107132035271) (lf 128107132035271)) (lf 16712114405) (lf 837764099160358940)) (node (node (lf 1368103) (lf 8707556834106585333772) (lf 1368103) (lf 1368103)) (lf 6510272597) (lf 9408965512754617893054) (lf 1008916279371497518)) (node (node (lf 1482931) (lf 8781641049076476379150) (lf 1482931) (lf 1482931)) (lf 1153045214564942032) (lf 3375401) (lf 16576307208))) (node (node (node (lf 95668115988614) (lf 990895278289027123) (lf 95668115988614) (lf 95668115988614)) (node (lf 9298023808194401632412) (lf 8781641061171104284708) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 1639378441600868458) (lf 3449251)) (node (node (lf 990895282651873420) (lf 882795691481792520) (lf 990895282651873420) (lf 990895282651873420)) (lf 1941725) (lf 113643749955258445950943288) (lf 1144024266984898588)) (node (node (lf 11342766245) (lf 8117450174931155845132) (lf 11342766245) (lf 11342766245)) (lf 8255168603) (lf 70926620958785) (lf 8265006138411358617658)) (node (node (lf 1515699) (lf 15838576682) (lf 1515699) (lf 1515699)) (lf 64328208785445) (lf 3350935) (lf 12013633548))) (node (node (node (lf 10268893319) (lf 999920069864292403) (lf 10268893319) (lf 10268893319)) (node (lf 17114325167) (lf 1071977664975962154) (lf 17114325167) (lf 17114325167)) (lf 70926084202605) (lf 900812294651707416)) (node (node (lf 4362330137) (lf 1153029265336860680) (lf 4362330137) (lf 4362330137)) (lf 184725470322766) (lf 70926889361469) (lf 1008916278968844328)) (node (node (lf 15906218125) (lf 9445669791436188024844) (lf 15906218125) (lf 15906218125)) (lf 52232641437727) (lf 3326211) (lf 9372062987713613070400)) (node (node (lf 8120705081) (lf 114362497499206) (lf 8120705081) (lf 8120705081)) (lf 1892455) (lf 3162443) (lf 1071933685114978316))))))
set_option maxRecDepth 524288 in
private def p16064 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xb41334653804a163c57580568ca3015c00281708c87010458e464185ca0bfa315c29916c518a60208b208af70a642bd44df89a22b5a266c3510d5505be023816e82e7011c0b9440789a2101a202c4d108090a8e14c82a282eb011c0ba42a185320a82152c29905490cb6269832c855f133426f42ad85360aba054c045015102be02280ae815b011405642ab85360ab2055c04501550166021805880ab010c02a426785360aaa0fbc26703ed013e020804e8bbf07045a741dd8cbe07722bfc5df0afd16f62ef85bc8b43177c2d045d78cce175a006c667001901ae315806a8c4719ac32846178cd619a22e6c66f0b9916b633785ac8bbb18a42ee40798c8601e2302c6590c2d17e632c85f88b4719942d145778cca15da301c6650c81180633286228933195c24c45ff8caa12622ecc65309310b3e30182ce8baf180416745a58c0a0b3a2d1c5ff059d07762ec81dc8af3175c0ee40798b4a01e2035c5a300d500362bc800c8aff15fc00645778aee0032578c2f100862bc2389c4d90e252c3626b8b0c89cb135427244ed89aa13b2357c4d50d5d14fe26c8b0e84570704115453d89ae14fa29cc4d70a7113ae26a84ea89cf135427344a389ae14f20e7c1bf039d106626c8418886f136421b441b89b2106a158c4db05610cd626d8334867b136c19e433789b60cda19dc4db0675105e25184168c4f190c3134b7f8bd6161a322c19702290fb6314864487c70f8c1f684b096fb067c23b457b87ba15ea5bdc03d0076080457a414f829e057230ac61508b916362ef858c8b3316642ef861105fd2de6281836e96ef024c1d4811095ef00ac5b6413d83ba126457b85d6826b05a40f94013827a004c09a4b758986148a2f3c0ef03e5176e0ee85e70bb52d462b88b510ae516a633385a896ab161c2c8c6670b21187e30f86430bdd17165aa85c496e714bc0d184788453070413d822896e316443338b6f8b0e2db6049803a875f0ebc1b746338cbe18ca5b5c0cf14192da618784b08ca3194424c4b6787fe10fa5b2c017026d2d8e1ea857a96c30ea41b64b5f812600fa5aec0e716b70e845acc093021918e631c86670c112c962cc85df0c222cf2583cb0707aa2c925abc07d15b52d5633285e88c27197c30942278382089a2dac5df0b692d4e296847896a312f42914b4f89ea089a5a6c5df0b31280e1738a02969714ac23c45b38c8616ca30dc6670c350ce626d833896932c540994b478a5a0ee41c843b187620c125a2c2cb167d2d0e26d84d70725105e0f484ad082d169e20684768097012c2c785910cca199c2d385870156000c01e45ab8c8616aa5a0c6a906a21e8259fc04d159f2b9422f4ac5874a26022b5c40d057a0ada1d3c52d0ad50e7e1cf83a7073a0e9456743a7873e2b041cb8ac4873f0e7c1d883a715752b5e0a18ad6967b0eb4182463d8c5218f2153c01f054d2cee109809e8e23135c13e87108a77135c29d4b39837e082c0e7459b8076166c3328584966f009402685910cce161c01d4b3585320bf41518b338bd61822598c04d165f0bf4596c5990bbe1842274c4d509d12cae0268593007a162632c85889653199c31c4b2789aa085427345eb8cce17aa592c61505492c8e574858e96430a6458ecb1d00952c7e14c804d163b0a8c58dc5990bbe17ca336c6230cca181a2f2c5e50bce19b258cc0c713851c3e26a82150e1d2c5e13f847695eb05740ee8af50b7d14de26b84f30a6d192e0df8251040e131c0e745c38c96170a49cc955018624e22f1c5e30cbb197c32e4b15837e081c0e74b13821a164433385ae8b0316042f24b11947a02fc4c147b5878e0fd231ac64b0c69193e26a84c1041a139a2c1c5830c9e1262389c3c708311c4627b853a8bab160c2ea81dc8b83178c32f85c08e1f12f4273470d881e07ca317c0bf018624b20e6c1bf039907460df81d0829f18bc33785be822b04540a741cb837e072a359c4c50a45127626c814b0792105a1fec49b094e0c7a1fcc3f9093a0ff2050c3171335026605081e5013119c63ba87b50aba1ee231dc1e103da05b231bc295051e07ca2bec57d0c6d185631d85ed8cb217b2276c21109d914a62f586670c290c8e0ca81dd0ba2197c2ec431d863a127c191431b8936129c18d4271899e09c429481950ce2174e32585d28103084c040809e8d6307140418ade8d5f0854275433f8d621abc359833f0d6d1c2e38587130e2e0cfc387470b8e161c441a0870c8e170d141a5870a8d631aac35883410d591aae1a2834b0d552c3e0a683c7082d139625f84e4961b02241c68281066e129c29d4171808e05c2585c6650b892c2614c83d5054915ee02685930af617b41524b0787aa1172582c207052d2c0e321861e96030a641ee82a495ff056401e45cb8afa172a57ec299054a047c57dc5f10b7718a42dd45c78cce171a573cae70b8d2b8e571804d8082013257cc02b0079015e021805695ef19ac32845f58cca17d22dbc5b70cce161a57ac66f0ba92bce2e286650b1d2bc6016805695c30a042798ae095df011c02b82cb02e12bb62c78aeb8cca166a574c6650b4d2b9e333859c95cb18f4314859695c7046c2c985b98cb216e2570c4d70716159429d4adf89b205240f94add824604b400d4adb841e027a21bc149082d0ac60a484370562106256cc16b02c607ca0fbc1f7045e0a2a56bc3c50809) (q (ReplayFast.packedGroup 6 0xbac01282ff17ca00f260fc64117ca2be25edc26906452e160158af9170a10025e7c5cb02e52d3e2298b4e959f0fcc1f384b0880f140c2248ace878b0f142034ba38c12181c30585eb0bea16245ed82a48f5f0ba424083008cab0bc432a466f8766024c3d745fd85d20bfa25cc4b9161116960168aeb0bea2e8c02b40af808a113c10e82cf0b4a16ac2e580af001230422fdc66f005a2f3c2fe426780560ca42fd826681570d6c06180aa96f303341cd835916f1305e064804e8cab17d4575802d0caa01541928c16978300945cd482780560aaa15dc2cb08b9018e4138a1505a6209c50a8a1b0576282417889a100c6234449a80cb1781187e151861f06d50b5e1f584668577286c61082d7126a209c50a8c23183e209c50a82bb13f6309618b8b1e85af209c16b8a1497170dbc5c5862098470b444fd4c21904e2854168831c983f0c5c468809901261a72188c07106212f4e030893496472c8c027482797a6209c49a4c1d95b207cc60dc29103652fc628b846697a70bac03089a0904f209c4684baf97a605ca414c3890d41209e02685950b66164c2c485970b960b9450482eb134200cc41388290766024c5b6803f000a009c01489e102e30b2c0b88173030e09b402f832301c607ec0874035806a2eba5d6c0f301752d3e293846e9383123418249a781320cfa4c8c0bf009d252601982b483c307bc0f0809e8f5f009417587ab97e200ea09cc00f02711c6e05c8bad01691c1e172870387660bf228dc2eb05f90fd628e851b07e91b0636089a3134a0f544d346c18d820f641ee89c08d8326dc1eb89b48d7f0cdc19f42358d7e08d435e822f0d8108d635f8231046a1c6a211c4230e0e108438147a785ce0e7417e471f866e0ae235fc6bf0e3208e438f407f969e00ea03dc07f00f6006a3d2c2eb00ad1e1e175859b804a166c02b46a7810a006a0e8c4cb03a11a7e4a483dd13210d1e34f83470d420d14353434786920d1c3c7469f8f0a1a7c1a887868f370bac02c4303873a0b9c181479585d60bfa25ccb3305fd07e625c81f88f2719743244423885a108c3cd44cd89b2135c23a434f804a00f21a1c035056d0cfe19f834f099a0d1c1a187aa899b1e9c1a687ae869f0d3c26683490f491c0638087950f2610ac3ce4795885210b43ca47018e0a1c1c21387009833112417485a2982f038c1c74c1586b20b9c2eb4bcd808e2f32609c02d05552b3e567804e86db0a8c30f836c9823113c0b94c0f8056099a59ac3a5062e2cd2606c217013d302e007801702751abe2b98571097a1aba572c3d715c9302612b8b38845302c41144c0785d60bfc2d08056980b13cc29d45878b2616442f68b010b0e0a92601c2e909060bfa5dac52d08f518c60158401090617e62fc86408bef18c420245878056161c2fb803b007a0aac1008bb49803168417e4bff87662fc45b64bfd97f22fee596863e97f3032c0274bf78b122bda5fac2e517e70ecc57b8bf197ca0bf25f7c4d5087d2fb6020811317252fae026859117d6182417e4beb8056163c2c985f50b1200ec1a3826697d30eb407282eb17ce0bf22d0c5a10c212f9e3038aeb0cd518fe1d682fc8b7b122422783d708ba046c2de863e85f7181c17d4be58b1a18425edcbdb05552f8e0ac8ae28237044c08d45f98bf2182a5f0cb2d009d2b9622e8ae500992f7e596804c97bb0d6c2eb4bdb883e2be22e2c5c516012bee57d82a497b317ac151412f899204ba2dbc1590b6d2f5e15285f10be616ec2c6811b163b001401e45b186b616be049810d0b5e16c42d48589163a02aa2dbc3d7175616dc08d4bd595f6046a5e9c26d06452f4622785a296c300b417880548c3b2d8430e85ed05452f3e2d080e8825f04bc0e64bcd889e175a5e5c44f02e107e60fc82ae979306345784bc78b8a0a9258ec00300752b9e0c68b1d15ce2bc25b0c31716c114a6044833a86a70a8c2948352978b09e41134bc381ea03dc0f9413d827a05ca5e0cbbf15ed2c8657b802b05da0ca45904bbf970e161a5dec0e300bd2eee073836101552ee6017803103e510061778400976f03c42f34bb58286053c26f4bb3804a2dc22cfc35b01ca167c0554ba985362ea209cc01702712ec629683c2975f00dc0f940e985ea03a402a4bad84f6089a576caed00a911b6224846d08b92eae0ac8af89637082c04f4aef81261aaa111cb1b009d08860898aee827b0884111813c89d313042744ba9862e190a5d3c3d9174b013458dcb1b05492e8e155818707fe11da58ec45302262c725d0c5930b122be25cfc1510079102e08b840b079513a610684e8826f006409b4b9d800a2b8a5cdc15917122dfc01e4b9984f2177a5aacb5500992e5e28884b08ca3165c2c785cb15d619425c9c57717252e565858b938b1e013a5c8c3ff05552bb6576804e971f199c1658170971b132c59c439786b20e5a5c5cb4d009d2e261ec82a48bf70e0c31385fa970f16440274b858bea16125c1c5cb02e1021e04180870035167e2d5859f00a92e06089817096c710341594397872e0db25a7cb7f05492c862c285f504cd19a608b86688c63188c3184b1d831a05c2587c033030e017a56bc3170545100620082aa8d57009401d466f86521952335c02500a919a61f284090795199e01280568ccb00cc02f465f89ee09f411346598006015232bc40d056d15ae019856a8cab) (ReplayFast.packedGroup 6 0x2df4082806502ca1ac4154811d15ba119a082c0650166047c08285fb0f7e074c36583cd0cca2bf411487d310f2056442241d3816604143df85fb023e019410981b305260b7c0e942138166047c082806500b613d43df85fb0426119c1e6883901de03cc14f8151036210dc0ed84c907f612ac38f822995fa1f4c43c8b8510d9084e3df851d0a2e074e12f86ce820b047c14c8041020a1b64082811f08f22df423480b30f96074c0ec81d7037206dc14f805b0502084c0d98229078e0fec24d84c3097e132411387530e6e1d443aa86fd182606542e98660845306e40db8467045230d438c4213836205240b6820904260424233832d879a0b7c415822282130a040dc81b70bbe2b843a5869302121d3a082c11f0532010416f843b05be047c23c84cd16fa01940598281020a06cc14882930552047429d84670936129425142a981c606d407980f5185e1b42082c11f08f20a045be80b3036205240b681e50412041407d811d03b709740588262823b145c60241058f9611a40eb81d90166019408f8b7d029204140ca85d10c2605b410480e305be11e424b81db037206dc1bc80f3071a0474368874d05520cb2082c16d042608240d881b9036e1ce439b868f023a041405886c4823f019405981b90376061c0cf85fb0f7e1b2c1e68c5f08a631d40ba8c5d0b9221242dc811e8d97119c28e85170d92013c2cb85910b9618243658c0305d231cc61688808f7f1f5c445885b17c62132366c4d917dd14863df87c30f8a1f043e38485183d02ce05980650d9a0fac23384fb0a421cd616f873484eb01740d9820704e91cd60dc81b7172a20ac02785970b96177439a824110c114861f5846702ce004c263819f05be11e40d984f30ace1482366c0b30d9a17ee40c80c9009a17ec2cb884d18c620fa40cc1b903762184427845318cd09f607181bd03722e54415804f0b2e163c2c885cb15d21824054827d0e6b0ba45fe8c6910a91b3605982990082067c36686d980be00540118b93017a02fc06480b510591b365be840f081a067c23c84cd00ca0b7c14080e3036a06e40db86d101e603bc0f98ad9036618dc10387110e311af60098251036510f62068b7c81671af405982df0532010421dc6c91726008c02f40b385be016c05986bd00ca1b3428b829308ce06cc21e843b02c610dc2b682b709ae1b62366c0e3037a06e412f804f0b2e163c2c885cb15d21824054827d0d9a1b2a13ec87d110620ec0798c4f1111097e05e8afb019603cc4418875110e21fc12f83bf076e149c39a40b38d7a06d414c804116fa133423c840d081e0b7c36c805f002a008c0178b93183a02f457d827d01651b6603281b501c60a0436880ef18391b460de81b915f6013c2c7859115d218240548835106230e441746bd80ca061c0cf86bc8b83074c0ec81d703721b5436c86bb0da205742a585c105151b3e02786cd0b2e172c36546bd85be1af4364804f0b2e172c36586cd0a2e30cc23346cd85d2013c2c8860905fe18fc24288868d9731a442846c98196206235ec1b90376216c4418af317f113d60de81b9017e013c2c78ae9177a02a2114c1b708ce0b7c27a8c3500be20ac11486bc823b05440d8816d0412085412783cd0239093e0db846705be145c1278afb0d961b3436786c9084e1574446482b8192032c42f411d823a20ac05f822295f7032c05f8834823b06ec0db811c8d9b093c12486cc823b2bec08e4b9590a221f443a8c6901962e5263ac1b9037621445e3cbc702e931ce2418485111931c60dc81bb10b60134579caf302dd200e3e5880298df0a945998c4e95fb06ec0db8c5d15fa212262fcc6f10b517ee02785970bba06e40db8c5f04820f342cfc4fb08cd14de061859e84bf14dc12f426785da099a178c2f10bf52d3e1798b4e98730b9431f4c138a9e30e2035c1bd00d5137e1788c12883f107c26f46158c2a0a9261ac2511869074610581d09813131c6044c6f90ae31744284c6d88a605ca635c1cf002531a62298c5a98cf01345798172907320c462e883898cb2ccc1524bcf8b2e114c5e74c6388a6172c62d4c5f98be013262dc1b9037605ca3e5cc5b0f95318630483b30a35317e2cb85bb023d31761528b331805316e14c8043037a06ec01285770b1e013262cc359070519b63368384972706f40dd8b92962f2c5c23a4437878e10cc21b4c5785d62cd225cc489097131561f882a6823f06ec0db811e8aff0bac14c8043037a06ec01282ff0afe1842413c2e5104d314e5968bf898a30ba43814b7b80e62dea627c2e707320bf2626c32506a9312e0118b6c98930d641b74be382260f645f14c2b9856164a623c2c905f93116174848105fd2fae1728bea98870a6c1ac82ed0b4516f60ac85bc97f72fec0274c4182b230825f3c2eb17ce18fa5eacbd5054930fe175863e960f0a645834c3d891219025ccc24d1731128e1fd82db07ed097e251871104ee097a284c4f10a11141e25d84f108b2141a61dc4b70856080c1574c39896a10b41574c378282057261ac207039b131c0e6427984f211e2619c3cd044513062608c3284eb09d414b4b8f8b1e2bac2cb85cb171d30ce10684ea8b4b0bc42d246398c72117a618c4110229012e020804a985f10540f94c2d875a0c02615c58916bd30a610581ca984f0c9415c4401805a10025b2c00f16c9308e17788269843))) (q (q (ReplayFast.packedGroup 6 0x10dc019857b0ea2067c206805f0bf611ec0448281071a2c3407d8337095e2b645d2804d079a164421f860909c61e9c08a88e281eb1f1c02685930b121cd407b819f07721f1c5d283cd083a1cdc02686c90e6a164430487390f4e15ec07a816701ee067c25181670d9a0a7c16084470ba620440b845d382ee004c0d9829309d10ee6625805e82e3137402685910c121e9c07183b9009a16542d985930c0a16242cb85cb00a2024c1d98b6d16be0d54598810d000a008c013802909a6032442e8170877329dc53984e3178503de026841d0e6e1b244398871009a16542d985930b12165c2e5805101260ecc5b68b5f166200140118027005205c453a40f5809a164c2f68a5514a21f1452b852d08f6103c07a8b470ba503d6420884301ee03d40f9863709c60ee42e944a38062128a40cc0c510051cd65d283cd0f8e0a7c21b80330e6a059c40c8c310cca20ac20685fb08f610fc0448281071a2c342718337095e07ca415c3b300c62cc240cc04d0b2616242cb85cb0e6e061c35d819f13c11cd602685910c121e9c3e38033086e16542d985930c0a1cdc5d283cd0af60a7c3e286650e6a10342fd847b064a0224140838d108e024c1d98ad906aa137421f473581c6298c079809307661cd451547c5809a164c2c485970b96061c0cf86bb0f89200e10e8c11001202a23ebc29303651f4e0498b368f970d3459847c7809201a2329c2eb0ca6013202dc17700b51f162bd8a46868710345b1834308ea2c5c19b84a70a751f0e0bb81b28f832e3c0264795894e147a3a6c03506660ae2367c4890f29199e224847d08b518a626b847a8317061c36741898c52232201dc66700aa00ec0c4818b16f51116206844506861d3456c47bf8892120422e47558af622f23a9c2f7031a1946328804c8ea31cdc46845df8bbe197c2b84629862e033c3144407819e101a32bc0a1163d11162068657088a0d0c01b84e303e61d360ce852f08f5161e17685868e970284151409d83c602721d7c4fd075d134626784d108dd1ce624583b08e6f120405946bb8d762db21c1c3a107051cd605f810c8e330e6c624470f85ce288237ec2e7073a2cc236cc3b305ca2cc236bc1870a7117fe2e1815c847f283c11f89c480d701ac2ff46d58af6274a368cbb70cc91b2e05f8b230d951b3e4ec853913a51146228835f0b451b2e05f8bba88e30ba423846c985ca161a362c5eb16011af62448b068d7700145e5423f85e608fa239c473087d11c622484708a43120429046b185d22cd22e0c32507250bee1d285c109020ba417d4693808e2f42347cbcd12ad18765e688968c2b2bdc4ff441f88920bbc2eb414f883e050c048814e8c27061c23d45fb856a0ae420682c68bcf105415c42298182087411441cf862e0e940e745dd85ca2cd22e9cad7149d166604985988b9f008c5de45c1808a17022e4c40d057117162e285388b830d6c60c45b987ba2f522ccc31706a50ee629683b90ae514861ee85208397049c104825303950e0e19483828a73113c5c0452188921852282c31706b6030c30e44f581c62c3a273c0190265131e07b84c383461992252c1a301ee017a08acbb700ba045209ac1610269128e20781148707039c1b08382847f011411f449d817e032c4e34137802204da24bc023173e2d9224ac35b018e0dba249c0f30877017c00a80ba886f136426d803305710fee06288ba872f031410e8bcf009d0cb617282e712010aa628e846685132f7c17f427d87b2044c5ea427581960e5a12fc2ef181d096e0158ba2849f067c5a9424998ca1e9a120c2e7047f0d842d1405b82ca016a114c36101ce02b2109cc4706dd07660df81c104c1075e0e281c10171018e174806283a701340b7c5910c121c0a007c2df009a165c3e5800f184a05ba0dbc0f3034a017a0b7c5dd0b9612540ec81d7092606e40dd81b708aa217c0648855048208fc634816f0512065428286170b9d003e0be800e839f0a8c0dacb330609047e1738b34801f003c4014109898e073a082c2c7056d02ce02682e90b31016e0e38012801f041403280b30212016c08f81b5079a0fcc0e98213030e06cc02f800f002e2d22109cc5f037206ec6388453178d074e08f805b053201040d486d8836b047c084806508ce13ec39a411f823e074c116805b0212041408c80b30372119c00981b50a1e147428b825704920944327819b0d921b5436b86bb0a7210b42e041d380b6041414c8041035206c40da812b00be008c5c980bd04c6147436441b585320104233851d0875016e084806500b60b7c13e405b80b6047e1e682df0d92088a02dc05d020a119c35e84670a2e147402e80b30212019402d84f5020a05940af81b10e1e047c14080f101ee20ec418883d106e0efc1db85270ce1047e23385170e1e054428e81b50092047c09082b9093a2b7c358801b01de04a412780db04b5048626d808903e5047e07181b50da214842f34109853201040cf810900be008c5c982df0d9104260cf8479020a047c08481b3065a119c009856704e904260cf84790502016c5be81b502ca06c456f86b100fa2b742338109024204a400d411f833e11e414084cd16fa019405982df023e06cc1488293055214ec1df811d094e126c23384e7079a074c0778afb0445074e0da829f03e61054161833d012e0d1a08fc2df033e11e4140805b099a) (ReplayFast.packedGroup 6 0x1862050c20304be06dc12f80a505d20284151c4b9126102960528203918603d444840a584be003c05289ef014224a2052c0a5036f1cdc49340a589020ba422480a10a420bfc30485eb054a0f6c1e7892302ce1f7417482ff0c1217ac15283cd0c1e0fb426882a30c2216d430586050b12181c14c8033083a0ecc0498b6d062a00fc0008029004e168c17780bd040624bc0db8921014a0d8c08785d903f617fa0dbc1b701e604dc05a42038b46134422885d90c6a170c1e2815d08de080c1bd835485df044408681fb04d62bd212fc25f113e03d447941c983920fbc009425f925602844f840b3817e28ca007c061001e02cc495421f8c9606ca09ec0f300bd02ce0078303118d003e007839680eb03cc1c7400f801e01d446684830165003e09e80f5001e0bbc03a862b119e23240bc82d70a2a140c469413d827a087c44886311261087e09e8891027a003c185841d02320a6c49987dd0fc2249422484810c82011c3048607083e2ca42fa882704be100c193821e86170b6c493421f89021efc22f84ef0976160c31683e0827b01d446182db0e6e233a007c21f027a0a7c007830b072f2fd4448430b85de074a10fc9d300ea22f209ec13d00ea087a154c1a900bd087e09e8303125504f6463813d11220bbc142816e827b224410f88c7061604f415482ef0512120c466413d85de04f40b7c16f009d0c2e44888cf05de120414442a982fa0fa4154425d822614e46088187043210ea10fc9cf1186003c5f5892680eb0bbc5f9400f80c227c4007892b0536108c2e9406b81e602d2007c9f108da231c509800f02fa147401585fb16dd003e4ec892b13ce044c015829b04ba003c5f68c17072e088c321830b0b2e163c1ef83d3102a172c2fa86bb04be087c03a806a801300240ba446d8d8201944e988c707ba2c044ec85f10bd2171431e85f508da308a360c06513e111ae1ac826686072d5457b424186c2039c05f804105e61b2c027800b0b1e164430082410c120e1423583028d77044c636436786ce0a8232cc825104607ca32bc2a30ca70c5c49644478196111a20bc4af082e1c7a322c0bf139517ee2f585fa8c57314c61c461587120cda211c0cb14190b36211879d0f32109438240ad815202b400482cd02e5184e0b2815f03e502ae07286590155091612280ba8bf70a941e684668ba7167c32143b9875a032c5fc83b9044511562c382d508aa2c7c2c382df0b3f0c5c50644558b0e167c16f845518ae23222cfc58705be195a2c3c0f5119e1f4c07a899e8af70ba40e94503876e2cc224bc4530ea5115658f8b3705d61f2a223c0bf147d06d60da82a48427167c10943b9879a16542c884671606182427d821285830ffc30942bf84ee11e212ec0c913cd063e0cc818e847f01342c88c60845708ac12e418f833a07ca0c4cc53187d03d631580f4827b032446040f581ea019409e80a1119904f609e80a101ea08fc5d288ad009a163c57585f5050a063c0c488c0831f0f340b381770026063c361872704ae1164394418f82ce0afc0c788c5030e137c2e98b66850b032c464423f85a603d20c7c2bf115a2bc4462413d81421d5208ac1590235028607a806501ea2c7c0498b3705a60282080c5f30b1a2db207bcb71009d03d631580f701ea284207bc0f501ee18ac46640f781ea15ec39b862b009a165c2c785930b2a164436485cb15d216242d98b030c1203dc08087c70e721e9c0c7823f02ee04f4071828501c605dc42c8857022a29a209ec66515722adc5438b47019204f4559423f809a164430487a701ee164c2c4858f15d2165c2e587370c561b245d283cd092e017c071823f13ba0a164f48a1f103203cc4e4423f80b6207c4108a05143e065e0b88bc2831f1cdc3158a2482e300cc0af84150c8904f61d685030425040607a804d0b2616242cb85cb0c561cdc0c38653133a067c35d8a8081ef01342c886090e6e18ac3648ba5079e0f6c2bd8455053e2994425884914a61e9c5308a45089e03dc08086c10cca038c079813d1451040602685910c12163c57582eb166e19ac080851a81ef15ec0c3819f0ca6269207ac0f5118e1f1c0b880f501ee063c332804d0b26162430a418f830e01342c985890b2e172c35d89d881ef059c0268ba5079a10740c78197047e279c071804d0b2a16cc2c985890b2e172c142844f18b615ec07b8877022908fe0b385930b12165c1f6858f083a0a640bb805b13b21f5c24b8013037e283c50b823f0b0e28544ff840d0ba610fa11fc817141e113c11f847f176e2d3c1ff8644832f038c5d283cd0532061c0cb8446850b03dc53c4197833e065c026858f02ee016c4ec8013089e06fc50a8817176e08fa0c7cba5079a01342c9858901e6038c028841d0bf60b044f380c9009a16542d985930b12165c2e5857b01262db45af83b90216001401481fb050a05742df85cd032a063c634839710660452160c16702ee0b0424b8c310c2917ee5d283cd02ce038c20e8187032e0b04223c9e7077301342ca85b30b2616242cb85cb0af62db40028bcb10a2214c08a42c182ee016c00981bf102e2f0a0b8c0f50da904f605f804d0b2a16cc2c985890b2e172c58f809316da2d7c18a810b000a009c01481fb02790456064809316da2d7c0858027005207ec1428af481ef03245ad40f581ea03dc0e982e5118903de07a87c7053e)) (q (ReplayFast.packedGroup 6 0x8c4215843881631cac03e875b01021e843c880f904aa2e3405840f98e561e8403e875b00f6196c30b87690f22157c3d1856f096a27b412382530ec61b7c1b4850881032d043c8407b8f220c7c3b487910abe0d2c3c1820b03a202043848c3b0f2e0494098807a81030d14040878881630d2c3c1407d8f421e443b4855f00fa0d143c483510d5202c4040870881631e840e1879e80fb1da43c8807d020e1b7a03ec6630b021e841a886a90472157c0ff844502060a2c0fb87450dea09943b1807d0162017407c4239847208ec36f87a306961e0c1a28375098a0c3a093c255024d0c7e1a886a8861f0c7c1878788888b09a41454439986e1d8c5cc8744886300d415c442d9772017a190c4a709360ff416c8320829b11d40a68478884b0bac598441f889e2cfa20bc7b10f66154c3b742b389b613641594413809a164c2c483d702b22c7457142b7865e0ae204dc037082a0ada03dc07b013510465aa8baa880f0eac4e04405858e25221f7c3bd16a60f0a1a4c03f069210c20ebc5631809022e04586a682ff0fbc40783e105aa05fc1f0806703ad100e0b3801287ef16942c741c1838207145d643ef80160b4440943e982261f021f3caeb0c0e313a082c03302090e6e1cd8c5887c3002c40943df830e1e9219ec38d0502022429d84a706790f4e13780730ba90dbe05f8a4086db0dbc372836d0dc50dbe1b786ed0aaa1ba21b7c55b06dd097e12f896a816702cc4af43cb84ee14ea1e4c49d125a0f16061892085130bac14443b996220ee4065893c8773030c5884381943a031c49b437b806e179a1b7c5510dd50db62a786ed0ab61b9a1b3c0f513d508262408ad0824f049c10442af896e109c157401f862e007c59a43638b52171c40143558eba08bc3b942f385e60aba193c48f0c9218cc32e840509220aba055c2eb01550c560618b5c84cf00ac133430b8346017a179c793091d0bbe2ab82330516179428342098412073216bc1bf041207ca0b0c1610945045e1f38116839305a40e442a982f20b5a153cbb317f103a6589804e800f0bd40218aeb0b46001c0744117822e104c1e5428985fe2f943554275857a1112133c2e50f5509061ea844905322ca42f585d706ce199a11fc5250701080e58c89f283f3194c49341e98d3e0f541ec894a83cf09d43108b4d17f1040656b80250201077e0c5866483b3024c04c86a08297052c1e48418838710b40fc41a5834a070c3b8854b0f71070e2a485610efd06962ae855b0a861dd204ec1f10139060e2fc882681af122457282cb0511025e0bc816707d6004a010c02100ad007e164836c8017007c04b800b1009034e2448288801708fc06b82eb0016034c01287cc81a72bac0e081c501a60152005c00b100d035e06b8607187e206a0bfc1e903ce077c0f5865881af1f7c06b800b82fe002a055c0ab0c0e30fa005c82310361f3417580e50cd62bac303859d0c36009402183ad01860d6c29b8c2d06de002c22b85d682ff0b843ef4097803e025c0b6c2f900d102ae5758ae90155039e0c684530ca1025e405801f02fe1f3407380971036035e0c18806812f079c0f580a301f2039c0e088051036039406b80971019039e073880717d22012073c1c1038a20145f380d381c602ea04bc21d0ddd008657586070c7d007e06980210f9a0b6c0e181c501ce00cc00d809303d6077c04b801f095a12840f481a509d605b41fb81d9101205643428681084e1a0a0ecc81f034b20740f581df01ce025c15e83b30126080c33281a50d0d039e4088bf50f99008603080d3004220445fa87d501ce1f22010c1d90fbe203c0e181c50066006c01080f5104605e41dc881a83b3203c16f882303af03d43ef40e785f207643e8824f05ca140c3ed40d381a601840eb81e703d60de407d880704ce1f2412080bf06c2039c1d182e7033e11e42928385170e1892133c36101ce0e8c07b87f1054e099c3f442a786f20be425481e7095e07ac0198665033e06940d5853d0ffa02843fc82a71002145419b841708ce15b421c8948854f149c24286fa81ef1b2c05f800301ed09061d187d904821f220ecc7d9001e1f42069c0d31036075e62786090b222fe403087de81a7075c05e80d307460b9c3ef8b2f009d060e06981d681af035c28e818303b1097e05f8a36800300040038c188337163c5fc415f806610dc0af816517860aa20c5c0e316b103f60d28664814b2d6c54c40a18142029400787371251028605080a50e6e2242050c033014a120417480a104be026439b83b301260bf430585890c0a00fc35282bd1262066c0c582d90c5e03f4079892084bf0294050844901320ecc3d786090e6e24bc04982d9077a24b433986751829080e414894883370ffc2128c4d057103f633281ab0cfa03f434d418b89021ebc30786110b6a0fb408684f508e102960508449014a24ac4638a1108fa2b944e9809901260b64506840713ce05dc34640a5918e028400789ff1256205c40982bd0066252415b8411014a0ccc197809305b2108c506804f0752165c2ca85cb0b66043407186650552066c0d2818b03e60fc40e4831f054d029600789ff00660af415b83ff12920c9450782f305b2108c506804f07360d64052858f0b2a285c3008b0307022de438c852513ce13ec14983bd0ae106de26484b0814b0d64179844908fe149c1d7846f0c06) (ReplayFast.packedGroup 6 0x1cc4b0814b12c6169c0c38020829700946208aff091a16144b38aeb07be2d4a039c02505d601cc4b185a7030e0f9c02b4145828a096c5004145853a0b9413e814b184a067c23c820116fa002c12d82f1081e0eb45fc859516060b6c546824f0a6a2a540a781dd06022a140a284ff092a28ba180c17d18350bc612d82db151d052e13e82f1033e096c0ac82db06022e6c5f1814b004604f45394301951a093c54a804d165a0a5a178c25b1189050e1ac839905ce067c0398023189e017c0a1860685cb096c49482e505b6115454542e584b624a422a825b12520b6c0c489ac855b0b9c598407380e62bfa14ec25b125109f61738bfc84270f34109414b87b209f41118a71018e28b2043c47708f2052c297808715bd0a6e04381f2823b04742334145833e03cc0a2428d85da00ac5c88b7c828b051423c425b85be096a0a1c60100bb038c02e81430709096e016825b14190516070814484b70a3412d802d08460fdc027428d805a0b8c495425b85b6096c01689f108462ea2144c73f0e86157c39d42678aca301212ec505127d096e12d802d121e019c4cc425b805a0194030892a83db07b43898b1684131224104402d97ea00b211fc00f11a108e63d3890c845303d4467421f8196032454441cd8196286a067c0cf13c5072e0cf816102ce1f0c148828d040207720dec8a3112e08a4449416b83022fc2016c6d90059053e0b1816b03b9050e292847882332cd448c40c3864a08fa016c89105c200b413382dd005a050c1718118805b0b7402482e5005a030c25c80611329030e61e86070bea10042d280c2828b197c05b414385c627e208cc2e5009200b431f825b119d011e1ea829c807b0a0423c402d807a00b40a1804705f201440344047807a00b40a18931028a0b9431f803d005a050c487803d005a050c0a281bd02320fc430385f50c120b9414d8167033e2df41ff8827112e011c2278c150602228c44980f30926017c00a802316ca02d415682390b81046630585890c0e17d43048119112217ac1d68469029e249a0dec03d005a050c48786070bea00f40168143037a229c0e68826828b00f4016892d02870c3c0e5830f05ba018461c811908d20eb430486070c1617ac2fa8589115a053c4ca402d82860974016890f043e24d41d687af0c0e2bac0a2421f930e087c4aa402d85ba0a2417883ad01861ebc3038aeb1792275c1d687af0c0e2bac5e4802d117d0bc61448a1b043e276a144c99b0bba265212ec14304ba05b2133c2e31431097612e82e3144e30e43038aeb0642267a12ec2e315a626f4383860715d62f2453e414380c2050a01ec03d072d091e0718525070d05165e4892482870be40078934807b0b8401e40c397ea2342016c44905ca1204622860f07da1344290857f005900f618f8145007a0d141a5814301862fd417888a28187091c5fa82e5112e113c06182890a5a22aa123c2f905e230fc4a3860715d617d432a8af109be0f0c0c383ff1769050e01e8345063e05140a1893515ce24920a1c94d043e2502061c48b09fa18e4616403d863e051401e8bf5111d00f61a58345063e0514172829b007a067c5fa88950c7e182430385c70c02030c0a188928187186c061835b048e0ebc4518b531155050e0a188a306b218720a1c0f304ba225a01ec3ad05f2003c45487fb129a1ffc0158c390c12181c30582670b8e17d42c48091011a209c01e8143032225621a5c31f028a2fd44504345863e05145fa88a686432f244ef41bb808e06ec0c84145828a2fd416e88c2851330fc1448606861b064453f4145828a30e430485eb17ea22f458088ce829f00ac1338827007a053c1524145861a0c84383402d805a31142408607180e2bac0a28b60864318242f58bf5160224220e5c1cb187d092e12581b2863f0b8c1cb430f97ea2322186cbf511c10c060228bdc85ff05dc3eb42f589b2135422142cd8a5a0ef2160c24501690a860378ace853b0c5c1504289961617d45c082c109bd087e5e485a11889080626c862883072ec41c9415d84ee159c60241458306051460f8289040205720eecbc3085906f60bc80970552059c0cf821e8323044c2278baf0a7101ce5f28c4e80ab122c27e83ab168a0c02006c02505d6010c610828905fe301c0a981570c12181c59485c715d60154039826f0af207742e881910226113c608845f08ba13c425d83d10c460a74006830d179900ee01282eb0c0e182c5758589007506ee0dd81bd0aed0afe0a484330e250abe0c6879a852f12341d840eb81d60bd40638aec84e70c841bb40898aba0222132c7010e260b3212ac489167906a60d4847684a709dc1088569052d08f60d3847883d707ac11e424785da0e0a0d0c3e5081505860d08160847b07943a642398496197a118c2511609082e13982be8407080c49340ad843a02b20fbc0930b35074622a8aa6839b0ffc5be41cb8b4a181a0aec3d30b7e05720e1c1c30e3507162998478838707140388ace825f05343898474824f167c4f8410788aa24c2081c41b01f314d423c40b1857a2d8a044c1ff055e178c22240818112185203ec46316e901ee3d0876903fe01f43ad807b0cc2170c040820b0e5602c4116812f0f2e03e43d1823d04661b7c3b18b39039630a424d8709023210ac61b8bc50e8903e6105822d025e1e5c0ff8c09024e073436f87090232)))) (q (q (ReplayFast.packedGroup 6 0x8400c805307c2103423a84f3162e13341f5811700de07ac2968135087e13a425e8139056e12c2037c40d162e11d426683eb0b4e045c602826703ae159c239814302d204d4198843080a70064154802080330b7c00c403d81fe1ad201ac1c7024a04c414d401b8aaa0a0200cc02105c6006c084801902d60f0a00cc2e300360424230801905260f0a00cc17f004206040a580530256098c00c80da80370084084801b02fe00f426682db0302045c037846700b61464287803509620cbc052406f8042042400d84cd00de0a440bf81ab00d2065c332406f804205fc01e84cd0296014c09681230c26020c045838e80a713340bf8021007a04ec0a5401b804204240c0801b0a1e118428b805304a20f2c11e801280a7042400d85170776042400d8517073e008408481810036145c0378c0505c609f40a287110a32118404282db00a6022405b809b0dca1b8c370842703a1022605e81210e620744213872e80a7008408481810036145c0378c0505c609fc28c811704fa051458b871108c2021416d808904ae02dc0be8203020e1cbc246814d01d61be43a48053133103ae4958999141e27140758a0c82fb1b94371855d0db502263e1822d18160224052414d8aba109c3b6408985620a243c7878d0ece02243c540858c9e2c9c009406f803611e40a684cd02121184287851905b6008408b805b033a05fc01a822103e5006e16d802102120604266846700de06fc0e38125026205f4121820b006a006c12284cd041600d414983cb094e02940428336848b13340a684f9054207ca0bec02102120604233806f0262049409581c7037e133416d817d0f85026e1c089cc80df0084084818108ce1334171817f013600f409d8613003201bc06d8acf04c2098c27b823c82fb0b1c0ce818f006a022c15a409b85b60b1c0108109030200440be817f099a0b8c0a583bd05220a4c04d839f048a02d41e486dc848b091406d414b82961f0a084c2e3021107162ba82cd0ad904860e28a1680230044273409b81360482140c55b0ac21df213ec145098509e620b82790f6e15743b942798aae15542a78770846f1ccc38e82370e4109de078830a846708cc1aa8764846708cc11d82370ebd08ce3a782330ead050e2ba852b172d0426070803d0212050a01ec19d00d200f43324109804205e4084846707e604ac58a824e821304243258165049f06cc0a5c19f00d1050e0bf802105b601a40cf81710286199423c865f0296079407d80190171088625883310149084e0d286710f62151c3b741c5838a088c4fe41d183a2264a0e2c98f12ce31bc4c4413b82ca00d456e406d8e3a1ccc11d8722803313340bc8011003201b4038813302762b3c0b28613031e07120bec19d02f9052e163814a82fb11e413b81b2829713340908145833a00f2090c121006a0ad20a1c19f08f2050c33240b38cbe09e411340a5858e0ad2010c2e30041012e1408c048043012c01089d28097008412d89ff05be00840598975016600840258953113e029448b802505b625742d3818715ae17c42f485cb15d60882059c0a500960084059411d80460ae2059c5a7030e0b6c0a588f314da0fa44d740a5887a012e16f8021125602cc010804b05b623ca025c02101660514025804d0b2616240ac834f1331012e01080a5033e1994071815900960b6c54b40a5833e11e4332828101c604740ac804d0b2616542c485b315fe001457183cd014904760cf866501e60b6c51840a5814a05f408e40a593ce2dac16d80a4828b0b6c54d40b385be00844958021174e309455e402185be008202ecb9d1655008601088bd0042275401089230042096c4e88021184a031c1d2842505b6268a010c14500420174059821305b623d2109cba7120e0b6c47a814b887a1152059c0210dfa02ca06ec2e70cda0bf2059c66f00420174059814481872b2c2b58a9c8167030c06e814b01660b6c4d840b3833e093c33280f305b62a8c0598be1052d052e16d8a9c81bb2e241ec8be30bda088c305829714f626ac0cf824f0cca03cc1b740c381860b6c4d8843d153d030e14f8455033e10f4332847915960e34202405d80420624061805d1159030e061802102b230ac5fc40c3874a051402e80210186169c16d818708aa109403989a8818710944ce405d828a017401081450186052c21b800b033e2df421e84790cca1054485838b01e62f0c1d68bf90196236c0fa82db0b2a16441ad88f91606182406e8b8a82970514063802082370e3415c40c7875a067c33280e3018d03761828223042605f40d7865f01ba1b1c36d86d304d20bba063cbf9019616542d98b588187008406180c7049e0b6c5fc85930b2217b43048b89080e23fa063cbf90b2617b45c482db11ed030e1d280c28097031c1ad804a80e7044c0268b3100e6165a061c2db033e056420e82c707de1bfc0d68724804324b40a5835907320b9c08d8145004200cc62786070c0224c420680c308e9052e0a280210236067c21e84790cca262c0a1c38d05b61012061c0c30571046e01081451122067c0a1866508f20b6c20e82c712920c941c683ad0b322582039c2cb170501761ac839905ce067c332805d0c4e18343d34021828a224416d802100e6315c48e85a7023224440c382cb15ae044c5c185f080e705645e08b8907b217c42dd811b1221008648982eb004a) (q (ReplayFast.packedGroup 6 0xdc16c80ce8223037449a40cf819e24b416d857b15a5033e08d8121110a220c028817f0766024c0918a5f14fe013422785970b2616542c885cb0b1216cc3048b6d060a00140148027041205cc5e580cf04da2a2410f8323050e0442091c8851106014402685970b26172c2c48b6d16be00a401381570619048639b811b85f202844c3410982ae0642059c0b31661041e598839d144102ce1ce8acc810f0e74562400380062ffa01bc0b3006e015601688c4806f00dc02a8061006e02cc02a82f9021200642b588cf1122041c0434109806e02cc0848054822f0d94142410991a2037416d88ce820f122446640cd819a2302059c03700aa018401b80b300aa037417482db17fa24ca06ec2f90141036e0c689248167036c0598bd300c72fe42c8860900c618fa059c03701b6067c05981070ad6199403080e301ee0eb406e8109022e095430885b501260f140864117875a0d9449e83b90b610426079892e81bb0eb40cf866501c600cc030856b086e01441b282f906f20b9c1ac83bd0c7e0374304860f0c0e182c30884cf0afa18042c485b507360c941bd82b907fe042408d848901262d6c18a832b0692043c49c87e302b6055408b411b87722d6a084c3ff01c60eb417380610c7e18442da86070c020e6c304861b16f2182c2c4860f0afa0d6406e84cf06f20be41b283bd033e01440bf827701de2edc0fa81090c2624c4244809306560d24087815505061f0c3f2894f022f2f6c33b8bcc821324c449185bd1249041e06d8107005a0184494410781b603de1d6810681670be400c80611266018417c8019033e02cc2ca85b30b2616241d680cb01ed041e0cf8bf90196040e2c985950b1216cc07bc09316da173c08640cf83420fc40b382bd05ea31540bb840316ca0ff415a84cb16d102c605882bd0566033a058c2bd016210341598333065e11d458b853115b20f8c22040db80aa00da067c2bd04ea0d0a063cbdf0609015616e816c806f00dc461400786b2001a01bc055006b01843378994802302d405b8071002204dc11281b6802f059c20686690b4e133400b8b1708ea0ae40f58531065e063c0e484b0802f005400b803716ca02d405c813304f600d202ac055124d01ce206811b08f50156067805511be01cc0c488b280e701cc07b88fc80e700b4478803305f200640cf88fb0cca01342c8860900e623e4206847b0572313c1c688f680e701342c886090b2e18f424483d7057630b202ac0f700e6033c17c89fb00322fe42c88609005a015461f89ac80ab040c5fc85910c12031c08380550cde26a202ac40d17f2164430485970b96015429c818701b5040e5fc85910c12042408140db8c7e0bac17389bb176a26ca063c04d0b22182461f89a280e7033c07b82f9018e00645258a6f05f20064434886b17f216542d985930b12032c1d6805116be2db45bb811700e5031e5fc85950b66165c2e580cb075a00b406d819f018e077c54840c780a200b40638a4914d600b45fc886510c616542d985930b12165c2e580cb0a722d7c5b68b77022f055c0a9802717b5036e1d6802d1526292c554818b0cca1b5c53740cf924e036c08b80cf009e16443048c3f1329045e06d811705d2033c5fd41179186033c0168bf90b2a16cc4fd819f13de0eb40ef410997f2164430482f90032042433789b482130954083cc3f136d036e493817f01b603de1748bfc81b7036c4ca866f1185036e01680db01ee27bc4fd803302e2067c02f8277176e03bc30982910f8503de17c89fb1186270c00c8bf901ee27e42c889f50c12072c12a89f682072aa44dc86cf154903ee016896a81f30bac173891a81d70f540da40e1805a265a06fc4890f19036e21b886681672fe449940a5805a27ba04dc02d1251025e5e68950811711dc0a2870c8113026435a4087964a2fe2042c5bb0b1600fa041c1a50426020c2af854d0f79020e10981a50ef615143bb406f834603e2029c4370da100862108326803f0e9400f401980a6008400c82a90c96025a034c49f0d7d014e010801905c605e40b3824e80330b8c010817904b600640378053010a144428b80690ace0a540418479034e31aa034c02102f2096c00c806f00a6021428585170a2a02cc266806916e6067c5be824f029205942168087176e04a406f823513c90216042825b003201bc029802102f2082c11881b108c2004a042c2e3010a1334010817904b600640378069033e2df41278149020605940ee408585b60b7c042407b8f1e1d9c2a3807a810b0064010817905860efc1cf87248107096c00c806f08c2014a037c00b10dd014e00c802100de02140108083011200640378053025e14d426b82df05c613b412d819f16fa0f0c38981e3085a03cc06d8a0b07920db2044c2e300d1014e03780190042014c042c52d025e020a029c0210106014c171846500322df415f824e80a7006416280210106014c00c82bf0351014e0108053010705e42334053804205e427282e305b6006412d805303660664132406f804205e4010806f099a119c00c812f0a5607b417182df010a020c127829500d2067c5be842d0e2607c407d80e10385020e00c8082810b0b8c233802100320a4c0a58083857e2df4034406f804205e400c8467025e07b429d84a705be0b6c16183bb09ca0c6c1cf83350f021e3c1a0878480a725bc22a8a8e8033) (ReplayFast.packedGroup 6 0x64332805501c6014c01f8897114a229c22786bc807f0fec02780f50b2e163c46e803f11d5014e1b3889880770034448857b11a100d60068035119100e657582ae806b000c00680cd003d00a617c80190b0d0026229818d055e16742d485c7001202a2013c8af116e0bec45c402385320bec45d400d8076018400682df0076000c0bf8035005a00e4503802d05f203d4050896d0fda1fac3f3897305ce09243d3819f09720f341ee83db079e18244b789430b8e02040b0835d06c20d7c4a8849912762ffc00280230052009c02f8bb703ea016c2ed895b0436304201cc003007600d401c89330dfa288201cc0f500a600e417382a280a703d4019892f05ce1e9c1d186070c02014c0cf85c9081a1994192824708f500e607a892e806b000c0168035140e00b407a8928806b00d401d800d000605fc01c80790af60a7c17c8063020a057c04c8093058e19fc02c80f30cca067c29f86a515aa10a4351405980c60be414f82c70126026421b864500e619ec06c817700b101e601c893280e7290c56a8991017e0ecc2c98591044616243048b5f08520c1201cc03b05f205fc01a815f086e000c07a80a1126a067c0b88055098e0774332837900a2000c14f82f90766024c163894907120e3435086ff0e7e1e4410b8b57028201ec1384035805a00ec0018039006a281a01cc003007600e4499857b00c601cc0cf866501c601e2039ca8314ce2f8c56a406380aa289a01ac02d00a20a6417c80f50142250c3f587e7006a254201cc2f902fe000c01d8033086e014414f80f5014200e40cf8055094a199408281e907f2038c20a81dd03ea000c15285f30b1a17bc2d9829f05f20ecc0498b6d058e025c0878029004e1d043fb87f517b500e614c89590ffe25343fd803582262c0401a85b90be217a404680910072054c2e581ba80b300cc0cf817100aa129433281dd020a03cc02d81c705221ed41e383f5093608aa01dc00d05c205b201ac3dd1602171403f85f117ae050401385cb02110036006806105f200ec00c8073133e000c01d806300e6016401a899c80b3038420683ad15ae2dfc2cc805916d901ce0018c5700c719bc4cd40598046309a01dc03b0006016435889a080b3000c62b803b800600ec33783b305fa18242f5874a80770bac17489be801b0be402c8003003200342c380f705f2006407a803b01660b9c566403b81ea0be400c8587005a2ad40cf866501e6111c061400d8006016400682f9003200ec03183ad00e6021c08f898c810f021c04bc48901d5021e14c898b05ce0d64627868f0c1101ce039802d05f200644b682e706b2313c304897101030a6404b4073875a00cc20682b9064a1662031c02d033e0be400c898512d6260417384b90b4e260a01dc02d033e0be400c803b00c625c433280f304b9018e01d8063005a01cc01a896e80e700ec031819f0cca03cc14f82f9058e25241c483a5003e037c1dc4063813601560cf803300e6199201dc02d033e0be400c829f130a25ac019866500e6260c08284b9161212241ea83ff059617c40da863d0afa0e541db845b085e262427d84dd074d0036001806305f2000c02c8019001a00ec02a8003039e315c244891c80770be400c8055083a00b404089150fd61f9c61f86090bd62544580803a8103103462b8119075a0c5c0e780930592187c1a98459064a047403f406380c603e459a406381f20be402c801900061fcc3f78919130a12e44aa80870a361824362803a80ab315c48f400d85f2016400c846900061fcc3f7891901f6261417584b9130610344aa8055030e2ed44c4848b0e72003401d405980b2018c2bd8a1a80b3000c02c86b1126901664c382e90e0618242f5865680ab009402b8c01004a1e1c02b834d17b21672029c0f5022100d65848b3304a9000e01a8003118500de11f88c4806b000c02a8035006e000c17088c8806b000c17c817f006a00640408059119e02c40cf8891119a05c424483b3060a22fc304844f0b222ca460b804f08ba230405f83cd1176016c029405991220be40bf80b100b10206456889101620be400c88cd05d6034c46740598032233446780d7117900fe2e58ae9015900d6001803505b6233c45680dd11a100d600188d111220bac07388be80030634240844905d6311460386090c0e00142e38aeb000205d405380588007000c16e8034800700fc0528003007e02041d982ad13e90206067816d007e067c332803305f201cc1638949065e02041d981d8807f033c0b68003006e00fc0cf802d017a280c0e940bd818e03cc02f8015004602d45b680bd177d031e16c802d04be030e1d98103009d00fe17c80cf000605b40cf80190cca00fc061870f05f200640cf8665020e030e07182f9003201e6079864501260ecc074403f819e05b401b800300f20b641d9803f07660ab4061407985b2067c33280f301c615ac03c82c9018e12241d983050c12164408d804e818f0ee451e83b30b5d01e606983b902dd00fe24480c6800700dc067892702da0b64016896b0ad60be400c8985130612240cf802d12d6199407187ef0fe6014423483b301260c1430586110c1a16242da803f021a043c0aa815b023626041de82e7000601e45ed874680f3009c19580788237067c33280f30791033e06789fb0af6249a067c0cf013600b402685910c12314450440cf82da))) (q (q (ReplayFast.packedGroup 6 0x32008c041015a02ac00880c90126019a020c04d0b2616240498b5f018a056400b403f81a2021400782d9001602140308005010a018c00c80d4806f021416c806301c200da01dc08501a2001201bc085005b034401b402b801612c42048b7c8053002c0f281ef01de10b200ec085003200240378051001611a4042800900ba01342c785950bea2c0c014801d051a00b2014c5f5008205640a9807b007602cc01f80290196079c38c8c4300560bb41558c0f0a020c24067406f815a026c0488411012d01ae005819f010a006400481b302a201bc02e8027005601aa02ec085001201342c9858915f200a402e802c80df02b403f809117422fe2035cb2b00a3009c006801100a202aa018c00b176e10b2017cb730015005604c86be8007002c03580d7005e00cc042800100060ce42558031002a10640058b7d00010056005806b01ae00bc01980850002000c19c84a7033e0054037800b01e602ec5a181c1029e02d4113400f801e002a06fc2d900c501ae005808500d604f40cf8061006f0b6403182df001600dc06ac0f5010d01ae005801500d6035407980bb0cbe0dc41c840d7801604f40cf80e6810b0194005406782b20212005c00b00ce115406b82d1001501761eb805c80cf019c06f40d381960332004c00900ca034a01ac03503e503ae0758771040a1a62075c1fd03fe1ada073c065015d039625e851e81a30184033800a80b70344031805b01c3006404380e101ea0012070c06100150096012832281bf009448740dd804a03b206dc02503290366012819281af00944ca40d3804a22b2057c025015d014e00280bf00a50346012836501a1002e012800a819b2fe42ca85b30199034623480ae819f112c22685f6815f002c000c00700c2000201bc0ad014202ba000c001001f021c050805a8003003c00280bd01960ea404c8bf90b2a16cc08680e301fa0b6c18e80010d11003e01b8039015e003c013403997f2164c5fb8038819b0ea45ac40c38d26066a02fc49f0f29015e02f84fd090e107a028c1130b6d009601280570185009602882db00ae009406780cd1542259415388fc819b034401281cd019903460128987020222a2067c2df00a10336012804f0b26162457788d080af015c02840c5819603a203ac3a1075201d2061c0670199014606182e100a1030e06180c5000903261eb8114818b0b4c028c0c300a20324062892c81930324080806700110326080889080a3032416889f30192019c06482d10186226c04983a901320c740fc80508193018c06182dd0009030e06180c90fa6230a064c2d1019102d605a80bb0582092a066c02500b5032600480bd166d014635683070d3900960288093166e0092063c3b5075201e2028c025092e22fa012c051004903160338006818701442c3408b8402022a060c0650031015e16a8018804b009403382f70012015c02f40bd8126002202bc18d03ed00964878891004a0bdc577858515d6036c02b40018002049a010c001004102de00082f28167000443d40b18002279a057c00112f902b6000897a815700044a940a9800225fa053c00114210296000848e81370004563409780022972048c001155d02360008ac8810f00045094081800225d203fc001157d01ee0008abc80f30004560407580022aea039c00112ed018e00089f080bf00044ec405b8002285202cc001142d0156000881680a700044e24047800228ea022c0011471010e0008a34807f0004561403b800221e201cc00113fd00b60008a4c805300045564027800225a2011c0011555007e0008ab0803b000452d401780022962008c001128900360008978801700044cc40098002231a003c00114190016000892a800703cc0c180748003000c00082e10051000600688c9007e008c175800d0002011417e8607117e113c00388ca8003008c17583a505fa1824002803f00460bac00683a505fa18242f58b01005a0004004801f02f6002c0558011003a22ec06880171189004600688bc800b17ac01f800d008e2332000c00d11a200a4170803f00120034014800101a2008c00888e9031a120422485fd180e182430380050b8e2bac0ba82af0432038c05b4011807e12042fe86090c0e2bac011804305d20904290802900120004068802d02f605fc00688c5119a1f3c45e88bf02ce0abc07181a10021008e00680391159000601c8027007e003401188d9000223a2011c03f001a008a013c00d08d200ec14c8027116901161d183ad120900fe00688cf00770b8c014403980c200a201ac147085900a6006800300520b7c11488908053000c00fc00d003e232408b8890803f007c4644009806a0b84016800d00060be401d801900b20be401d8019001200340018053112200a4019819f027a224417c80190192013c2c8860901ea08e2004c03505c20be40048019007e0034001805305f200640148893114e223c06080e5112e0d8c63040098006003401f800911aa226445888ef11ca264407280390b1d002622a88931152225c44780c1043a0394004403f805a0034001829905f200ec00c8055007e235c44e890111da0cb448180c506c202bc473403f85f2006402982f900320a6401f8893037a225c45188a7008a0d842d5844f05ce0b3a01fc19f0cca038c17c8019007d015617c8019005a015402cc89d01ea240a02ac19f05f2) (ReplayFast.packedGroup 5 0xdac3108b4d17f2018405440138d6e1dc43a48b3b04d21c5c0a080da8023002c042817f0a82000c01b80af077a11a400c819f040200a406880750022004c5a58015083a008431b8b510a5e2b6401881b303ea138c00e857506761acc291870b096600943b887490f6209a40a080a501b617343234025816e1eb41a087a88043002c0cf801908d2002409f8163013a103c0c2847b03661cbc345872d04a602540108730802b002c0428037015e067c5a58013002202c4001807501a205fc100802900320ef40048025167618ec0d681b1004e078c00a8034804f00a401882d7042a01b435980690a4500960428037015e004c06880110032000c03a81850016067c100801902fe00240d9828f052a10b400ac0e30081004e0058085002202c4001803700ea05fc057819f040200a400c83bd002600cc332817104ee2edc31b86130bbe06cc00e8015098208cc0eb8478802b15d42b9852b0d66148c24f8014803b2d2c20684e3087e01f42ba40138016021401b80af033e08040bf8011000601d40148019077a0cec0098b4b02c218dc5a8852f0062138c2ba86b3134d004e00580b1033e0804234817f005e0b14309873f0dfe1e14269801d052a2b6c0d78347098213ac25f8012803b050400485df0ece1d8413481fb037208bc0128759011e2c6c3504011801602140bf8037015e067c1008029052600443e1802f0c2500460058085006e02bc0cf80110cca0344001802b004e107400e40278016021401b80af033e0044001817f040200a4332833b052608b403a80d1003211a41de8541014600f433c876b0e7a1dbc03b826f014a191c2d685cd01ba0364194837d06fe009c01180c3012100f6135803d0e8e0294326858101fe0a2c0288690807b09ac026803d01b617342f080ff088a1ad4028c1f5013d00f60a08715167600f2015c00b00220a4c1168085000600dc03a80af033e11a41de85410dee1bcc37882690056013605286470c9a17342c080db03aa1112015c00b010a00dc057819f00221994149800300ea034400c841d009a01aa008c00b0012021401b80d101c600ac00680f1015e000c03a817f033e08040148019009a1f5c3098010809b00240bb80108057002c02685130a1a03c4042817f006e02bc0cf820100522b643eb802b049a096403880b8809b0a4c0428037015e000c1de81c50ae214ac028800b010a00dc057819f040205fc270802b09ba000c068804d0ad6016c003404d81c601d4004852906220c4c026808100e611ac013404d809a164c30280bd06ad01460428037052602bc0e280e3000601d40688019001213040ed817700830044006c07b01a6)) (q (ReplayFast.packedGroup 4 0x40088059014e001c02b808680070124042800f05be0092000c085000600b40004003801600440cf80030066103433285c9161a11ea001c00b033e0044001801308f21c44025801a8027002c001808502fe067c100802908d21074008801f0026007423c8b7d0e2210d400d808b041a084405e83c10d2e00542b086a4803f000c04280110012288c590801e8027002c0018013033e0804000801108f21c441e5801b00420cf4107802704e60dcc19f4027810a00441e04013810a00441e08012803710ec005401384f2006c00985590aa21dda009c01b0ef2157c3dd40018006002c04280010016004c0428011073e0efc0cf8479001602140cf820100220f2c388815d00420a4410380b1035e08da012c0e700150086005817f16fa14cc2078030803b085c042805502fe00a404f401380160214008839f077e10740bf80af08d200640cf82010052004c274801d0042303400a40218126002200ac6b50d221a6434a80150d71007607284f308f10056134823b0aae0132009c00b010a05fc057819f040200a400c8011073e0efc20e8009002a024c044801303ea027c075401584f2020c02f8c0509e60cdc0f0851f098a0cfa009c00b010a02bc0cf801908d200441cf83bf001201e4511808d014a0d6404986470b9a004c05b85010632) (ReplayFast.packedGroup 3 0x160194005800101820b7c0574001810a00ec0018001000a02ba000c0850076000c07a8063001e000400382d90045001e042803b00720022000c00b0012024c042803b000603d4031819f000202fc02785950b6601242b5866501c60334086810b072a0a0c01f8075018e00345a5852d000e1abc5a882ff002d001607a80de8003002c001803b00920214050800f0002011c02180f5033e018c33280e3000a0ea416c8044801f00ec1818008800f00ec2098008800b021400080090076024c024805301d1000e04280868003002c0308001010a0012000c0010006021400c80d501bd000600180850032)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16064 : (runProg 6 (evenMask 217) (s16064,get4 s16064 0) p16064).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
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
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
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
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z4093 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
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
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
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
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6033 := (m.poolC false [5, 9] [24] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [58] 0 0 (by decide))
  have Z6037 := (m.poolC false [5, 12] [24] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6227 := (m.poolC false [9, 54] [58] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6433 := (m.poolC false [20, 51] [24] 0 0 (by decide))
  have Z6435 := (m.poolC false [20, 51] [58] 0 0 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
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
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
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
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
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
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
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
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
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
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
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
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u97 := (R u102 (R u101 Z1890 101) 102)
  have u109 := (R u102 (R u101 Z1891 101) 102)
  have u117 := (R u102 (R u101 Z1892 101) 102)
  have u69 := (R u102 (R u101 Z1893 101) 102)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s16064 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z6098,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u27 Z1402 27),(R (R Z7259 u10 10) u74 74),(R u27 Z1402 27),(R u27 Z1402 27)⟩,Z2600,Z3663⟩,⟨⟨(R u91 Z548 91),Z6657,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1598 91),(R Z7628 u85 85),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2862,Z4946⟩,⟨⟨(R u16 Z784 16),(R Z6851 u68 68),(R u16 Z784 16),(R u16 Z784 16)⟩,(R (R Z2035 u8 8) u38 38),Z3175,(R Z5376 u36 36)⟩,⟨⟨Z1139,Z7022,Z1139,Z1139⟩,Z2403,Z3339,(R Z5754 u36 36)⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),(R (R Z6220 u10 10) u74 74),(R (R Z87 u68 68) u74 74),(R (R Z87 u68 68) u74 74)⟩,⟨Z1461,(R (R Z7284 u10 10) u74 74),Z1461,Z1461⟩,Z2652,Z3749⟩,⟨⟨(R (R (R (R Z617 u68 68) u74 74) u80 80) u108 108),(R Z6725 u68 68),(R (R (R (R Z617 u68 68) u74 74) u80 80) u108 108),(R (R (R (R Z617 u68 68) u74 74) u80 80) u108 108)⟩,⟨(R (R Z1733 u36 36) u38 38),Z7757,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,(R u121 Z2934 121),(R Z5014 u36 36)⟩,⟨⟨Z911,(R (R Z6901 u10 10) u74 74),Z911,Z911⟩,(R (R Z2167 u74 74) u108 108),Z3207,(R Z5447 u22 22)⟩,⟨⟨Z1193,(R (R Z7051 u10 10) u74 74),Z1193,Z1193⟩,(R u44 (R u16 Z2442 16) 44),Z3390,(R Z5787 u36 36)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z6366,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R Z1525 u22 22),Z7387,(R Z1525 u22 22),(R Z1525 u22 22)⟩,(R Z2696 u120 120),Z3818⟩,⟨⟨(R u16 Z674 16),(R (R (R Z6753 u10 10) u68 68) u74 74),(R u16 Z674 16),(R u16 Z674 16)⟩,⟨(R (R Z1866 u68 68) u108 108),Z7807,(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,(R u121 Z2976 121),(R Z5091 u22 22)⟩,⟨⟨(R u27 Z941 27),(R Z6946 u85 85),(R u27 Z941 27),(R u27 Z941 27)⟩,(R u44 Z2226 44),Z3264,(R Z5545 u36 36)⟩,⟨⟨(R u121 (R u91 Z1293 91) 121),Z7167,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,(R (R Z2486 u80 80) u108 108),Z3510,Z5918⟩⟩,⟨⟨⟨(R u88 (R u72 Z382 72) 88),Z6525,(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨Z1551,Z7557,Z1551,Z1551⟩,(R u102 Z2796 102),Z3862⟩,⟨⟨(R (R Z723 u74 74) u80 80),(R Z6800 u68 68),(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,(R u102 (R u101 Z1940 101) 102),Z3089,Z5172⟩,⟨⟨Z1019,Z6996,Z1019,Z1019⟩,(R u37 Z2291 37),Z3284,(R Z5665 u36 36)⟩,⟨⟨(R u91 Z1379 91),(R (R (R Z7225 u10 10) u74 74) u85 85),(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2565,Z3614,(R (R Z6035 u10 10) u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z6178 u10 10) u74 74),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z1422 91),(R (R Z7263 u10 10) u74 74),(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2621,Z3690⟩,⟨⟨(R u91 Z557 91),Z6681,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u16 Z1622 16),Z7721,(R u16 Z1622 16),(R u16 Z1622 16)⟩,Z2871,(R Z4957 u22 22)⟩,⟨⟨(R u16 Z796 16),(R Z6871 u68 68),(R u16 Z796 16),(R u16 Z796 16)⟩,(R u57 Z2067 57),Z3181,(R Z5381 u36 36)⟩,⟨⟨Z1160,Z7026,Z1160,Z1160⟩,Z2415,Z3353,(R Z5767 u36 36)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z6227 u10 10) u74 74),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1496,Z7316,Z1496,Z1496⟩,Z2660,Z3756⟩,⟨⟨Z639,(R Z6729 u68 68),Z639,Z639⟩,⟨Z1765,Z7766,Z1765,Z1765⟩,(R u121 Z2941 121),(R Z5020 u36 36)⟩,⟨⟨Z923,(R (R Z6908 u10 10) u74 74),Z923,Z923⟩,(R u44 Z2175 44),Z3236,(R (R Z5471 u22 22) u36 36)⟩,⟨⟨(R u88 (R u72 Z1233 72) 88),(R Z7097 u85 85),(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,(R u44 (R u16 Z2448 16) 44),Z3443,(R Z5798 u120 120)⟩⟩,⟨⟨⟨Z247,Z6385,Z247,Z247⟩,⟨Z1533,Z7522,Z1533,Z1533⟩,(R u37 Z2703 37),Z3828⟩,⟨⟨(R u16 Z685 16),(R (R (R Z6758 u10 10) u68 68) u74 74),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u37 Z1879 37),Z7816,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u121 Z2981 121),Z5116⟩,⟨⟨(R u91 Z971 91),Z6955,(R u91 Z971 91),(R u91 Z971 91)⟩,(R u44 Z2233 44),Z3272,Z5569⟩,⟨⟨Z1348,(R (R Z7184 u10 10) u74 74),Z1348,Z1348⟩,(R u121 Z2529 121),Z3521,(R Z5954 u68 68)⟩⟩,⟨⟨⟨(R (R u72 (R Z401 u68 68) 72) u80 80),Z6561,(R (R u72 (R Z401 u68 68) 72) u80 80),(R (R u72 (R Z401 u68 68) 72) u80 80)⟩,⟨(R u27 Z1558 27),(R Z7584 u85 85),(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2806,Z3874⟩,⟨⟨(R u16 Z733 16),(R (R Z6812 u68 68) u85 85),(R u16 Z733 16),(R u16 Z733 16)⟩,(R u37 Z1961 37),(R Z3101 u108 108),(R Z5187 u120 120)⟩,⟨⟨Z1030,Z7001,Z1030,Z1030⟩,Z2345,Z3297,(R Z5716 u36 36)⟩,⟨⟨(R u91 Z1384 91),(R (R Z7244 u10 10) u74 74),(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2579,Z3632,Z6066⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z6198 u10 10) u74 74),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z1427 91),(R (R Z7268 u10 10) u74 74),(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2630,Z3696⟩,⟨⟨(R u16 Z582 16),(R (R (R Z6714 u10 10) u68 68) u74 74),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u88 Z1643 88),Z7738,(R u88 Z1643 88),(R u88 Z1643 88)⟩,(R u57 Z2916 57),Z4972⟩,⟨⟨(R u16 (R Z803 u8 8) 16),(R Z6888 u85 85),(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,(R (R Z2112 u97 97) u109 109),Z3195,Z5390⟩,⟨⟨(R Z1170 u24 24),Z7031,(R Z1170 u24 24),(R Z1170 u24 24)⟩,(R (R Z2432 u103 103) u109 109),Z3373,(R Z5773 u36 36)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6261,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1503,Z7354,Z1503,Z1503⟩,(R Z2672 u36 36),Z3786⟩,⟨⟨Z647,(R Z6737 u68 68),Z647,Z647⟩,⟨Z1799,Z7775,Z1799,Z1799⟩,(R u121 Z2945 121),Z5029⟩,⟨⟨Z929,(R (R Z6913 u10 10) u74 74),Z929,Z929⟩,Z2211,Z3251,(R Z5491 u22 22)⟩,⟨⟨(R u88 (R u72 Z1244 72) 88),Z7131,(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,(R u44 Z2452 44),Z3471,(R Z5847 u120 120)⟩⟩,⟨⟨⟨Z300,(R Z6417 u85 85),Z300,Z300⟩,⟨Z1539,Z7534,Z1539,Z1539⟩,(R u37 Z2714 37),Z3835⟩,⟨⟨Z705,(R (R (R Z6762 u10 10) u68 68) u74 74),Z705,Z705⟩,⟨(R u102 (R u101 Z1932 101) 102),Z7838,(R u102 (R u101 Z1932 101) 102),(R u102 (R u101 Z1932 101) 102)⟩,(R u57 (R u27 Z3014 27) 57),Z5127⟩,⟨⟨Z989,(R Z6962 u85 85),Z989,Z989⟩,(R u44 Z2242 44),Z3276,(R Z5594 u120 120)⟩,⟨⟨(R Z1357 u74 74),(R (R Z7206 u10 10) u74 74),(R Z1357 u74 74),(R Z1357 u74 74)⟩,Z2548,Z3539,(R Z5994 u68 68)⟩⟩,⟨⟨⟨(R u65 Z450 65),Z6593,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1571 27),(R Z7599 u85 85),(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2829,Z3884⟩,⟨⟨Z764,(R Z6839 u68 68),Z764,Z764⟩,(R u37 Z1971 37),(R u57 Z3112 57),Z5228⟩,⟨⟨(R Z1065 u22 22),Z7006,(R Z1065 u22 22),(R Z1065 u22 22)⟩,(R u102 Z2370 102),(R Z3314 u120 120),Z5735⟩,⟨⟨(R u91 Z1390 91),(R (R Z7249 u10 10) u74 74),(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2583,Z3639,Z6078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z6209 u10 10) u74 74),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1447,(R (R Z7280 u10 10) u74 74),Z1447,Z1447⟩,Z2644,Z3742⟩,⟨⟨(R (R (R (R Z613 u68 68) u74 74) u80 80) u108 108),(R Z6720 u68 68),(R (R (R (R Z613 u68 68) u74 74) u80 80) u108 108),(R (R (R (R Z613 u68 68) u74 74) u80 80) u108 108)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z7743,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R u57 Z2929 57),Z5005⟩,⟨⟨Z883,Z6895,Z883,Z883⟩,(R u44 Z2129 44),Z3202,(R Z5431 u22 22)⟩,⟨⟨(R u88 Z1181 88),(R (R Z7045 u10 10) u74 74),(R u88 Z1181 88),(R u88 Z1181 88)⟩,Z2437,Z3380,(R (R Z5779 u36 36) u120 120)⟩⟩,⟨⟨⟨Z149,Z6277,Z149,Z149⟩,⟨Z1512,Z7371,Z1512,Z1512⟩,Z2687,Z3811⟩,⟨⟨(R (R Z669 u69 69) u109 109),(R Z6746 u68 68),(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨(R (R Z1817 u97 97) u103 103),Z7793,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R u57 Z2950 57),Z5040⟩,⟨⟨Z933,(R Z6919 u85 85),Z933,Z933⟩,(R Z2220 u108 108),Z3259,Z5510⟩,⟨⟨(R u57 (R u27 Z1267 27) 57),Z7135,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2464,Z3491,Z5851⟩⟩,⟨⟨⟨(R Z324 u8 8),(R Z6435 u85 85),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1546,Z7540,Z1546,Z1546⟩,Z2764,Z3854⟩,⟨⟨(R (R Z718 u74 74) u80 80),(R Z6773 u68 68),(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,(R u102 (R u101 Z1936 101) 102),(R u121 (R u91 Z3040 91) 121),Z5137⟩,⟨⟨Z1005,(R Z6969 u85 85),Z1005,Z1005⟩,(R u37 Z2278 37),Z3280,(R Z5610 u36 36)⟩,⟨⟨(R u27 Z1368 27),(R (R (R Z7219 u10 10) u74 74) u85 85),(R u27 Z1368 27),(R u27 Z1368 27)⟩,Z2557,Z3575,(R Z6022 u68 68)⟩⟩,⟨⟨⟨Z534,Z6613,Z534,Z534⟩,⟨(R u91 Z1590 91),(R Z7607 u85 85),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R (R (R Z2856 u103 103) u117 117) u120 120),Z4527⟩,⟨⟨(R Z771 u80 80),(R Z6844 u68 68),(R Z771 u80 80),(R Z771 u80 80)⟩,Z2011,(R (R Z3155 u109 109) u117 117),Z5295⟩,⟨⟨(R u88 Z1134 88),Z7012,(R u88 Z1134 88),(R u88 Z1134 88)⟩,Z2382,Z3319,(R Z5748 u120 120)⟩,⟨⟨(R u27 Z1398 27),(R (R Z7254 u10 10) u74 74),(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2590,Z3645,Z6090⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z6101 u10 10) u74 74),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u27 Z1403 27),(R (R Z7260 u10 10) u74 74),(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2606,Z3666⟩,⟨⟨(R u91 Z550 91),Z6665,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1606,(R Z7630 u85 85),Z1606,Z1606⟩,Z2865,(R Z4948 u120 120)⟩,⟨⟨(R u16 Z787 16),(R Z6853 u68 68),(R u16 Z787 16),(R u16 Z787 16)⟩,(R (R Z2036 u8 8) u36 36),Z3178,(R Z5377 u36 36)⟩,⟨⟨Z1141,Z7023,Z1141,Z1141⟩,Z2404,Z3341,(R Z5760 u36 36)⟩⟩,⟨⟨⟨Z88,(R (R Z6222 u10 10) u74 74),Z88,Z88⟩,⟨Z1467,(R (R Z7286 u10 10) u74 74),Z1467,Z1467⟩,Z2654,Z3750⟩,⟨⟨Z618,(R Z6726 u68 68),Z618,Z618⟩,⟨(R (R (R Z1734 u2 2) u36 36) u38 38),Z7758,(R (R (R Z1734 u2 2) u36 36) u38 38),(R (R (R Z1734 u2 2) u36 36) u38 38)⟩,(R u121 Z2938 121),(R Z5015 u36 36)⟩,⟨⟨Z913,(R (R Z6903 u10 10) u74 74),Z913,Z913⟩,(R (R Z2169 u74 74) u108 108),Z3209,(R Z5457 u22 22)⟩,⟨⟨Z1194,Z7085,Z1194,Z1194⟩,(R u16 Z2444 16),Z3408,(R Z5788 u36 36)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z6368,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1527,Z7395,Z1527,Z1527⟩,Z2697,Z3823⟩,⟨⟨(R u16 Z675 16),(R (R (R Z6754 u10 10) u68 68) u74 74),(R u16 Z675 16),(R u16 Z675 16)⟩,⟨(R Z1867 u68 68),Z7808,(R Z1867 u68 68),(R Z1867 u68 68)⟩,(R u121 Z2977 121),(R (R Z5092 u22 22) u36 36)⟩,⟨⟨(R u27 Z945 27),Z6950,(R u27 Z945 27),(R u27 Z945 27)⟩,(R u44 Z2227 44),Z3269,(R Z5548 u36 36)⟩,⟨⟨(R u121 (R u91 Z1295 91) 121),(R (R Z7178 u10 10) u74 74),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R (R Z2487 u80 80) u108 108),Z3512,Z5922⟩⟩,⟨⟨⟨(R u72 Z383 72),Z6533,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1552,Z7559,Z1552,Z1552⟩,Z2797,Z3864⟩,⟨⟨Z724,(R Z6801 u68 68),Z724,Z724⟩,(R u102 (R u101 Z1941 101) 102),Z3096,(R Z5174 u120 120)⟩,⟨⟨(R u88 Z1022 88),Z6997,(R u88 Z1022 88),(R u88 Z1022 88)⟩,(R u37 Z2296 37),Z3291,(R Z5671 u36 36)⟩,⟨⟨(R u91 Z1380 91),(R (R Z7238 u10 10) u74 74),(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2570,Z3616,Z6037⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z6182 u10 10) u74 74) u85 85),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z1423 91),(R (R Z7264 u10 10) u74 74),(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2623,Z3691⟩,⟨⟨(R u91 Z558 91),Z6693,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1628 u24 24),Z7735,(R Z1628 u24 24),(R Z1628 u24 24)⟩,Z2873,(R Z4959 u22 22)⟩,⟨⟨(R u16 (R Z798 u8 8) 16),(R Z6874 u68 68),(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,(R u57 Z2074 57),Z3186,Z5382⟩,⟨⟨Z1162,Z7027,Z1162,Z1162⟩,Z2418,Z3357,(R Z5768 u36 36)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6237,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1499 u85 85),Z7318,(R Z1499 u85 85),(R Z1499 u85 85)⟩,Z2662,Z3763⟩,⟨⟨Z640,(R Z6730 u68 68),Z640,Z640⟩,⟨(R Z1787 u36 36),Z7770,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u121 Z2942 121),Z5021⟩,⟨⟨Z924,(R (R Z6909 u10 10) u74 74),Z924,Z924⟩,(R u44 Z2177 44),Z3239,(R (R Z5472 u22 22) u36 36)⟩,⟨⟨(R u88 (R u72 Z1235 72) 88),(R Z7101 u85 85),(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,Z2449,Z3446,Z5799⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u8 8) u38 38),Z6387,(R (R (R Z269 u2 2) u8 8) u38 38),(R (R (R Z269 u2 2) u8 8) u38 38)⟩,⟨Z1534,Z7529,Z1534,Z1534⟩,(R u37 Z2706 37),Z3830⟩,⟨⟨(R u16 Z686 16),(R (R (R Z6759 u10 10) u68 68) u74 74),(R u16 Z686 16),(R u16 Z686 16)⟩,⟨(R u37 Z1880 37),Z7833,(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u121 Z2982 121),Z5121⟩,⟨⟨(R u91 Z977 91),Z6956,(R u91 Z977 91),(R u91 Z977 91)⟩,(R u44 Z2235 44),Z3273,Z5587⟩,⟨⟨(R Z1354 u74 74),(R (R Z7185 u10 10) u74 74),(R Z1354 u74 74),(R Z1354 u74 74)⟩,(R (R Z2537 u97 97) u117 117),Z3524,(R (R (R Z5961 u10 10) u68 68) u74 74)⟩⟩,⟨⟨⟨(R Z429 u10 10),Z6563,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R u27 Z1559 27),(R Z7588 u85 85),(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2808,Z3875⟩,⟨⟨Z739,(R (R Z6815 u68 68) u85 85),Z739,Z739⟩,(R u37 Z1962 37),(R Z3102 u108 108),(R Z5188 u120 120)⟩,⟨⟨(R u88 Z1033 88),Z7003,(R u88 Z1033 88),(R u88 Z1033 88)⟩,(R Z2350 u38 38),(R Z3311 u120 120),Z5725⟩,⟨⟨(R u91 Z1385 91),(R (R Z7245 u10 10) u74 74),(R u91 Z1385 91),(R u91 Z1385 91)⟩,Z2580,Z3633,Z6067⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z6202 u10 10) u74 74),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z1428 91),(R (R Z7269 u10 10) u74 74),(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2632,Z3719⟩,⟨⟨(R u44 (R u16 Z583 16) 44),(R Z6715 u68 68),(R u44 (R u16 Z583 16) 44),(R u44 (R u16 Z583 16) 44)⟩,⟨(R u88 Z1647 88),Z7739,(R u88 Z1647 88),(R u88 Z1647 88)⟩,(R u57 Z2918 57),Z4979⟩,⟨⟨(R u1 Z836 1),Z6891,(R u1 Z836 1),(R u1 Z836 1)⟩,Z2117,Z3197,Z5394⟩,⟨⟨(R Z1172 u24 24),Z7033,(R Z1172 u24 24),(R Z1172 u24 24)⟩,(R (R Z2434 u103 103) u109 109),Z3375,(R (R Z5775 u36 36) u120 120)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6263,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1504,Z7356,Z1504,Z1504⟩,Z2677,Z3787⟩,⟨⟨(R Z665 u69 69),(R Z6738 u68 68),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R (R Z1812 u97 97) u103 103),Z7783,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,Z2946,Z5033⟩,⟨⟨Z930,(R (R Z6914 u10 10) u74 74),Z930,Z930⟩,Z2214,Z3252,(R Z5492 u22 22)⟩,⟨⟨(R (R u88 Z1249 88) u120 120),Z7132,(R (R u88 Z1249 88) u120 120),(R (R u88 Z1249 88) u120 120)⟩,(R u44 (R u16 Z2453 16) 44),Z3472,(R Z5848 u120 120)⟩⟩,⟨⟨⟨Z317,(R Z6419 u85 85),Z317,Z317⟩,⟨Z1543,Z7535,Z1543,Z1543⟩,(R u37 Z2716 37),Z3839⟩,⟨⟨Z706,(R (R (R Z6763 u10 10) u68 68) u74 74),Z706,Z706⟩,⟨(R u102 (R u101 Z1933 101) 102),Z7840,(R u102 (R u101 Z1933 101) 102),(R u102 (R u101 Z1933 101) 102)⟩,(R u57 (R u27 Z3015 27) 57),Z5131⟩,⟨⟨Z992,(R Z6963 u85 85),Z992,Z992⟩,(R u44 (R Z2245 u36 36) 44),Z3277,Z5595⟩,⟨⟨(R u27 Z1362 27),(R (R Z7207 u10 10) u74 74),(R u27 Z1362 27),(R u27 Z1362 27)⟩,Z2551,Z3540,(R Z5997 u68 68)⟩⟩,⟨⟨⟨(R u27 Z518 27),Z6595,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1584 91),(R Z7600 u85 85),(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2850,Z4093⟩,⟨⟨Z765,(R Z6840 u68 68),Z765,Z765⟩,(R u37 Z1972 37),(R u121 Z3132 121),Z5261⟩,⟨⟨(R Z1067 u22 22),Z7007,(R Z1067 u22 22),(R Z1067 u22 22)⟩,(R u102 Z2373 102),(R Z3315 u120 120),Z5736⟩,⟨⟨(R u91 Z1393 91),(R (R Z7251 u10 10) u74 74),(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2585,Z3641,Z6079⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R (R Z6210 u10 10) u74 74),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1449,(R (R Z7281 u10 10) u74 74),Z1449,Z1449⟩,Z2645,Z3743⟩,⟨⟨(R (R (R Z614 u74 74) u80 80) u108 108),(R Z6721 u68 68),(R (R (R Z614 u74 74) u80 80) u108 108),(R (R (R Z614 u74 74) u80 80) u108 108)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z7744,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u121 Z2931 121),(R Z5008 u120 120)⟩,⟨⟨(R (R Z906 u2 2) u22 22),Z6896,(R (R Z906 u2 2) u22 22),(R (R Z906 u2 2) u22 22)⟩,(R Z2164 u108 108),Z3203,(R Z5432 u22 22)⟩,⟨⟨(R u88 Z1182 88),(R (R Z7047 u10 10) u74 74),(R u88 Z1182 88),(R u88 Z1182 88)⟩,(R u16 Z2439 16),Z3382,(R Z5780 u36 36)⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u8 8) u36 36),Z6285,(R (R (R Z163 u2 2) u8 8) u36 36),(R (R (R Z163 u2 2) u8 8) u36 36)⟩,⟨Z1513,Z7375,Z1513,Z1513⟩,Z2688,Z3813⟩,⟨⟨(R (R Z670 u69 69) u109 109),(R (R (R Z6748 u10 10) u68 68) u74 74),(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨Z1845,Z7803,Z1845,Z1845⟩,(R u57 Z2951 57),Z5076⟩,⟨⟨Z934,Z6923,Z934,Z934⟩,(R Z2221 u108 108),Z3260,(R Z5532 u36 36)⟩,⟨⟨(R u57 (R u27 Z1269 27) 57),Z7136,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,(R Z2482 u108 108),Z3495,(R Z5869 u120 120)⟩⟩,⟨⟨⟨(R u72 Z331 72),(R Z6441 u85 85),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1547,Z7541,Z1547,Z1547⟩,(R Z2774 u38 38),Z3859⟩,⟨⟨(R (R Z719 u74 74) u80 80),(R Z6775 u68 68),(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,(R u102 (R u101 Z1937 101) 102),(R u121 (R u91 Z3041 91) 121),Z5141⟩,⟨⟨Z1009,Z6983,Z1009,Z1009⟩,(R u37 Z2285 37),Z3281,(R Z5616 u36 36)⟩,⟨⟨(R u27 Z1369 27),(R (R (R Z7221 u10 10) u74 74) u85 85),(R u27 Z1369 27),(R u27 Z1369 27)⟩,Z2558,Z3579,(R Z6026 u68 68)⟩⟩,⟨⟨⟨(R u91 Z541 91),Z6615,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1591 91),(R Z7618 u85 85),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R (R Z2857 u103 103) u120 120),(R Z4911 u36 36)⟩,⟨⟨(R Z773 u80 80),(R Z6845 u68 68),(R Z773 u80 80),(R Z773 u80 80)⟩,(R (R Z2032 u36 36) u38 38),Z3158,(R Z5309 u120 120)⟩,⟨⟨(R u88 Z1135 88),Z7013,(R u88 Z1135 88),(R u88 Z1135 88)⟩,Z2394,Z3322,(R Z5749 u120 120)⟩,⟨⟨(R u27 Z1399 27),(R (R Z7255 u10 10) u74 74),(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2591,Z3647,Z6093⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z6102 u10 10) u74 74),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u27 Z1404 27),(R (R Z7261 u10 10) u74 74),(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2616,Z3668⟩,⟨⟨(R u91 Z554 91),Z6667,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u16 Z1609 16),Z7688,(R u16 Z1609 16),(R u16 Z1609 16)⟩,Z2867,Z4949⟩,⟨⟨(R u16 Z789 16),(R Z6869 u68 68),(R u16 Z789 16),(R u16 Z789 16)⟩,(R (R (R Z2037 u8 8) u36 36) u38 38),Z3179,(R (R Z5378 u36 36) u120 120)⟩,⟨⟨(R Z1146 u85 85),Z7024,(R Z1146 u85 85),(R Z1146 u85 85)⟩,Z2406,Z3351,(R Z5761 u36 36)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z6224 u10 10) u74 74),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1483,(R (R Z7288 u10 10) u74 74),Z1483,Z1483⟩,Z2656,Z3752⟩,⟨⟨Z622,(R Z6727 u68 68),Z622,Z622⟩,⟨(R (R (R Z1735 u2 2) u36 36) u38 38),Z7764,(R (R (R Z1735 u2 2) u36 36) u38 38),(R (R (R Z1735 u2 2) u36 36) u38 38)⟩,(R u121 Z2939 121),(R (R Z5017 u36 36) u120 120)⟩,⟨⟨Z918,(R (R (R Z6904 u10 10) u74 74) u85 85),Z918,Z918⟩,Z2170,Z3211,(R (R Z5466 u22 22) u36 36)⟩,⟨⟨(R u88 (R u72 Z1230 72) 88),Z7091,(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,(R u44 Z2446 44),Z3427,Z5789⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z6369,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1529,(R Z7497 u85 85),Z1529,Z1529⟩,(R Z2698 u120 120),Z3824⟩,⟨⟨Z679,(R (R (R Z6755 u10 10) u68 68) u74 74),Z679,Z679⟩,⟨(R (R Z1869 u68 68) u108 108),Z7811,(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,(R u121 Z2978 121),Z5102⟩,⟨⟨(R u27 Z954 27),Z6951,(R u27 Z954 27),(R u27 Z954 27)⟩,(R u44 Z2229 44),Z3270,(R Z5550 u36 36)⟩,⟨⟨(R u121 (R u91 Z1296 91) 121),(R (R Z7180 u10 10) u74 74),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,(R u57 Z2490 57),Z3517,Z5946⟩⟩,⟨⟨⟨(R u88 (R u72 Z389 72) 88),Z6535,(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨Z1553,Z7562,Z1553,Z1553⟩,(R u102 Z2798 102),Z3866⟩,⟨⟨(R u16 Z726 16),(R (R Z6807 u68 68) u85 85),(R u16 Z726 16),(R u16 Z726 16)⟩,(R u37 Z1959 37),(R Z3099 u108 108),Z5175⟩,⟨⟨(R u88 Z1026 88),Z6999,(R u88 Z1026 88),(R u88 Z1026 88)⟩,Z2329,Z3293,Z5691⟩,⟨⟨(R u91 Z1381 91),(R (R Z7239 u10 10) u74 74),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2571,Z3619,Z6057⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z6190 u10 10) u74 74),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨(R u91 Z1424 91),(R (R Z7266 u10 10) u74 74),(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2626,Z3692⟩,⟨⟨(R u16 Z570 16),Z6697,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u88 Z1634 88),Z7736,(R u88 Z1634 88),(R u88 Z1634 88)⟩,Z2876,(R (R Z4962 u22 22) u120 120)⟩,⟨⟨(R u16 (R Z799 u8 8) 16),(R Z6875 u68 68),(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,(R u57 Z2083 57),Z3188,Z5383⟩,⟨⟨Z1164,Z7028,Z1164,Z1164⟩,Z2427,Z3359,(R (R Z5770 u36 36) u120 120)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z6249,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1500,(R Z7323 u85 85),Z1500,Z1500⟩,Z2665,Z3775⟩,⟨⟨Z642,(R (R (R Z6731 u10 10) u68 68) u74 74),Z642,Z642⟩,⟨(R Z1788 u36 36),Z7772,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u121 Z2943 121),Z5022⟩,⟨⟨Z925,(R (R Z6911 u10 10) u74 74),Z925,Z925⟩,Z2196,Z3245,(R Z5489 u22 22)⟩,⟨⟨(R u88 (R u72 Z1239 72) 88),Z7128,(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,(R u16 Z2450 16),Z3460,(R Z5819 u120 120)⟩⟩,⟨⟨⟨(R (R (R (R Z270 u2 2) u8 8) u22 22) u38 38),Z6393,(R (R (R (R Z270 u2 2) u8 8) u22 22) u38 38),(R (R (R (R Z270 u2 2) u8 8) u22 22) u38 38)⟩,⟨Z1535,Z7531,Z1535,Z1535⟩,(R u37 Z2708 37),Z3832⟩,⟨⟨(R u16 Z687 16),(R (R (R Z6760 u10 10) u68 68) u74 74),(R u16 Z687 16),(R u16 Z687 16)⟩,⟨(R u37 Z1885 37),Z7834,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u57 (R u27 Z3003 27) 57),(R Z5123 u120 120)⟩,⟨⟨(R u91 Z980 91),Z6957,(R u91 Z980 91),(R u91 Z980 91)⟩,(R u44 Z2236 44),Z3274,Z5590⟩,⟨⟨Z1355,(R (R Z7187 u10 10) u74 74),Z1355,Z1355⟩,Z2541,Z3536,(R (R (R Z5962 u10 10) u68 68) u74 74)⟩⟩,⟨⟨⟨(R u65 Z443 65),Z6569,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1564 27),(R Z7589 u85 85),(R u27 Z1564 27),(R u27 Z1564 27)⟩,Z2813,Z3879⟩,⟨⟨Z750,(R Z6830 u68 68),Z750,Z750⟩,(R u37 Z1969 37),(R Z3103 u108 108),Z5190⟩,⟨⟨(R Z1039 u68 68),Z7004,(R Z1039 u68 68),(R Z1039 u68 68)⟩,(R Z2351 u38 38),(R Z3312 u120 120),Z5732⟩,⟨⟨(R u91 Z1387 91),(R (R Z7247 u10 10) u74 74),(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2581,Z3635,Z6068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z6203 u10 10) u74 74),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z1429 91),(R (R Z7270 u10 10) u74 74),(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2639,Z3726⟩,⟨⟨(R u44 Z585 44),(R Z6717 u68 68),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u88 Z1650 88),Z7740,(R u88 Z1650 88),(R u88 Z1650 88)⟩,(R u57 Z2925 57),Z4984⟩,⟨⟨(R u65 Z859 65),Z6892,(R u65 Z859 65),(R u65 Z859 65)⟩,(R u44 Z2119 44),Z3198,(R Z5399 u120 120)⟩,⟨⟨(R Z1173 u24 24),(R (R Z7043 u10 10) u74 74),(R Z1173 u24 24),(R Z1173 u24 24)⟩,Z2435,Z3376,(R Z5776 u36 36)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6269,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1506,Z7362,Z1506,Z1506⟩,Z2681,Z3789⟩,⟨⟨(R (R Z666 u69 69) u109 109),(R Z6742 u68 68),(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨(R (R Z1813 u97 97) u103 103),Z7784,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,(R u57 Z2947 57),(R Z5038 u120 120)⟩,⟨⟨Z931,(R (R Z6915 u10 10) u74 74),Z931,Z931⟩,(R Z2217 u108 108),Z3257,(R Z5493 u22 22)⟩,⟨⟨Z1254,Z7133,Z1254,Z1254⟩,(R u44 (R u16 Z2454 16) 44),Z3475,(R Z5849 u120 120)⟩⟩,⟨⟨⟨(R Z322 u8 8),(R Z6425 u85 85),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1544,Z7537,Z1544,Z1544⟩,Z2753,Z3840⟩,⟨⟨Z707,(R Z6768 u68 68),Z707,Z707⟩,⟨(R u102 (R u101 Z1934 101) 102),Z7849,(R u102 (R u101 Z1934 101) 102),(R u102 (R u101 Z1934 101) 102)⟩,(R u121 (R u91 Z3029 91) 121),(R Z5134 u120 120)⟩,⟨⟨Z999,(R Z6965 u85 85),Z999,Z999⟩,(R u44 (R Z2248 u36 36) 44),Z3278,Z5596⟩,⟨⟨(R u27 Z1364 27),(R (R Z7209 u10 10) u74 74),(R u27 Z1364 27),(R u27 Z1364 27)⟩,Z2553,Z3572,(R Z6010 u68 68)⟩⟩,⟨⟨⟨(R u27 Z528 27),Z6605,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u91 Z1585 91),(R Z7603 u85 85),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R (R (R Z2853 u103 103) u117 117) u120 120),Z4095⟩,⟨⟨Z768,(R Z6842 u68 68),Z768,Z768⟩,(R u37 Z1973 37),(R u121 Z3138 121),(R Z5276 u36 36)⟩,⟨⟨Z1068,Z7010,Z1068,Z1068⟩,Z2374,(R Z3316 u120 120),Z5737⟩,⟨⟨Z1394,(R (R Z7252 u10 10) u74 74),Z1394,Z1394⟩,Z2588,Z3642,Z6085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),(R (R Z6214 u10 10) u74 74),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1455,(R (R Z7282 u10 10) u74 74),Z1455,Z1455⟩,Z2647,Z3745⟩,⟨⟨(R (R (R Z615 u68 68) u74 74) u108 108),(R Z6722 u68 68),(R (R (R Z615 u68 68) u74 74) u108 108),(R (R (R Z615 u68 68) u74 74) u108 108)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z7754,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,(R u121 Z2932 121),(R Z5012 u36 36)⟩,⟨⟨(R Z907 u2 2),Z6897,(R Z907 u2 2),(R Z907 u2 2)⟩,(R (R Z2165 u74 74) u108 108),Z3204,(R Z5436 u22 22)⟩,⟨⟨(R u88 Z1183 88),(R (R Z7049 u10 10) u74 74),(R u88 Z1183 88),(R u88 Z1183 88)⟩,(R u44 Z2440 44),Z3384,(R (R Z5783 u36 36) u120 120)⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u8 8) u36 36),Z6289,(R (R (R Z164 u2 2) u8 8) u36 36),(R (R (R Z164 u2 2) u8 8) u36 36)⟩,⟨Z1516,Z7384,Z1516,Z1516⟩,Z2689,Z3816⟩,⟨⟨Z671,(R (R (R Z6750 u10 10) u68 68) u74 74),Z671,Z671⟩,⟨Z1847,Z7804,Z1847,Z1847⟩,(R u121 Z2973 121),(R Z5089 u22 22)⟩,⟨⟨Z935,Z6928,Z935,Z935⟩,Z2222,Z3262,Z5535⟩,⟨⟨(R u57 (R u27 Z1270 27) 57),Z7160,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,(R (R Z2483 u80 80) u108 108),Z3496,(R Z5870 u120 120)⟩⟩,⟨⟨⟨(R u72 Z334 72),Z6497,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1548,Z7543,Z1548,Z1548⟩,(R (R Z2776 u22 22) u38 38),Z3860⟩,⟨⟨(R Z721 u80 80),(R Z6776 u68 68),(R Z721 u80 80),(R Z721 u80 80)⟩,(R u102 (R u101 Z1938 101) 102),Z3052,(R Z5150 u36 36)⟩,⟨⟨(R Z1011 u24 24),Z6993,(R Z1011 u24 24),(R Z1011 u24 24)⟩,(R u37 Z2287 37),Z3282,Z5636⟩,⟨⟨(R u27 Z1377 27),(R (R (R Z7223 u10 10) u74 74) u85 85),(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2560,Z3603,(R (R Z6033 u10 10) u74 74)⟩⟩,⟨⟨⟨(R u91 Z544 91),Z6621,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1592 91),(R Z7620 u85 85),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2860,(R Z4933 u120 120)⟩,⟨⟨(R u16 Z780 16),(R Z6846 u68 68),(R u16 Z780 16),(R u16 Z780 16)⟩,(R (R (R Z2033 u8 8) u36 36) u38 38),Z3172,Z5340⟩,⟨⟨(R u88 Z1136 88),Z7014,(R u88 Z1136 88),(R u88 Z1136 88)⟩,Z2395,Z3326,Z5750⟩,⟨⟨(R u27 Z1400 27),(R (R Z7256 u10 10) u74 74),(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2593,Z3651,Z6094⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z6170 u10 10) u74 74),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u91 Z1421 91),(R (R Z7262 u10 10) u74 74),(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2618,Z3689⟩,⟨⟨(R u91 Z555 91),Z6669,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u16 Z1618 16),Z7701,(R u16 Z1618 16),(R u16 Z1618 16)⟩,Z2870,(R (R Z4956 u22 22) u36 36)⟩,⟨⟨(R u16 Z793 16),(R Z6870 u68 68),(R u16 Z793 16),(R u16 Z793 16)⟩,(R u72 Z2055 72),Z3180,(R Z5379 u36 36)⟩,⟨⟨Z1148,Z7025,Z1148,Z1148⟩,Z2407,Z3352,(R Z5765 u36 36)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z6225 u10 10) u74 74),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1495 u85 85),(R (R Z7290 u10 10) u74 74),(R Z1495 u85 85),(R Z1495 u85 85)⟩,Z2658,Z3754⟩,⟨⟨Z634,(R Z6728 u68 68),Z634,Z634⟩,⟨(R Z1762 u97 97),Z7765,(R Z1762 u97 97),(R Z1762 u97 97)⟩,(R u121 Z2940 121),(R Z5018 u36 36)⟩,⟨⟨Z920,(R (R Z6907 u10 10) u74 74),Z920,Z920⟩,(R u44 Z2172 44),Z3219,(R (R (R Z5469 u22 22) u36 36) u120 120)⟩,⟨⟨(R u88 Z1232 88),Z7092,(R u88 Z1232 88),(R u88 Z1232 88)⟩,(R u44 Z2447 44),Z3441,Z5793⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),Z6382,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨Z1531,(R Z7499 u85 85),Z1531,Z1531⟩,(R Z2699 u120 120),Z3826⟩,⟨⟨Z680,(R (R (R Z6756 u10 10) u68 68) u74 74),Z680,Z680⟩,⟨(R (R Z1870 u68 68) u108 108),Z7812,(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,(R u121 Z2979 121),Z5108⟩,⟨⟨(R u91 Z967 91),Z6954,(R u91 Z967 91),(R u91 Z967 91)⟩,(R u44 Z2230 44),Z3271,(R Z5568 u120 120)⟩,⟨⟨Z1344,(R (R Z7182 u10 10) u74 74),Z1344,Z1344⟩,(R u121 Z2516 121),Z3519,Z5950⟩⟩,⟨⟨⟨(R u88 (R u72 Z395 72) 88),Z6536,(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨(R u27 Z1554 27),Z7564,(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R (R Z2801 u117 117) u120 120),Z3868⟩,⟨⟨(R u16 Z728 16),(R (R Z6809 u68 68) u85 85),(R u16 Z728 16),(R u16 Z728 16)⟩,(R u37 Z1960 37),Z3100,Z5176⟩,⟨⟨(R u88 Z1028 88),Z7000,(R u88 Z1028 88),(R u88 Z1028 88)⟩,Z2335,Z3294,(R Z5710 u36 36)⟩,⟨⟨(R u91 Z1383 91),(R (R Z7240 u10 10) u74 74),(R u91 Z1383 91),(R u91 Z1383 91)⟩,Z2574,Z3620,Z6065⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z6194 u10 10) u74 74),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z1426 91),(R (R Z7267 u10 10) u74 74),(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2627,Z3694⟩,⟨⟨(R u44 Z574 44),(R Z6713 u68 68),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u88 Z1641 88),Z7737,(R u88 Z1641 88),(R u88 Z1641 88)⟩,(R Z2884 u24 24),Z4966⟩,⟨⟨(R u16 (R Z802 u8 8) 16),(R (R Z6884 u10 10) u74 74),(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,(R u121 Z2093 121),Z3193,Z5387⟩,⟨⟨(R Z1169 u24 24),Z7030,(R Z1169 u24 24),(R Z1169 u24 24)⟩,(R (R Z2430 u103 103) u109 109),Z3372,(R Z5771 u36 36)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z6257,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1501,Z7353,Z1501,Z1501⟩,(R Z2668 u36 36),Z3784⟩,⟨⟨Z643,(R Z6732 u68 68),Z643,Z643⟩,⟨Z1791,Z7773,Z1791,Z1791⟩,(R u121 Z2944 121),Z5026⟩,⟨⟨Z927,(R (R Z6912 u10 10) u74 74),Z927,Z927⟩,Z2207,Z3246,(R (R Z5490 u22 22) u120 120)⟩,⟨⟨(R u88 (R u72 Z1241 72) 88),Z7129,(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,(R u16 Z2451 16),Z3470,Z5820⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u22 22) u38 38),(R Z6405 u85 85),(R (R (R Z272 u2 2) u22 22) u38 38),(R (R (R Z272 u2 2) u22 22) u38 38)⟩,⟨Z1536,Z7533,Z1536,Z1536⟩,(R u37 Z2710 37),Z3833⟩,⟨⟨Z691,(R (R (R Z6761 u10 10) u68 68) u74 74),Z691,Z691⟩,⟨(R (R u37 Z1888 37) u38 38),Z7836,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,(R u57 (R u27 Z3012 27) 57),Z5124⟩,⟨⟨Z985,(R Z6960 u85 85),Z985,Z985⟩,(R u44 Z2239 44),Z3275,Z5591⟩,⟨⟨(R Z1356 u74 74),(R (R Z7205 u10 10) u74 74),(R Z1356 u74 74),(R Z1356 u74 74)⟩,Z2547,Z3538,(R (R (R Z5964 u10 10) u68 68) u74 74)⟩⟩,⟨⟨⟨(R u65 Z447 65),Z6570,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u27 Z1570 27),(R Z7595 u85 85),(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2827,Z3881⟩,⟨⟨Z761,(R Z6837 u68 68),Z761,Z761⟩,(R u37 Z1970 37),(R u57 Z3111 57),(R Z5210 u22 22)⟩,⟨⟨(R Z1063 u22 22),Z7005,(R Z1063 u22 22),(R Z1063 u22 22)⟩,(R Z2353 u38 38),Z3313,(R Z5734 u120 120)⟩,⟨⟨(R u91 Z1388 91),(R (R Z7248 u10 10) u74 74),(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2582,Z3637,Z6077⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z6204 u10 10) u74 74),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z1430 91),(R (R Z7271 u10 10) u74 74),(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2642,Z3727⟩,⟨⟨(R (R (R Z612 u68 68) u74 74) u80 80),(R (R Z6718 u68 68) u85 85),(R (R (R Z612 u68 68) u74 74) u80 80),(R (R (R Z612 u68 68) u74 74) u80 80)⟩,⟨(R Z1655 u80 80),Z7742,(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u57 Z2928 57),(R Z5002 u36 36)⟩,⟨⟨(R u65 Z866 65),Z6893,(R u65 Z866 65),(R u65 Z866 65)⟩,(R u44 Z2128 44),Z3199,Z5400⟩,⟨⟨(R u88 Z1180 88),(R (R Z7044 u10 10) u74 74),(R u88 Z1180 88),(R u88 Z1180 88)⟩,(R u44 Z2436 44),Z3378,(R Z5778 u36 36)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6273,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1507,Z7364,Z1507,Z1507⟩,Z2683,Z3799⟩,⟨⟨(R (R Z668 u69 69) u109 109),(R Z6745 u68 68),(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨(R (R Z1814 u97 97) u103 103),Z7787,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,(R u57 Z2948 57),Z5039⟩,⟨⟨Z932,(R (R Z6916 u10 10) u74 74),Z932,Z932⟩,(R Z2219 u108 108),Z3258,Z5509⟩,⟨⟨(R u57 (R u27 Z1258 27) 57),Z7134,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R u16 Z2455 16),Z3489,Z5850⟩⟩,⟨⟨⟨(R Z323 u8 8),(R Z6433 u85 85),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1545,Z7538,Z1545,Z1545⟩,Z2755,Z3841⟩,⟨⟨Z717,(R Z6770 u68 68),Z717,Z717⟩,(R u102 (R u101 Z1935 101) 102),(R u121 (R u91 Z3038 91) 121),Z5135⟩,⟨⟨Z1003,(R Z6967 u85 85),Z1003,Z1003⟩,(R u44 (R Z2249 u36 36) 44),Z3279,Z5601⟩,⟨⟨(R u27 Z1367 27),(R (R (R Z7217 u10 10) u74 74) u85 85),(R u27 Z1367 27),(R u27 Z1367 27)⟩,Z2554,Z3574,(R Z6021 u68 68)⟩⟩,⟨⟨⟨(R u27 Z531 27),Z6611,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1586 91),(R Z7604 u85 85),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R (R (R Z2855 u103 103) u117 117) u120 120),Z4395⟩,⟨⟨Z770,(R Z6843 u68 68),Z770,Z770⟩,(R u37 Z1974 37),(R u121 Z3144 121),(R Z5294 u120 120)⟩,⟨⟨(R u88 Z1132 88),Z7011,(R u88 Z1132 88),(R u88 Z1132 88)⟩,(R Z2378 u109 109),Z3317,(R Z5747 u120 120)⟩,⟨⟨(R u27 Z1395 27),(R (R Z7253 u10 10) u74 74),(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2589,Z3644,Z6087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),(R (R Z6218 u10 10) u74 74),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1456,(R (R Z7283 u10 10) u74 74),Z1456,Z1456⟩,Z2651,Z3746⟩,⟨⟨(R (R (R Z616 u68 68) u80 80) u108 108),(R Z6723 u68 68),(R (R (R Z616 u68 68) u80 80) u108 108),(R (R (R Z616 u68 68) u80 80) u108 108)⟩,⟨Z1712,Z7755,Z1712,Z1712⟩,(R u121 Z2933 121),(R Z5013 u36 36)⟩,⟨⟨(R (R Z908 u2 2) u22 22),Z6898,(R (R Z908 u2 2) u22 22),(R (R Z908 u2 2) u22 22)⟩,(R (R Z2166 u74 74) u108 108),Z3205,(R Z5443 u22 22)⟩,⟨⟨(R u88 Z1184 88),(R (R Z7050 u10 10) u74 74),(R u88 Z1184 88),(R u88 Z1184 88)⟩,(R u44 Z2441 44),Z3386,(R (R Z5785 u36 36) u120 120)⟩⟩,⟨⟨⟨(R (R (R Z167 u2 2) u8 8) u36 36),(R Z6349 u85 85),(R (R (R Z167 u2 2) u8 8) u36 36),(R (R (R Z167 u2 2) u8 8) u36 36)⟩,⟨(R Z1521 u22 22),Z7385,(R Z1521 u22 22),(R Z1521 u22 22)⟩,(R Z2695 u120 120),Z3817⟩,⟨⟨(R u16 Z673 16),(R (R (R (R Z6751 u10 10) u68 68) u74 74) u85 85),(R u16 Z673 16),(R u16 Z673 16)⟩,⟨Z1850,Z7805,Z1850,Z1850⟩,(R u121 Z2974 121),(R Z5090 u22 22)⟩,⟨⟨Z936,Z6929,Z936,Z936⟩,(R u44 Z2224 44),Z3263,(R Z5544 u36 36)⟩,⟨⟨(R u121 (R u91 Z1284 91) 121),Z7161,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R Z2485 u80 80),Z3508,(R Z5874 u68 68)⟩⟩,⟨⟨⟨(R (R Z352 u69 69) u103 103),Z6509,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨Z1550,Z7555,Z1550,Z1550⟩,(R (R Z2777 u22 22) u38 38),Z3861⟩,⟨⟨(R Z722 u74 74),(R Z6796 u68 68),(R Z722 u74 74),(R Z722 u74 74)⟩,(R u102 (R u101 Z1939 101) 102),Z3074,(R Z5156 u36 36)⟩,⟨⟨(R u88 Z1016 88),Z6995,(R u88 Z1016 88),(R u88 Z1016 88)⟩,(R u37 Z2290 37),Z3283,Z5656⟩,⟨⟨(R u91 Z1378 91),(R (R (R Z7224 u10 10) u74 74) u85 85),(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2561,Z3613,(R (R Z6034 u10 10) u74 74)⟩⟩,⟨⟨⟨(R u91 Z546 91),Z6653,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1597 91),(R Z7621 u85 85),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2861,(R Z4942 u36 36)⟩,⟨⟨(R u16 Z783 16),(R Z6847 u68 68),(R u16 Z783 16),(R u16 Z783 16)⟩,(R (R (R Z2034 u8 8) u36 36) u38 38),Z3174,(R Z5375 u36 36)⟩,⟨⟨(R u88 Z1137 88),Z7015,(R u88 Z1137 88),(R u88 Z1137 88)⟩,Z2400,Z3327,Z5751⟩,⟨⟨(R u27 Z1401 27),(R (R Z7257 u10 10) u74 74),(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2594,Z3661,Z6095⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16064 ok16064)
