import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s19260 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 6936615357632695353352) (lf 57349) (lf 57349)) (lf 12617883812) (lf 138553499222172) (lf 3293515)) (node (node (lf 147336437276676) (lf 12616957964) (lf 147336437276676) (lf 147336437276676)) (lf 1515671) (lf 1639378441600868452) (lf 125354526933016)) (node (node (lf 10805780629) (lf 891794094777991188) (lf 10805780629) (lf 10805780629)) (lf 35738222010417) (lf 17249050869) (lf 8412616109902717845544)) (node (node (lf 10625756967207516209176) (lf 12617023548) (lf 10625756967207516209176) (lf 10625756967207516209176)) (lf 5302181903) (lf 3227925) (lf 98417028988960))) (node (node (node (lf 1089541) (lf 103363220307976) (lf 1089541) (lf 1089541)) (lf 11745419407) (lf 1843297) (lf 3490135)) (node (node (lf 46730922074131) (lf 14898937868) (lf 46730922074131) (lf 46730922074131)) (lf 12416622761) (lf 1007735) (lf 11678351406)) (node (node (lf 2214830101) (lf 7305757417884556427296) (lf 2214830101) (lf 2214830101)) (lf 141300197728433) (lf 70927023808609) (lf 9371954901322555981888)) (node (node (lf 10773348921001831055364) (lf 7248412740) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 102157552558725185994768402) (lf 3326245) (lf 103366106382396))) (node (node (node (lf 1543577607) (lf 720654007852449804) (lf 1543577607) (lf 1543577607)) (lf 1080969475564880044) (lf 17248821409) (lf 3506535)) (node (node (lf 2080579607) (lf 738668408778031118) (lf 2080579607) (lf 2080579607)) (lf 35738221977629) (lf 7852433461) (lf 139649654702126)) (node (node (lf 2214846479) (lf 792723698934480932) (lf 2214846479) (lf 2214846479)) (lf 11953868501719538221060) (lf 141303956250849) (lf 98415418376200)) (node (node (lf 6912548903) (lf 122053039210576) (lf 6912548903) (lf 6912548903)) (lf 14967038151) (lf 3309873) (lf 655411))) (node (node (node (lf 1122313) (lf 87965493886988) (lf 1122313) (lf 1122313)) (lf 93091568007182266614972436) (lf 134155788370084) (lf 3473785)) (node (node (lf 18143619768329) (lf 891790796914212878) (lf 18143619768329) (lf 18143619768329)) (lf 4362592315) (lf 1693419988264583224) (lf 131956697071716)) (node (node (lf 999887088878010510) (lf 140748495257636) (lf 999887088878010510) (lf 999887088878010510)) (lf 40136939708425) (lf 3178761) (lf 2023436)) (node (lf 97318121824421) (lf 1008923978503880856) (lf 3473729) (lf 17180917879)))) (node (node (node (node (lf 155655) (lf 9445372551661757775880) (lf 155655) (lf 155655)) (lf 4228259887) (lf 53332690034719) (lf 3244369)) (node (node (lf 1216014783430647814) (lf 557068) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 1564823) (lf 17114652847) (lf 109961632350236)) (node (node (lf 101715631349897) (lf 108861583835156) (lf 101715631349897) (lf 101715631349897)) (lf 70922862567457) (lf 1153060609606975676) (lf 1116998272247857216)) (node (node (lf 1008911880453079192) (lf 891816087560699964) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 62128917192783) (lf 3522841) (lf 11006271524))) (node (node (node (lf 4630585349) (lf 8191246156226359771144) (lf 4630585349) (lf 4630585349)) (lf 35737416622121) (lf 70925010214945) (lf 3408225)) (node (node (lf 46732801187861) (lf 17180917772) (lf 46732801187861) (lf 46732801187861)) (lf 12416524441) (lf 2007267) (lf 14228488276)) (node (node (lf 4093878293) (lf 10737975328) (lf 4093878293) (lf 4093878293)) (lf 141300197695649) (lf 70927023611969) (lf 8855464099248444571744)) (node (node (lf 99517413499043) (lf 884804) (lf 99517413499043) (lf 99517413499043)) (lf 46734814781461) (lf 3457321) (lf 557107))) (node (node (node (lf 2617368583) (lf 891790796242665484) (lf 2617368583) (lf 2617368583)) (lf 483379) (lf 6778806307) (lf 3260781)) (node (node (lf 10671562903) (lf 7305703364793423233038) (lf 10671562903) (lf 10671562903)) (lf 11658900736126696767516) (lf 16443547861) (lf 123158187999296)) (node (node (lf 6375596047) (lf 891802890871013412) (lf 6375596047) (lf 6375596047)) (lf 98531217821735768226848834) (lf 9482770506746634698944) (lf 96765009592332)) (node (node (lf 8486285992611741450374) (lf 140746079174736) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 9076798001593970114710) (lf 3473717) (lf 140746078945331))) (node (node (node (lf 9740205152082650513412) (lf 87968178241548) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 103915996881045) (lf 15504007367) (lf 3375485)) (node (node (lf 31338296188937) (lf 999877188910710798) (lf 31338296188937) (lf 31338296188937)) (lf 4228243487) (lf 8389615707) (lf 8412616101106624823320)) (node (node (lf 1318945) (lf 999895880608284720) (lf 1318945) (lf 1318945)) (lf 1477224663142154248) (lf 3326217) (lf 891790799531458574)) (node (lf 97318121808009) (lf 1117015867118911640) (lf 3227973) (lf 720650709317550088)))) (node (node (node (node (lf 9518817198302440767492) (lf 720650712538939400) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3154436111) (lf 105784551419033653416149022) (lf 3227987)) (node (node (lf 11678113926) (lf 999907975236206604) (lf 11678113926) (lf 11678113926)) (lf 3825639465) (lf 139654084739246) (lf 138548935098396)) (node (node (lf 6789122479188201341064) (lf 122055723565076) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 106115691421857) (lf 14093884496544902398014) (lf 1080987067414872160)) (node (node (lf 319523) (lf 140750105870396) (lf 319523) (lf 319523)) (lf 1513271052884099144) (lf 3326235) (lf 96762392371248))) (node (node (node (lf 4630683653) (lf 999873890375827464) (lf 4630683653) (lf 4630683653)) (lf 1369155862660497448) (lf 1843423) (lf 3309923)) (node (node (lf 83418980840616371656237060) (lf 666610814739972110) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (lf 499771) (lf 9224480056518695862450) (lf 16912842876)) (node (node (lf 33537050976269) (lf 891800694397911072) (lf 33537050976269) (lf 33537050976269)) (lf 9445602264933327044768) (lf 70926621089889) (lf 74770213339144)) (node (node (lf 6641602578041397330052) (lf 108858899562566) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 14295916693) (lf 3195179) (lf 12013371460))) (node (node (node (lf 10134560903) (lf 78072573444108) (lf 10134560903) (lf 10134560903)) (lf 1532083) (lf 59930162520101) (lf 3482023)) (node (node (lf 14429642899) (lf 7305757407988951777294) (lf 14429642899) (lf 14429642899)) (lf 139101174472877) (lf 974951) (lf 125357748158536)) (node (node (lf 88521357582479) (lf 891802891542118436) (lf 88521357582479) (lf 88521357582479)) (lf 98531217821735768159698950) (lf 3195139) (lf 12013142028)) (node (lf 26940786647049) (lf 14430150809) (lf 3424567) (lf 16577708126))) (node (node (node (lf 900803497552822404) (lf 999889283538255884) (lf 900803497552822404) (lf 900803497552822404)) (lf 9002857885867424759972) (lf 893035) (lf 3539325)) (node (node (lf 10330428900450345582600) (lf 122055320911886) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 12819325087) (lf 17114833147) (lf 1080958479038808092)) (node (node (lf 53330676293663) (lf 999895880608383024) (lf 53330676293663) (lf 53330676293663)) (lf 745551) (lf 3260685) (lf 1153019920428040206)) (node (lf 163831125229602) (lf 745555) (lf 3211591) (lf 891787497707765768)))) (node (node (node (node (lf 1204359) (lf 90169080578056) (lf 1204359) (lf 1204359)) (lf 11879702695) (lf 123160269340830) (lf 3539285)) (node (node (lf 172051) (lf 122052099571724) (lf 172051) (lf 172051)) (lf 4362543129) (lf 62129722499121) (lf 125354929586206)) (node (node (lf 1270064574955225106) (lf 792721499911225376) (lf 1270064574955225106) (lf 1270064574955225106)) (lf 141300197744801) (lf 17114816735) (lf 8855464075059188760628)) (node (node (lf 1351717) (lf 108858899480644) (lf 1351717) (lf 1351717)) (lf 6107603027) (lf 3293473) (lf 11812134960))) (node (node (node (lf 11074183301) (lf 122054918258696) (lf 11074183301) (lf 11074183301)) (lf 132503030833321) (lf 15101321377) (lf 3506533)) (node (node (lf 7822230218758660702340) (lf 720654010268516366) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1548349) (lf 8389566565) (lf 123156980039726)) (node (node (lf 12684861589) (lf 1153009474127659040) (lf 12684861589) (lf 12684861589)) (lf 680003) (lf 141304358904001) (lf 891811141637423112)) (node (node (lf 8412526040113556504708) (lf 13288439878) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1761367) (lf 3440943) (lf 16577511494))) (node (node (node (lf 11208351879) (lf 891794094777597964) (lf 11208351879) (lf 11208351879)) (lf 33538930286613) (lf 64328208785445) (lf 3506547)) (node (node (lf 7895918115861830975622) (lf 999877188910612494) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 9298023808194401697964) (lf 2023655) (lf 131955757547606)) (node (node (lf 122608365609119) (lf 90167201890340) (lf 122608365609119) (lf 122608365609119)) (lf 1035945575462789254) (lf 3416479) (lf 135804584968204)) (node (lf 10920724719606218145828) (lf 15101239497) (lf 3309885) (lf 974956))) (node (node (node (lf 900812294652502148) (lf 999895880608120844) (lf 900812294652502148) (lf 900812294652502148)) (lf 974871) (lf 68727060930661) (lf 3473791)) (node (node (lf 10805780631) (lf 7305649324896429572116) (lf 10805780631) (lf 10805780631)) (lf 35738356260913) (lf 14020102025499227619388) (lf 9298167905236374257692)) (node (node (lf 10625612834976808796184) (lf 999895881548021808) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 5436465223) (lf 3211535) (lf 98416223682580)) (node (lf 103915728511141) (lf 2072789) (lf 3162443) (lf 74774038544392))))) (node (node (node (node (node (lf 155653) (lf 8190993954647226564616) (lf 155653) (lf 155653)) (lf 103365905588388) (lf 1826911) (lf 3342667)) (node (node (lf 1171471) (lf 108856349327372) (lf 1171471) (lf 1171471)) (lf 1564851) (lf 17114734823) (lf 131951596797976)) (node (node (lf 101715094446217) (lf 81369229721620) (lf 101715094446217) (lf 101715094446217)) (lf 35738222010401) (lf 141304224719037) (lf 9150485872852442087464)) (node (node (lf 1008894837821505688) (lf 891816085681651772) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 6375989263) (lf 3375385) (lf 98417297096740))) (node (node (node (lf 872488965) (lf 891787497708224520) (lf 872488965) (lf 872488965)) (lf 12819226767) (lf 70925010329681) (lf 3162463)) (node (node (lf 29139004497941) (lf 122053039210508) (lf 29139004497941) (lf 29139004497941)) (lf 12416622745) (lf 974931) (lf 12483657786)) (node (node (lf 2214830093) (lf 891800691847757856) (lf 2214830093) (lf 2214830093)) (lf 141300197728417) (lf 70927023808577) (lf 9372062987713613070400)) (node (node (lf 10773348927598900822020) (lf 140746078945348) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 14430134419) (lf 3375401) (lf 108863664209988))) (node (node (node (lf 2617319431) (lf 738668406630367244) (lf 2617319431) (lf 2617319431)) (lf 1080969475564880040) (lf 17248821409) (lf 3178861)) (node (node (lf 5838675991) (lf 738668409583337486) (lf 5838675991) (lf 5838675991)) (lf 68723839311901) (lf 16980582645) (lf 109963242962996)) (node (node (lf 6375612447) (lf 7305703376888051138596) (lf 6375612447) (lf 6375612447)) (lf 11953940559313576148996) (lf 141303419248833) (lf 98415820259340)) (node (node (lf 6912598055) (lf 1153043558988234832) (lf 6912598055) (lf 6912598055)) (lf 14967038103) (lf 3326257) (lf 1466448))) (node (node (node (lf 40134926082057) (lf 891800691847462924) (lf 40134926082057) (lf 40134926082057)) (lf 103916265447589) (lf 16376438948) (lf 3539321)) (node (node (lf 18143619751945) (lf 108861181181966) (lf 18143619751945) (lf 18143619751945)) (lf 4362592303) (lf 16712114361) (lf 139654083887216)) (node (node (lf 999903581619609750) (lf 103365904662576) (lf 999903581619609750) (lf 999903581619609750)) (lf 44535120453641) (lf 3211529) (lf 12013371404)) (node (lf 92919941079177) (lf 1117015867253227672) (lf 3547567) (lf 17181892736)))) (node (node (node (node (lf 286727) (lf 81372987424776) (lf 286727) (lf 286727)) (lf 3288719375) (lf 53332690001951) (lf 3260753)) (node (node (lf 1216014783430770703) (lf 7248314380) (lf 1216014783430770703) (lf 1216014783430770703)) (lf 9076653869361316282518) (lf 17047617766) (lf 123155772080156)) (node (node (lf 10805780617) (lf 999880487445594132) (lf 10805780617) (lf 10805780617)) (lf 70922862469153) (lf 2089087) (lf 1026930677746794568)) (node (node (lf 1008911880453062808) (lf 12617121852) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 62128917192777) (lf 3162395) (lf 12013830180))) (node (node (node (lf 1409392645) (lf 108860778528776) (lf 1409392645) (lf 1409392645)) (lf 62125695688745) (lf 1585337444088922192) (lf 3490145)) (node (node (lf 83417800140907063963435012) (lf 140746079174668) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 16711622825) (lf 2007219) (lf 15033794656)) (node (node (lf 4093878285) (lf 1153009474127560736) (lf 4093878285) (lf 4093878285)) (lf 141300197630113) (lf 70926889590881) (lf 9372063005305799114848)) (node (node (lf 99517413531813) (lf 17180917828) (lf 99517413531813) (lf 99517413531813)) (lf 64327135043605) (lf 3506473) (lf 1466436))) (node (node (node (lf 4764852231) (lf 78070694395916) (lf 4764852231) (lf 4764852231)) (lf 417827) (lf 106993846205060452603936802) (lf 3309933)) (node (node (lf 10268893319) (lf 8191147080333092323342) (lf 10268893319) (lf 10268893319)) (lf 11658900734477227950108) (lf 16443547829) (lf 136352327729216)) (node (node (lf 52228882882575) (lf 90165322743844) (lf 52228882882575) (lf 52228882882575)) (lf 98530627489893313900199942) (lf 9482770504547611443392) (lf 12013043724)) (node (node (lf 1384489) (lf 14899052638) (lf 1384489) (lf 1384489)) (lf 15101255893) (lf 3522869) (lf 140746079264848))) (node (node (node (lf 9740205152083657170950) (lf 1153009474127265804) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 134702859460773) (lf 15503777959) (lf 3391869)) (node (node (lf 10330320810210796666888) (lf 9530114062) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 8523341871) (lf 8389615675) (lf 8855464059666025971736)) (node (node (lf 18144022470681) (lf 11811717168) (lf 18144022470681) (lf 18144022470681)) (lf 13490512009) (lf 3178765) (lf 9529876494)) (node (lf 101716168319113) (lf 6376087635) (lf 3293509) (lf 738665108095467528)))) (node (node (node (node (lf 1106053) (lf 8191075019440519381000) (lf 1106053) (lf 1106053)) (lf 4228243471) (lf 140202833862815) (lf 3375445)) (node (node (lf 11678236815) (lf 13288128524) (lf 11678236815) (lf 11678236815)) (lf 3825639449) (lf 1974385) (lf 92369580261406)) (node (node (lf 3959676957) (lf 9932996628) (lf 3959676957) (lf 3959676957)) (lf 141300197744829) (lf 17249067231) (lf 1080989266438127716)) (node (node (lf 811043) (lf 108857020432452) (lf 811043) (lf 811043)) (lf 1513271053890756686) (lf 3440927) (lf 96765009854512))) (node (node (node (lf 4630814725) (lf 9127460872) (lf 4630814725) (lf 4630814725)) (lf 1369155863667154990) (lf 17248821471) (lf 3375461)) (node (node (lf 6641530511650192507012) (lf 666610815545278478) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 516155) (lf 8389599349) (lf 98967723868206)) (node (node (lf 103914654638229) (lf 999887084515360800) (lf 103914654638229) (lf 103914654638229)) (lf 9445602263833815416992) (lf 70926621089857) (lf 98415417589768)) (node (node (lf 8412526040113757855906) (lf 1153030364848586822) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 2007253) (lf 3244331) (lf 140749501890628))) (node (node (node (lf 11208302727) (lf 1152999578522468364) (lf 11208302727) (lf 11208302727)) (lf 1466531) (lf 64328745918533) (lf 3359091)) (node (node (lf 10671546503) (lf 103363622961166) (lf 10671546503) (lf 10671546503)) (lf 139100905971885) (lf 974935) (lf 131954818023496)) (node (node (lf 122606352326807) (lf 108862657576996) (lf 122606352326807) (lf 122606352326807)) (lf 126458200129735) (lf 3252619) (lf 16576544780)) (node (lf 31338833158153) (lf 15101255833) (lf 3473719) (lf 122057804054622))) (node (node (node (lf 900812293645844612) (lf 11006148620) (lf 900812293645844612) (lf 900812293645844612)) (lf 9002857885867424759956) (lf 876643) (lf 3359103)) (node (node (lf 84122774184073) (lf 9530343438) (lf 84122774184073) (lf 84122774184073)) (lf 12819226783) (lf 2072701) (lf 1116987276057837596)) (node (node (lf 53328528777241) (lf 11811815472) (lf 53328528777241) (lf 53328528777241)) (lf 876623) (lf 3293453) (lf 98416223354900)) (node (lf 163834346455074) (lf 1007707) (lf 3227975) (lf 74772159496200)))) (node (node (node (node (lf 1335431) (lf 792708305771692040) (lf 1335431) (lf 1335431)) (lf 105015240155279) (lf 139653010940062) (lf 3359063)) (node (node (lf 10134659219) (lf 655372) (lf 10134659219) (lf 10134659219)) (lf 3825541145) (lf 70926083956785) (lf 131951999451166)) (node (node (lf 1270064576834289692) (lf 792721500716531744) (lf 1270064576834289692) (lf 1270064576834289692)) (lf 106115557171361) (lf 17114587327) (lf 8412616123096857378880)) (node (node (lf 55528088969251) (lf 1153030364848504900) (lf 55528088969251) (lf 55528088969251)) (lf 5704933395) (lf 3326241) (lf 16577331248))) (node (node (node (lf 90169886703749) (lf 999873891315466248) (lf 90169886703749) (lf 90169886703749)) (lf 132504104607917) (lf 141302345490593) (lf 3359079)) (node (node (lf 7822230220957683957892) (lf 720654011073822734) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 35738222026805) (lf 8389566517) (lf 131953073193006)) (node (node (lf 103364831715476) (lf 122056528871456) (lf 103364831715476) (lf 103364831715476)) (lf 811075) (lf 141304224751809) (lf 999897532694511624)) (node (node (lf 8412526040113757855876) (lf 140750776959046) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 12618104422856248672278) (lf 3457327) (lf 108863664521286))) (node (node (node (lf 13355835527) (lf 81369229328396) (lf 13355835527) (lf 13355835527)) (lf 33538661720085) (lf 13134604257418382426148) (lf 3252619)) (node (node (lf 1253401) (lf 9530015758) (lf 1253401) (lf 1253401)) (lf 9298023808194401697948) (lf 2023639) (lf 125359358771296)) (node (node (lf 122606218043535) (lf 1153011673150914596) (lf 122606218043535) (lf 122606218043535)) (lf 126458200121478) (lf 3514795) (lf 417804)) (node (lf 10920688686960707141640) (lf 16711852233) (lf 3350935) (lf 2023532))) (node (node (node (lf 147336437276676) (lf 11811553292) (lf 147336437276676) (lf 147336437276676)) (lf 93696104730989123072213014) (lf 1639371844329750628) (lf 3309953)) (node (node (lf 10268893321) (lf 90169885884436) (lf 10268893321) (lf 10268893321)) (lf 35738356260897) (lf 17249050875) (lf 9371954881531346681884)) (node (node (lf 10625756950164884652056) (lf 11812044848) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 6376005711) (lf 3244303) (lf 10737836064)) (node (lf 103365905588388) (lf 1745053) (lf 3195211) (lf 1152996279987568648))))) (node (node (node (node (node (lf 286725) (lf 78074452492296) (lf 286725) (lf 286725)) (lf 1433647) (lf 53332690034775) (lf 3178833)) (node (node (lf 1215997190170861574) (lf 5369266188) (lf 1215997190170861574) (lf 1215997190170861574)) (lf 1466535) (lf 16175128751) (lf 86871887822876)) (node (node (lf 10268876937) (lf 9932668948) (lf 10268876937) (lf 10268876937)) (lf 35738221944865) (lf 17249050813) (lf 1144009974407479342)) (node (node (lf 8265006124671624773784) (lf 8191246184813662093372) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 53331750412361) (lf 3408153) (lf 891811143516471332))) (node (node (node (lf 1409359877) (lf 9127362568) (lf 1409359877) (lf 1409359877)) (lf 855780697969049742) (lf 53332689952801) (lf 3211615)) (node (node (lf 46731190542357) (lf 1153043558988234764) (lf 46731190542357) (lf 46731190542357)) (lf 16711622837) (lf 811091) (lf 12886310976)) (node (node (lf 4093911069) (lf 87966299488288) (lf 4093911069) (lf 4093911069)) (lf 106115288670369) (lf 70927023743073) (lf 9150611991234194735176)) (node (node (lf 10773348927599102173188) (lf 14898937924) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 117661972979858) (lf 3408169) (lf 135802974158916))) (node (node (node (lf 4764803079) (lf 792711602964119564) (lf 4764803079) (lf 4764803079)) (lf 1080969475564863656) (lf 6913040483) (lf 3195245)) (node (node (lf 2080563219) (lf 90169483231246) (lf 2080563219) (lf 2080563219)) (lf 68723570810909) (lf 16712114357) (lf 125356405981236)) (node (node (lf 18144022421519) (lf 96768029491236) (lf 18144022421519) (lf 18144022421519)) (lf 11953940565910645915652) (lf 9482770506747171700960) (lf 81371846574092)) (node (node (lf 15503532199) (lf 884816) (lf 15503532199) (lf 15503532199)) (lf 14430036119) (lf 3375413) (lf 974928))) (node (node (node (lf 9740061028098481635332) (lf 87966299193356) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 103916265447573) (lf 1892455) (lf 3187075)) (node (node (lf 31338296188949) (lf 891790798793261070) (lf 31338296188949) (lf 31338296188949)) (lf 4228341807) (lf 17249018041) (lf 6862891440528599253016)) (node (node (lf 999903581619609742) (lf 891809487940780080) (lf 999903581619609742) (lf 999903581619609742)) (lf 44535120437257) (lf 3227913) (lf 140749501890572)) (node (lf 97318121824393) (lf 1117010369560772760) (lf 3178821) (lf 140749501890668)))) (node (node (node (node (lf 286739) (lf 6936696422425988169736) (lf 286739) (lf 286739)) (lf 26941189316623) (lf 69825498701855) (lf 3293521)) (node (node (lf 9961593105864873598982) (lf 140746078846988) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 1515577) (lf 16108011694) (lf 131951865233436)) (node (node (lf 12416458905) (lf 9932767252) (lf 12416458905) (lf 12416458905)) (lf 96718788228421268288241712) (lf 115457138711704186634616894) (lf 1117002670294368328)) (node (node (lf 1335331) (lf 122058407919676) (lf 1335331) (lf 1335331)) (lf 12396716473473078771784) (lf 3195163) (lf 11006828580))) (node (node (node (lf 2483134469) (lf 891787500258377736) (lf 2483134469) (lf 2483134469)) (lf 62126769446953) (lf 1585320401457250336) (lf 3514795)) (node (node (lf 83418980732527781374738436) (lf 6493920524759159963662) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1531963) (lf 2023651) (lf 15302230116)) (node (node (lf 18143888187405) (lf 891800692518862880) (lf 18143888187405) (lf 18143888187405)) (lf 9445602264933595545776) (lf 70926889525345) (lf 9372081019704308629600)) (node (node (lf 95119098552453) (lf 999907975236288582) (lf 95119098552453) (lf 95119098552453)) (lf 1531287650685304852) (lf 3522857) (lf 974916))) (node (node (node (lf 4764917767) (lf 999877188910170124) (lf 4764917767) (lf 4764917767)) (lf 417811) (lf 1876069) (lf 3342701)) (node (node (lf 14429659287) (lf 96766553096206) (lf 14429659287) (lf 14429659287)) (lf 11658900736126696718364) (lf 991351) (lf 139650862661696)) (node (node (lf 52231030431759) (lf 11006410788) (lf 52231030431759) (lf 52231030431759)) (lf 98531217785703672605851654) (lf 9482761497348356702400) (lf 108863664209932)) (node (node (lf 22542605918217) (lf 140752387571806) (lf 22542605918217) (lf 22542605918217)) (lf 14430150857) (lf 3359031) (lf 14898937907))) (node (node (node (lf 9740205152083657170948) (lf 891802890870751244) (lf 9740205152083657170948) (lf 9740205152083657170948)) (lf 134702859460757) (lf 7315742819) (lf 3416479)) (node (node (lf 10330428900450345598996) (lf 78072573984782) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 12953575583) (lf 8523833403) (lf 864785696924631068)) (node (node (lf 53328528793629) (lf 96764271558704) (lf 53328528793629) (lf 53328528793629)) (lf 13490503816) (lf 3195149) (lf 12013649934)) (node (lf 101716705222793) (lf 8255168603) (lf 3342661) (lf 846751500762972168)))) (node (node (node (node (lf 1204357) (lf 87970057289736) (lf 1204357) (lf 1204357)) (lf 11142112670088899641358) (lf 140202699579551) (lf 3391829)) (node (node (lf 95668115988614) (lf 108858899480588) (lf 95668115988614) (lf 95668115988614)) (lf 8120639541) (lf 70926084186193) (lf 11544018974)) (node (node (lf 6107389981) (lf 140747421515796) (lf 6107389981) (lf 6107389981)) (lf 106115691323553) (lf 17249067199) (lf 8412616113201252728878)) (node (node (lf 11208532131) (lf 999907975236206660) (lf 11208532131) (lf 11208532131)) (lf 1513271053890756680) (lf 3211553) (lf 11811577904))) (node (node (node (lf 10000343173) (lf 74774039101448) (lf 10000343173) (lf 10000343173)) (lf 1369155863667154984) (lf 15101321377) (lf 3391845)) (node (node (lf 7822122132367603810436) (lf 81373390077966) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1007675) (lf 8121131109) (lf 102266258800686)) (node (node (lf 10805813397) (lf 10738073632) (lf 10805813397) (lf 10805813397)) (lf 565315) (lf 70926084087873) (lf 74774776741896)) (node (node (lf 8412490009117514285188) (lf 122059079008326) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1745045) (lf 3260715) (lf 135802974240838))) (node (node (node (lf 13355786375) (lf 846758097832804364) (lf 13355786375) (lf 13355786375)) (lf 1466515) (lf 64328745918501) (lf 3391859)) (node (node (lf 14429708439) (lf 891790796243107854) (lf 14429708439) (lf 14429708439)) (lf 139100905906333) (lf 2040055) (lf 139651399532616)) (node (node (lf 105014166282383) (lf 891802893421166628) (lf 105014166282383) (lf 105014166282383)) (lf 117661167575174) (lf 3318163) (lf 122052099334156)) (node (lf 31339370061833) (lf 16711868617) (lf 3506487) (lf 884787))) (node (node (node (lf 7379454317793297612932) (lf 96761587040268) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 9002839869819446395028) (lf 62129722712165) (lf 3383707)) (node (node (lf 10268893333) (lf 140747018862606) (lf 10268893333) (lf 10268893333)) (lf 17114325151) (lf 68727732019261) (lf 8265096193911231774748)) (node (node (lf 53330676293661) (lf 96764271657008) (lf 53330676293661) (lf 53330676293661)) (lf 876635) (lf 3326221) (lf 12013699092)) (node (lf 163834346553390) (lf 2072801) (lf 3457353) (lf 999873890375270408)))) (node (node (node (node (lf 1335443) (lf 96766150443016) (lf 1335443) (lf 1335443)) (lf 12819243183) (lf 1144037465621446814) (lf 3408215)) (node (node (lf 14161191059) (lf 7248412684) (lf 14161191059) (lf 14161191059)) (lf 8120639529) (lf 17248952497) (lf 138549069316126)) (node (node (lf 1270064576834273298) (lf 96767761055776) (lf 1270064576834273298) (lf 1270064576834273298)) (lf 141300197728441) (lf 2105473) (lf 8412724209487914467392)) (node (node (lf 55528894308389) (lf 122052099571780) (lf 55528894308389) (lf 55528894308389)) (lf 6107619411) (lf 3227941) (lf 103366106054716))) (node (node (node (lf 1105927) (lf 9127690248) (lf 1105927) (lf 1105927)) (lf 864788446912544936) (lf 2105569) (lf 3408231)) (node (node (lf 7822230220957885309060) (lf 87970459942926) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 68723839311931) (lf 7852564565) (lf 136351119769646)) (node (node (lf 1302559) (lf 10738303008) (lf 1302559) (lf 1302559)) (lf 55531042054213) (lf 141304224686305) (lf 12013600776)) (node (node (lf 2751782947) (lf 1153030364848816198) (lf 2751782947) (lf 2751782947)) (lf 14967038163) (lf 3178801) (lf 122052099571763))) (node (node (node (lf 13355901063) (lf 9932275724) (lf 13355901063) (lf 13355901063)) (lf 93091568025198314593337380) (lf 16376439010) (lf 3408249)) (node (node (lf 18143619768341) (lf 78072573886478) (lf 18143619768341) (lf 18143619768341)) (lf 9298023808194401632412) (lf 1693423836756623476) (lf 131956428636256)) (node (node (lf 122608365592719) (lf 122056797306916) (lf 122608365592719) (lf 122608365592719)) (lf 1646665) (lf 3547567) (lf 1466380)) (node (lf 10920724715757726105608) (lf 16711852185) (lf 3408193) (lf 17180917811))) (node (node (node (lf 17985282052) (lf 96764271394828) (lf 17985282052) (lf 17985282052)) (lf 1515699) (lf 1639378441600868458) (lf 109961363914776)) (node (node (lf 88520954912905) (lf 96766955749396) (lf 88520954912905) (lf 88520954912905)) (lf 70922862583869) (lf 141304224768189) (lf 8855464061865049227292)) (node (node (lf 10625756967207516225564) (lf 140749300564016) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 5436465167) (lf 3293455) (lf 12013797408)) (node (lf 11812577444) (lf 16980287645) (lf 3244363) (lf 5903597689503081414664))))) (node (node (node (node (node (lf 548869) (lf 639585921125171208) (lf 548869) (lf 548869)) (lf 3288719399) (lf 69825498701915) (lf 3211601)) (node (node (lf 1216014782356905990) (lf 122052099473420) (lf 1216014782356905990) (lf 1216014782356905990)) (lf 1466519) (lf 17114734767) (lf 105563585773596)) (node (node (lf 12416393365) (lf 891794095449096212) (lf 12416393365) (lf 12416393365)) (lf 70922862567473) (lf 16980549821) (lf 1080969475228827712)) (node (node (lf 1008911880453079196) (lf 108864268189756) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 62127843434569) (lf 3490073) (lf 999897534573559844))) (node (node (node (lf 2483101701) (lf 1152996279988027400) (lf 2483101701) (lf 2483101701)) (lf 1450033) (lf 70925010329633) (lf 3318163)) (node (node (lf 46732801155093) (lf 884748) (lf 46732801155093) (lf 46732801155093)) (lf 12953526425) (lf 111830139851395718072385586) (lf 13423181896)) (node (node (lf 1946329101) (lf 999887084515262496) (lf 1946329101) (lf 1946329101)) (lf 141300197695665) (lf 70927023743041) (lf 8855464093750886432854)) (node (node (lf 95119098552483) (lf 122053039210564) (lf 95119098552483) (lf 95119098552483)) (lf 1744981) (lf 3424553) (lf 122057803939908))) (node (node (node (lf 1543626759) (lf 78069889089548) (lf 1543626759) (lf 1543626759)) (lf 434227) (lf 7181475939) (lf 3244397)) (node (node (lf 5838725143) (lf 792711604306575374) (lf 5838725143) (lf 5838725143)) (lf 11658630518499585720348) (lf 16980549813) (lf 131953475846196)) (node (node (lf 52229017165839) (lf 103365099356196) (lf 52229017165839) (lf 52229017165839)) (lf 1630279) (lf 9482770506747171569856) (lf 98417028366348)) (node (node (lf 15503581351) (lf 17180917840) (lf 15503581351) (lf 15503581351)) (lf 122609976631495) (lf 3391797) (lf 2023504))) (node (node (node (lf 9740205143286557491204) (lf 10737680396) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 101716973625493) (lf 1612353544697692198) (lf 3219847)) (node (node (lf 31337759285257) (lf 9445624756539425865742) (lf 31337759285257) (lf 31337759285257)) (lf 8523341883) (lf 1153058410315284664) (lf 1080958478770372632)) (node (node (lf 999903581552427150) (lf 96762392510512) (lf 999903581552427150) (lf 999903581552427150)) (lf 1477220814650114056) (lf 3293449) (lf 806232303759261710)) (node (lf 101716705222821) (lf 1117015867253129368) (lf 3195205) (lf 639585914816921608)))) (node (node (node (node (lf 548899) (lf 7305631303900850290696) (lf 548899) (lf 548899)) (lf 34637904994319) (lf 52232909938719) (lf 3342673)) (node (node (lf 10604372102) (lf 108857020432396) (lf 10604372102) (lf 10604372102)) (lf 4362543157) (lf 17047617710) (lf 136349911810076)) (node (node (lf 12416393353) (lf 81371108868116) (lf 12416393353) (lf 12416393353)) (lf 96718788228421268019740704) (lf 14093889002893308837950) (lf 1026943871886327904)) (node (node (lf 303139) (lf 12617351228) (lf 303139) (lf 303139)) (lf 1513262256791076936) (lf 3277083) (lf 16577232932))) (node (node (node (lf 4630618117) (lf 9445624753240890982408) (lf 4630618117) (lf 4630618117)) (lf 1369129474381430824) (lf 1585337444088922144) (lf 3539297)) (node (node (lf 83418980840616371454885892) (lf 6936642382528994508814) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 4228358203) (lf 1859763) (lf 16107536496)) (node (node (lf 33537319477261) (lf 108862389141536) (lf 33537319477261) (lf 33537319477261)) (lf 9445602264933595480224) (lf 70926889394241) (lf 9298240002412830916708)) (node (node (lf 125906229469349) (lf 13288210502) (lf 125906229469349) (lf 125906229469349)) (lf 14295916693) (lf 3162411) (lf 2023492))) (node (node (node (lf 9597689991) (lf 9529573388) (lf 9597689991) (lf 9597689991)) (lf 1482931) (lf 59930162520133) (lf 3285391)) (node (node (lf 10671546515) (lf 792711606990929934) (lf 10671546515) (lf 10671546515)) (lf 139101174472885) (lf 1040503) (lf 123158724870216)) (node (node (lf 86441664369572614550765582) (lf 90167201792036) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 98531217821732469624815622) (lf 3162371) (lf 135802974158860)) (node (node (lf 26940786663433) (lf 17180917868) (lf 26940786663433) (lf 26940786663433)) (lf 16711868629) (lf 3408183) (lf 14899142750))) (node (node (node (lf 756688309476966532) (lf 90165322481676) (lf 756688309476966532) (lf 756688309476966532)) (lf 6936804533563976614036) (lf 8255283307) (lf 3441021)) (node (node (lf 10330428900450345598984) (lf 1152999578523009038) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 17114341567) (lf 8255135803) (lf 900814493943660572)) (node (node (lf 53328528793625) (lf 108863462883376) (lf 53328528793625) (lf 53328528793625)) (lf 647235) (lf 3244301) (lf 9530433550)) (node (lf 828755251310133384) (lf 778331) (lf 3162439) (lf 74771354189832)))) (node (node (node (node (lf 1335429) (lf 738665110243147784) (lf 1335429) (lf 1335429)) (lf 97318524477583) (lf 139653010940118) (lf 3490133)) (node (node (lf 1204243) (lf 1153030364848504844) (lf 1204243) (lf 1204243)) (lf 4362543145) (lf 70926084186161) (lf 98966650126366)) (node (node (lf 1270046982769180690) (lf 90170691190816) (lf 1270046982769180690) (lf 1270046982769180690)) (lf 141300197744817) (lf 141304358756543) (lf 8412616116499787612212)) (node (node (lf 15235063971) (lf 13288128580) (lf 15235063971) (lf 15235063971)) (lf 5839167571) (lf 3277089) (lf 12013928496))) (node (node (node (lf 11074084997) (lf 1152996279988125704) (lf 11074084997) (lf 11074084997)) (lf 97318524526761) (lf 17248821471) (lf 3457381)) (node (node (lf 7822230220957885309074) (lf 6493974567954688507918) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 104466222637234) (lf 8121131061) (lf 105564793733166)) (node (node (lf 12684894365) (lf 87968178634784) (lf 12684894365) (lf 12684894365)) (lf 581699) (lf 116061638510494949099438144) (lf 98415418048520)) (node (node (lf 8412526037914533249156) (lf 999907976175927366) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 16443416725) (lf 3309867) (lf 13289021510))) (node (node (node (lf 10134610055) (lf 81368424022028) (lf 10134610055) (lf 10134610055)) (lf 1482805) (lf 59930162274341) (lf 3473779)) (node (node (lf 14429642887) (lf 78070694838286) (lf 14429642887) (lf 14429642887)) (lf 7084401006900703232156) (lf 2089207) (lf 131955623329876)) (node (node (lf 122606352326799) (lf 11006509092) (lf 122606352326799) (lf 122606352326799)) (lf 126457260597382) (lf 3326211) (lf 122057803939852)) (node (lf 89462576903014139050622984) (lf 16711868569) (lf 3277117) (lf 1466476))) (node (node (node (lf 900812294652502150) (lf 891809487940616204) (lf 900812294652502150) (lf 900812294652502150)) (lf 466967) (lf 68726792478821) (lf 3408255)) (node (node (lf 88520954929289) (lf 720657308803399700) (lf 88520954929289) (lf 88520954929289)) (lf 1581121) (lf 70926889492541) (lf 8412724189696705167388)) (node (node (lf 53330676293657) (lf 122057602613296) (lf 53330676293657) (lf 53330676293657)) (lf 1486246157188972610) (lf 3162383) (lf 16577101844)) (node (lf 163834346553378) (lf 1843357) (lf 3490121) (lf 9126903816)))) (node (node (node (node (lf 89070240841860) (lf 7305757404690416893960) (lf 89070240841860) (lf 89070240841860)) (lf 11879702671) (lf 139652943757470) (lf 3473751)) (node (node (lf 1220629) (lf 140746078945292) (lf 1220629) (lf 1220629)) (lf 12953526453) (lf 17181843632) (lf 123156577386536)) (node (node (lf 1286173) (lf 792721502595579936) (lf 1286173) (lf 1286173)) (lf 106115557105825) (lf 70927023808625) (lf 9150593972437638709312)) (node (node (lf 10773132748219717271556) (lf 655428) (lf 10773132748219717271556) (lf 10773132748219717271556)) (lf 6107586579) (lf 3309861) (lf 16577429564))) (node (node (node (lf 1006706695) (lf 140746616209416) (lf 1006706695) (lf 1006706695)) (lf 8855301943827497320616) (lf 1843361) (lf 3457383)) (node (node (lf 1677910035) (lf 6493992582353198022670) (lf 1677910035) (lf 1677910035)) (lf 68723570860085) (lf 7852564533) (lf 138550143057966)) (node (node (lf 2214846487) (lf 140748226822176) (lf 2214846487) (lf 2214846487)) (lf 55531042021381) (lf 141304224686273) (lf 16577003528)) (node (node (lf 3154452519) (lf 14898937936) (lf 3154452519) (lf 3154452519)) (lf 14430134471) (lf 3211569) (lf 122053777408080))) (node (node (node (lf 13356032135) (lf 792721498568917004) (lf 13356032135) (lf 13356032135)) (lf 93091568025198314593337364) (lf 15369781412) (lf 3449251)) (node (node (lf 13745439023113) (lf 1152999578522910734) (lf 13745439023113) (lf 13745439023113)) (lf 9298023808193998979228) (lf 13872528070710259515448) (lf 136354475212896)) (node (node (lf 855771900802154638) (lf 11006738468) (lf 855771900802154638) (lf 855771900802154638)) (lf 44535120453701) (lf 3383707) (lf 974860)) (node (lf 10920724719606218145800) (lf 16711753881) (lf 3440961) (lf 17181335680))) (node (node (node (lf 17985404941) (lf 891816085010481164) (lf 17985404941) (lf 17985404941)) (lf 1564857) (lf 1639378441399517284) (lf 123155503644696)) (node (node (lf 101715631349909) (lf 103364025614356) (lf 101715631349909) (lf 101715631349909)) (lf 35738356162593) (lf 16980598973) (lf 900814494748966952)) (node (node (lf 10625756967207516225560) (lf 891816085010546748) (lf 10625756967207516225560) (lf 10625756967207516225560)) (lf 6375989319) (lf 3326223) (lf 10738393120)) (node (lf 12617908397) (lf 2072733) (lf 3260747) (lf 6493893499862860808200))))))
set_option maxRecDepth 524288 in
private def p19260 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x21fc095889291a307fc357486382560494431487f8006223c001837300fe15cc313864b08fa26c240fc64f0bad16be2ed857480070dcc1be800311ca234423e864b0c4e15cc1be8a3d1091000e40f813d06f60dc40018157130a299c53688908007207c09e83730b5e2624490847d10fe0dc40918002901f0dec4da45978c9e165a2d7c955103e04f44078125060a0dcc532847d105a013c0488205105e08cc2d786650b7929961b88a510c85203e532880f0c86013c33285af105e0242536c12b0005298e09282b105912556030822714c6199c2df8a6d12622254182812f046608d403f8205039607442b9809112aa189c009801b0bb229ba536c06114c6199c2df822706e611f453986430c92218c332864f060a04942d785d7046a20bc0e581d1012221b4414c013003629ba40fc37d11c6207c1bd8a6b10520dec40f8a6d142626dc539889094db26f45398896905f0dcc10282b103e920a6414882f1427144c219841a903f0dcc536847d0c96189c2b9837d103e212451e88d0903f0dcc536847d0c96189c2b98a1314d61fc451e881e94270dcc536847d0c92193c2eb86450cce16fc1bd822714e229cc43f8891060e08d411981cb03a2081443680950032004c00d805900ae29bc08f84390e9e1d3420d851b02520a2c42c810d142529ce0118a5e94e3024c1028233060e0c2c4904a6d86fa23944c483071312089c44a8a6d0cce16fc1198235040a072c04a80130036013c416802303a201f44aa85730c4e17640958a6f859a095c0ff81b094db298c535c04f011d29a6097807e94cf0dcc23e89b694cb0dcc23e893094c715b4322837308fa20b444a8a61804601f252fc3731495107e26d84d7083d296e26d84d7082d286e03d856b0ada1994333858b0ac604640048068943304dc0c5497f824e287a271c3b309c60f8a491c1271435140e50c850306f20dec1c4838506e610844cc8995133610a4491888302ae106c20c851b0786023c3d187a50026006c01e804f00b2208c145810d12fe2594192818892ff008c03e85730ada189c333864b0ac611f423d806909ee11340e581d112fe296c4a44a5d804601a252dc263036d295e27b847d0c96189c2b98a3d825601fa50cc37906fa2352480c1231431140e2818a3d06f20df41b8842111aa144c20d813d02ae248c441812314ae25fc2828a591202286651980991431163e327858e94b30ed409c840094af220c52ac07f14a715ac528c6650b16164e158811a829f127424740c5823604740628593029d140e51e8421149d13f627e85030961293e1e08a4d8a26105a001c6430c961994313858b0ae6000a525ca4100f929260fc823c948f11f44ea807e948b0c64194828a94870954129801e9483275423e4a3f812212143694a3d86f6269251dc2b10d4528e631385c0946f0f0451ac1570831285e0178a16946700ac096807a946305440aa828a945f07040d64a2d805602044ea847a9457189c32542b784a20ada2bbc18f0b390a062bb86650ac109fe140827f02cd180e30183769453179c3034a27805e289603e838f144715d42ed860e856f0bc415b467580fa15bc03485658cb615922eec6670c89097e2ee825e85df0bbc29c83308ce719d43394a2187de052408c4a1f8132046250eca1500f9000e03d80030231179e33385e69437026403d8a198232276c2b54a1780f60d0450ac5750bb617b2509c3b5016915ee2f9865b0af528460828070941f029c48a48f792e625bc1af896a90af23dc09188568b0b161412f4a0d821601c24f3c3c1083118be085818489cf135415584e68ba3135427345cb83b209ec4f385a28b2709ec2e885928abb15742e5425f848e097a30ac66d0c290a7614e84cd0c5d16a632885a894170a7c196466189e21422317c1df09c216262d486510cc10a2617a815e82cb1624216855d0c5d05860b0828902c9156e1cb855b0c2e0eb2504c17b0ada199c2ca4a078c3e18fe328863e8ca7135426282a509cd161632f80ec8abf157c32984a68ab316142ac86150759197e2e385848bbb17742e3c66d0b8d17362af85cd04f5177e2ef85a78cbe169a31dc6750c75160e076827b13ce160a502c2190515280e085807494030d7c39c45878ab6161a138c24f04e109d6127827493ff041403a49fd8c7619d42c149fb8c7619d42d149f988e211f230dc6750c3527de3f987ef06be1fc2254c43f0202118e09a818a839306540e4426f849e09ba22fc251056d0cce22f84a908c50cbe199827f065d1326264845c93eb14542a54327864e0c5c145467987820d52323c6470bd3196c2f445b9842a09ec2dc85d18cbe1742175c4cf05d6143c10a86790b7719442dd41c5811e0244039807101aa0bcc15481c493e719942d7455380fa15bc2a985e9068527c619a8457068516de19a845700660d0a2aac5550b6d27be07e80b28b3f189c2cf45b18cce16c24ebc9d70b611676016859d00f927b601981d106c2011403449eb8cda19522f7c6650bdd27a6238847a93cf19d42e649e583d201ca4f1c5af0cca15aa4f0c04b0111277e2b589dd8cca15da07bc0f70515276e332858a93b316344ebc6670af1275632586270ae516760d0856f0cb61672315c62d0c55274e1cb83ba838b13640e2828a93a3111422d430d851e0aec18641ad888a119a0d3c1a7035a007a26ec4cd09b9) (ReplayFast.packedGroup 6 0x16b22abc5db0aad16862ed85a08b23176c2c8457f8bb615fa2fcc6670bf1004633380108c4318b431046178c5a185a2fbc62d0bed189e32886368beb19442fa45438cda150a311c66d0cd5184633686348897189c22546018c4e19ea2ecc6270bb10e8632d83a08be7196c2f945d38cca174a2a7c6650a9d17fe3328622894f196425345fd8cae129a225c63108950e8630883a086ef17fc1bb45fb8bfa0dda2fcc5fb06ed175630083768ba717e41bb427b8baa09ea2e7c5d304f515462e7827a8023154400845578aae00422a7c54f00211a1e1c089e084e7093c13943c989b60f2232ac05501fa00d410bc36b00e103fe14580ff04ce02ca0e4c2170391193e27984008c9710d451a46498216062a2c9c0fd0b25191619285c08baf012c19b85630af217c40338069010e02241a580c305d206fc2cd45cb805e115c2a945c180a217022e1c315043a090a2e0c0530515164e2c980b48b37297403385998536172a2cac4350831164e00c806e8aeb27ec0ec456d8c8e11ea2b4c35f005e14b41c845398bb615a2296c607070a01ea290c363072101e6211839280ef01dc0098078854f011452e41b3854e06cc4c541bb84f6129c4f585ce8367000c1bc84991311005e0dd80170365117e02c822101210a9e153800308be14e422f89ae89c7138c258445f86f20dec24c89b6854f117c0ab85750126088c113843503fe0a9c1ff86b108be000c2ba852106f2089c0ff84350ada14b4355457588be055c509445f8006117c29083790aea0c141138a6c8b1b0494095886488bf284c0ae845f044e07fc51d458b8cce16322c0c01d017115b6001852106f215b2296c52d139115d649b8497127115b624b89c68a4314844d8849b1379148624b849913650f362b183858cce15b21b7c02314350cbe027803500dd0c0628a8223091d0af636686c90a421b2a062c3050465000e00183791316000c06282bc8587042c0c442bd86f20e0447540c5865e000c1bf8379018a04f40ab889902560dc452a40c580060cbc1bf837914d6031415e812b0fe50af615e82c302562262161c36f086a284c20f898506020b0a1b7c12b11390c061b984f708fa29cc32683010bb6170a153c18703060a9c19643018ea2089c1198235040a072c0e8809510de004c00d805900ae0a2c0ff81290362099c42d42c38256227a15eca6b060e0af416183070602226453989c08603284c44f8a7313910316535800306f20dfc06287f3106220d45358373142620dc27b8a46818b000c062837906fe26fc1bc822706de284c180889d004601fc2b985750c4e176c2e085ed046608d410281cb03a202544ac8013003626841b08343089a0e12180c379044e0dcc1808a7308fa191432486670c9e16fc2eb8233046a08140e581d1012a20a44374301808a0de4113836f09ee227c011807f0ae615b44d186270cce0d842e085630aa601a411989ed089a072c102895b079a0252062c32f14d6000c183837f06f2031415ec831142620da062c2f906020c1c17b837f06f2164c44c89c1138629cc011844100fe0af42b5856d0cca199c2c5856306f20dfc3df87bd008a05a41c08371018a04740e7809900ca16044854593808a0be4180830702d20e041bf837906e2284c4e4889f0f961f24539802300fe0af42b5856d0cca199c4d1858b0ac60d8403481cf0189160606d813503090cbe0018379065e262a2a1c655094d140e00d81b4865f000c28183790842150c2198593060a089c197812503fe0fdc376454387020dfc1bc889911d224cc09783050a8615cc2b686270cce17042ca823302fa081409e80928a07000c281838106f20dcc2cc8581109623b445d88ef09ee2904534459986fe0de41b989c3138213dc52085428b030de42c983050b32227453485730c4e17041198205012604f42c04599860a0de41b98599027a166c27b847d0c92193c2eb8a628b37160444f4599860a089c049841b065e299a2c9c373126e24e452b88648b0304941b88a5314d1150e1bf8379113229a4499453986fe26fa281c00306fe0de44df83791136284c09e8379133e0dc4017807d0ad619942c58935025e164a036c6450cce181a001c003130d01ae036800100d5121e32d858087f7183c19fc5db0b35000e407833f135e10d4113837d000623940ab80930836121c468400386fa000c47143cd8026006c1c2400382ae000c27b8a1313750e160ff81b4867f0cfc1be89ae867f203c113837306e2218c19f87b51362223c496899311c201fc18285730c4e192c2e0847b046608d42268457040a072c4a88093012204f40ae815b0026006c02c81b71202140c483433f90c6089c1b8833f12622254182807f14de15ac09e8a50867f000c279833f0d1a24bc11383050d0e0cbc2a1853908021a2c20b8385079a1a2219fc8e307ee296c1fd822706e624bc1828a6f027a05740ad813b14ca11ec226833f01220064009801b00b2140c05c80db02f216542cc86670c4e15b42e0807f046a220c0e58457036e21b2281c24f05160a7c13382030d490cfe1b9847b044e081411981ff0b7e1aac35486670a060cfc2b68081112529be5098a6d865e07fc352480f901e26ba533c48703fe1c1a330ca130cc2106a4c2c51b0835260e289848e8de307fc378495593e6190a43fc371143d000e001887f1305248607e807090ff)) (q (ReplayFast.packedGroup 6 0x2b241c28493093213d4303894507121bd440c866112ba109448b832b0c911986439894d005e141403e856b13ba14041fa86610a2604f42478205043e022c46246ef92ae0df41bc88c512a61a4602d866c8d1f0d741b2835f1032254c21e805508021534345c3cf06a914ee4ab894d10e600bc03e856f070a17a43038341071e0e9c210840089eb04ac43944b586fa199a1c4c95712be25344398ac30d160e244a68873005e255c1b2856f0bd20d0c23a856b13ba16bc24a89610932251424983350c0612d4102821f0cb6231225ac48f0a260fbc4ae43f990e625344a3895702560fe44a9835f0ddd11de025834a87f321cc4a3812b129a00bc4af807d070a181c199895700aa19e41aa895d06f61bd42128423122e258408583f908020fa429d818a87f3255c4af894d066621cc017894700fa0e14303837b0dea108c2b785e90b5e0cd43c68789074e0fe41e78345089e114c348847709ea180c1f585430cba12d434746f5871e0e4c37b8479067a1be41fc86f48a8f109421189170a8e258256bc385152221ca56ac46906ad2b4e091807e948329040404ad180960c32567c4430646062a566ca23072515f62b9857d00fa00040434acb88e207da2a3c505064610041e7854709061532564c02f00fa0e14303856f0bd20d041ca8391074e10843278a5e958f01141864ac594520d02561c02f00f5077e14b81de8bbf0dac03a83d706a912d625a84dc83bf077c2ef830e9583088c0aa8092957f0d7c1c74abd866a0d942a94abb896e138255cc05b01212ade05380ec956b0dcc3048390956712642904a8986fa0e442bf808893e305241f78a89010d18462b783850bd227c43088342956300b403e466f8be614822d3c5a70cdd2abe0c881c303e518560c78193032205ca308c0450ac617c4033806906960a6c30a45c98d5614322d4c291033a09740ec85a90b9105ce0ec861108b5041e02288e900520cd42b185f10c0e019c186838f01c210940b9807b142e15bc08385e9097a0d0a556c157031127f607689fd0a19184630885a4955710cc52642b5804a0ad2554c539071d2a9e08680f905152a963e48560954716c41c284710bf201fc03e8115000a07da550c157011d2a7e3e486048aff15fc3074a9d8ba618122d0c5a10c9914e629c860e9537144c20e48e9804623a20d0c18f034117ce2f9860893ab275403e4a99944601f22c8c0990b212a5e0ab8664952b199410f8a31064a079c11e4a9380562a44022856f0aca0ad2548c02b00f92a3e0058a78951b27740454a8b93ba2a02544c57f0c050b9617285b8950f056c0474a858066115c1a24a8388e2174a540c04b0702021a53fc3c506a929f632983e294f711c42fc4a7988e207ca53bc36b038b01541ab81c506a929d602a836b0cf1169e2d381de94e7026453144a78c56129a538c35d0cf129be09e866694db0bdc1214a698bfe1042533c5e90681043e08780fb051529960ad815d05151bbe10086ee94c7050c1f7811891d304b447482b494af015c02c828a94ab0fc41f983ad0c2e129a30ac1c10aea1432083c39707760eb430a861c81eb041c07a828a93c711c40fb89e300fd27fe01a89fe94a700dc0384a5180be0a2a51ac3831469291e43f8086947702640564a35828e021a1dec035076a041405a43a5877a0e92517c04b07020504091886590ca021a50dc03f00cd277e4ef807a856b038c03342b385660ad40dd4a158292172a4fdc9d30d0d27b60ab8a6a93d7117c5188a6a93c301f44efca150685274e2bc89c3870a01f24dec099024e2882312c5f90c4926de0e5806887bb0f740c548bb870622ea470c1d111c20a9a05ec34b0af61a1a05bc0bd002a02da4c4ca61079a29724adc00b0b392546086818a92730114011856b0ade17bc2b285e906960a9c1a18341088a070423384bd0c7a184422d4931807206d400e80b491d30f3403d48e593da23861e68a609177052404348638ad6277443146c3814e1b0a2f1c5730ad615544ee85e290df002c044486d90c615e41c2807e90cb277c040486384161a1a31fc63f0b9d20de4f181f29063023c02b828a9053163c1bb480f821601ba2c8c3ef0c06164408c40f7821203da3f9c5ed0b5e01ea3e5c56b00f517ee02a80708153115c04c833508e2063c1bb86030bf6163c2d085e90232068c054834481a7033c069801e8f93277404347bf811a275c0f947bd803201c2376c18f03e51b361e08352801f16c4238820b0bf2003c0f946cb821601da364c5c100dd1ac619581888d57150c31e434f88ca0ee41a746a98656127412146a58a26152207fc03901fd1a2601b81e900dd191618a86448cf7008c03d466d843e0242335c3ef0b95199e01f80868ccb087c049465b807e022232cc05b0129195e03e8001011119460a48a210012021a31bc13d13cd18d60f281ed051518c602d808e8c5b00fc2b589dd0111178e04485db801607ca2cdc0230b35071602781c48aa700bc2a945cb8056248a290c3790a41144619a85ca8a1b134451741ad89a206b2233c4d108cd0d0619a8340868b0cd41a24343866a0d0a1ddc4d30775137e26989d2899b133426f44e1899a1382267c4cf0a19143e267850e86a3133c288434f866e0d421a4c33706910d3619b834e86970cdc1a6425d848e0972130c24704c10c3619b834a85c30b8418645ad8bc6) (ReplayFast.packedGroup 6 0x50c08d4b7b86be0e425bcc35f0f152dde0f5806e943b28741a24b15884a2c525bac1570125132e131801684e3132c1384831946220c25b9c4db01aa0a2a5b6c127022d2d1e134801693e30e0c4f8465786fa195a2efc0550bbd28561f78a1495cf049c5734aef804a2db2568c38115a1145e21d8516889700c4577433b8676112a1d0c3390741133e14a8b4688ef0e0423b42e785ce133a56ec44115b92aee14a8aba8adb15b41a14b45859e2d12514ca290721091618f8244945328a41a14661806e19825b8c10b14312dbe1b589fe963700e458d42478496091c01681a28aaf0df419a824d049600fc1b280290722155c3074b6d849a091c5b5c0e301552da60228ae496cf0de41b18ab6924300d44904b6581fa1a224f2c03713c92d8e0878074941b013c5064b6180aa085a5afc12110fd182e3058a7296bb0d7c2db4b5b8c0a277430385b104162a3c58c4b5386f62d4a5acc55f0cd213e2539c12114e52d5e2af866896ab16c453c4b53884a0e3a568c36115a12d461c18086969f013c3364b4d878610625a5c4eb09f1031e20580c6969303540b34b47896e09725a2c29f1687131c1384b418192057a330c1e9036907c61be86610cf504764f989db03ea07c41ba800d023913b621a8184899f13b42674273854a09ca40fc2a5098a09c2165c12b05620204165881f0ae12cfe10282428227082c58c808b0016044c0f84b3d88e22902508c0351421145e28b815908352cee154828a967300dc13181eb03612cde2808b2c8a0f141c25845898082162259ac05b003d2cce1e2846b05152cc658c89dd15ad2bc61c18af0965f082c1184b2d89f612c258fc04506c62c7a595c05b0c620d5409e83b908212c7e58f852085470a8c1374b29846216fc51c85b10c1a07cc1b98390964f0f0420b4a9d953a0e32592c2f10515011e0238145010d2a9655280668a07004c2814b2380aa0d5a590c37d007e0e4458fc53900d116e617185b894330c7c50c4b1d854209ba58dc26903612c661058088962f07a41224b1586f60e4a083c379020d2b5602d8ad496270e041ff45d588e20ac41bb85d50b1e155408e800d15952c461828234961f1264238839300db01b423d4b0d80520d941a04b0b805e0d02584c44508de1aac0d643ff8bde27740258ad1010e0ee41ff4aaf955e06b255bc04506950b9602d867884ef0b940fb40f185262ada063c0c709bd03ae078827701d5294602e8a50960f2714582c35f1371160e1b2803f06fa15ac2b789dd0aca0224043806915ca030417481bf0536160a581c12b0ca12aa65548066960301141b080668b13010c2e64581807216040dc44e183b216242704aff872e0eb2140c03f06fa199c1408ae495fb048c5614afb80b60d5257cc365071d2bde01c80b9003a06da57ac38115a12bce1be838e95e305243334aef826201ea576c501139d2bae09c80b695d3231446d845711e52b9e04c802b1506047216dc251049e0b6a16ec13705b917863e3835f0f7116ee2dd85e095cb0d94014806695c700bc03e4ae186fa022256fc73d06ca1eaa56ec13715b7141420042db826e0c8c28282da95b3047c2004ad78c0a0e42328c9db13ba0e0c328460b8b1e182a564c3850c0e0e424efc02f13bd0346068801e9247248c4894a838b1e15c40404a6990e6115c4534a218b9622d2042c03f0109188e311867683bf0b8c11481bf03bd25361be808a811b012c1c0808c928f0df41c8490194520e423e4c80b120a0d94486478f805e28741a0478b86f20e4237cc37d11911bde01f80688deb00e40594553866a154a377c9d9144117062e0807481b3005400980d887130e244a6468f89320e4a330c03f0f9215aa0a7c513029d0e261c489568bf70b2c164828f04c10ffe09e841887ef11d42e943898bf60cd41c4895f10e6047c561856b07ee25741fcc3ef15050fde1c4811f10e6257c1fb85fb07f212541ff896087f32b0c1c2860707f117ee2fd891706fa0dec1bc88c512ba254c31bc1570c6117ee2fd88fb0c6e1084212842912ba25841c48873023e28cc1c2860707fe0fe41bc8a4f12a50fe61c8856907f10ffe4af838907fe1e3c3c58493093225145098513149a03542a4848f04320c9a31bc5fb11f619841b8837b06f225744a9838907ee21cc31b89008cc317ec47d866112ba21cc51983850c0e0e3c55f83f986ca0fe2330c5fb11f60fbc0a1890110e519261f7814314d215aa2fdc64906be254c1b28819020a00d41ae85fa8c930e24324837912a60dec4ae86610c0e04d41fb89170d1e0e542148a4f12c11a3e4af84990dde2512330c11f0cc119261c4811f0c92181c330c385158621ca324c389023e027c19a878d0f120e444af8873142e2b0c2d78553097a113c23a8a550c05151e02a83548a7729d44a943f992a629d440c438992ae257c439894d0712258424a8ac907f2255c4af838912c212544a68873005e0d941af881912a629d44ae842309eb2a641c943f992ae0df41bd8379118a25744a9805b14e2255c4af838912c212544a68ac910e50e264ab838906f60de44ae895307eb10cc527438986662534439895f12ae0e241ae836506be20644a9843d00aa29d41fc835506ae25742828a5911f62b5c2a3860707261bd42498499025a1a3c4a2831f122d0e264a68873005e0ccc4af89570a760fd4282894700fa))) (q (q (ReplayFast.packedGroup 6 0x15c02c805b009a0de41bd81b311221d3c3a6813702ae26141458aa70e61013602d802909320e4430385e706861d7c3ad804d1125107e355837b06f210fc45081570c96107c04a83c10786261411081b30e9a2a9c14581370e630c6c0c246ab8d5612641c88605066a0fe2355c499072218142f788a10c960ee41e08ac7112519c61ad864789121072307c513078210720aac1550fed042601b810916ed05560aa860f0406190e1998a690d5918ce26a83e68c1f002421f810b026e062c1918155114e1264199849f14d21b820aac00902aa00dc3b08265095612bc22e81ff17250996027810b006e01bc0f589ea82ab013c004810b006e01bc0f1843f026e060c0aa8151006e1d843ae82648bf30d0c323847e875f019c03480db03962bda1d2c3af074917261da8bac8013002444d4575920216da074c50d038203a42ba4491840a12422e2c3c115562e622dac4df140e2aba2c5c37912dd162609e8bb48adb11ac1ad4567824a01b61588b7c809b01b402643a5813a0e920e8c1d112bd08a624c8b1082ff038c15a806b001629e4102822902fe1962250c37b13190e7627989f880db0114036417f827a05fc0bc842115b10dce1bc8045156e01a40e78624867f2e0c4e5425d80b60f041ad41778142153a08cc62708b501b61bc80290c0e181430485e70bde15945868343156e2b1c03484bd03820e5c584400990f60024453806d10e6045624c8ab480130024433404d889e114c0148499066a2acc1bc8b1f0c0e18142ee85e70bf217bc23e8b0d073213a42e48ab680131aac0cc88a7093201b41ce82050fee00a40268631027a04541c8839506e20dcc004856d0072114c2b3825c801312641ca839106e60dc409e8029033215b4229856704ba05dc005800914f216d44f9858f0b7a04641194177893215b4226802915ca01a40bb81cb04662ef42df818d16a909762148499067e002c53c8b290b6627cc0ea84870c8616f423e80c504660bfc0ba885d15de02ac12e85c50aba162433884a109f1159e2b185670b1616c451c8a790466003408cc1750231045630386090b62159408a8039151e0cfe15a885c822b00a430385e70686113424c860d147218242b285b114f208c4005818d03960ad45de885c809b01345598892809b00a424c83350c0e1834304860f0bba16c42f38a390aca0cfc5868343018a12f4227847114f207d423e823300160ad45728177009a004c01c808f10aa216408a83790bf1185e1348af6809b00a430385e70686113c2268b0d097a18242b286050bde183451c85b10b16177424c833508e229e423e82310016063412581cb056a18cc5de874506f201342fc439d8d56229c0368ab9012200f41ce8617112518ce15a806910b2072c5de461789320de430b439d89320cd439a87310fe20de45bd84710c0e18142e985dd0b6217bc4f4847d061a0d2c229844f09d20e7230bc0290a422c7c30386050c12073c2f385ef0aca0d041a18ab7158e0ad425e81ad15fe185c320462593a206b431d86328bab0fbc2ea4265977e0992208c3ef0c4a1042355c6ab113515b623889e90ada2f26321800513e629e25e3c457122d2f161278253036d2f0e22b894497470fbc5d14bc1887a1b72132c06f021e093c12984ab095e11740db40f3806a03cc04d80b48207040c1328aea8d571aac4534bbf83d6078c1454209889a2ef2103c207041215425dec1b5036e21a613481fe822b092415c84e9027a1d141f881150abe05f4334830b16951aae43d886710d2224c1bc849916f618142f7860700da1aaa5ddc3b90a860d2431e8aae8d571d6c3af85e70b62162c2ee833508e227a42fc847d09d2113c229804d06820004186834b073b0e743558aae809b13a41cc85430abe18f430e8613155e0eb41a58349009a29cc1dd4bb988e21bb255ac5b70066115c2f48ab50ad92e6624a897c90d32e64434804f00da0dac53a835511460ee41bd842516a618142ff8410975b09a45754b9994ea0cd423888a117322eb25dbc457175f28ac2388baf13d12ed604c82b1022d2ece01481d11763115c0d04a1f8242287a5d7c5550b3e068411586ec970b016c1b2835d170a20f440a881d09322c525d6c86710f629d424c8b15114101b63ae806c8b4311c40d085a108fd2eae09e8a12975326c41b08834974f088c0ae8094974b088c110810e92ab11c44aa4ba18616109c0be495597422554376441182860fbc2084ba3824a17525d0c45708f52e7e0c681b480db01b45874b9b827a1962587cb0f11352e5e4d7836110652c3e1af889280db2e5c44d805b06ba0d94036883d102a20745c28457161d01b60cc886710f6229c5348a7500d92e5e5cd835d00b62ae431882f306aa03545ce8b9697370d7402d8b9b173b071401b887297370d7419a8365107a20545c2881d08e20dec212849907262e665c18604961f0dec2128b0e80db126423888a100da2c525cbcb7f02c52e56027803714852e4e127825303712e460f38267002d26de01e89b70a052a1e02b8a8685bf0c7c16f4b8f89b2136c02d835a971b086c0aa8094865f03f41974b8b805e105654c83908827104c20a83e2971313641ad4b8786be24ba5c2c67910712e0e1bd8b8187de174a2c0c2690b02005c06d81cb00d52dfe1ae883306c20b944d740ab81c60ad400480aa8997079c2654b7d87de) (ReplayFast.packedGroup 6 0xa6423d40a9809e0314026835d001200bc4bd810914ea25dc1bd811912421aac53588fd128a04f4054411994ea25dc1bd804f06aa0ee4017891d084a0462084c0c5009a0d7c4b740c5809a0d940628499107a031424c804d070e0e2c1ae8009066a042453a89cb03a21aac4af8ab10ad617fc5958375067d0746084804d06ba031424c8a7513960e1c1c58009005e013c1aa83b9127a0466324807c8213031424c8108818b0024026836506ba00bc0628119040e01f41c2860706ba016c1aa83c50cf20d5c5c7883908d62b7c1bd83930842108c41f8a451572122424281d10a95081e004804d06ca0d741af80c51056046608580770396013c017807d0ae628e4118820501210316004804d005e01f41c28607018a2e14062804d01cb0d7c1b2882a818b0024062811901ca00bc03e8573040e245c5e38bae840f29d4017807d070a181c2b98b15176e2572072c119001200bc062807d0ad60cd40728a75083a24ea072c009005e031403e83850c0e2c54026811914ea1f343e7803706ba013c1aa83b90ade121c2b589db0ae628e4515833508e227e44f481230972113419e844f05f22634180837106e6244404c8ae7143e0d6c05683a109d6030418580e50a86081c1194373820a17221adc09915ce0e8443f4301870a181c2b583930ba610a41f983f116b10be609182b916220ac40ff81cb173e278a163c105076a0fa214cc33d14750466004802f018a01f42b9804d06be04645db895282330d7c017807d070a181c5c38b15136a1ee43db804f0ade121c2b98a3906ba00dc08c8093040a08c40e58ba500e9046601b87b90f6e013c1ae802f027a056c0ae8bbf024627fc03a890901b602642e580ad06ea0cf45164109960a0132062c04d06be0d94004802f107a01f41c28607137229d44e58b15127901360048109018a04644bd8299103a0b1c1bd858b173201344bb42c7805e01f42b58abd08ea0cd43088a27084225bc51b8b8312ed0a6600480c5023200bc5c5873100fa0dec1c28607072a10844b78a3712ed07461e2805b07aa13941ab846b06020a2a08cc0c502120024017811912f6074448e807d070a181c5a985c512ed08be1bc861083a325bc017807d06f2184440e4119823200bc03e8385123a181c1ca8b53084210a44bb8a4f12f90466017807d070a181c3c5896e818b002408c8499005e01f41c28607072a1e3c1c88a5f0ae615541d380c509e610840e8805b146e05fc048882f094107462798421036605fe09b8400818b002408c8109093200bc03e83850c0e0e543c7839114be13cc210837b0f1615c42cb856f0aca15ac4ed85730aaa28e41d3822f10e6016c55c820503a224ec0bf80c50802244409c84a0845f108441c882b00b62ae40e8c3c106b6122420b4119801204242088119005e20f44af81d1156215cc2b7878f0b3e15941d38a5d00d6002c06d819f04ae029c4898135016d0466208810900120dcc41e85450e6a01344e5802f00fa1e3c2b9856b0ade0e9c51c85550bb2276c2b285e9068612f456e898f089a1f5c3ec87d5171e06640ff86710cb208141108223154e0464163811f02621d3a08cca5d00d608bc005804100860a6417c81f30b9e111c08c42c7839608b400b825705620b1a338c13d07de0ac4095811a809b110c026454580b600bc03e8b8b070a0dec30383950842272c0ab83c10ce2183a1b9c009021220f40cc802f00fa1e3c2b5856f0bde15942f48343097a0dcc4dc4411801204242088545107a257c47289b88e9f072c49889128ad32bb459644118212002420885458a8a00bc39a893d00fa0e143038b5307ea272a2a2cab9040a00bc03e8573070a28e4303823307220e541bd8421127a272c18583c1149a273a208c009033200bc4dc8379107a24e403e4109801215142b48109005e2f0c4f041098a8a104402781090f2e1e6c4f5456992f61516208810b009e002401785450932144403e8573070a28e4303878b0122081411881cb00ee01bc1b5803712a51516208854506d61aac42a45458012104408589ed005e117c535813d02a201f41c2860713721e2c39a87db0fae272c2218a4507de062c09a8922882300242a28569005e29d4208874e838b0dac01b8b95038910461b5804f06aa0ee453a8335123a25dc238837b084a10423a7c91f12f214b6091852d16a515a62a2856909320dac0278a3f06ad15a62a28a750012272c1bd874e8a8b00242a2897b12de00bc1bc8335123a1e543cc812300f6277c2b485730ad6114c2278475173215542f78a271706174c210897707e60fc45dd8a4c8a8b00240178545093201f42b5838513b6181c3c58391072a297c439c1b309e621ca43fcb4b09d62d5a439c42106f624bc4da8429024629644dd8a13121204f443f485988520e5242ac1fd0d4d1cd624d89ce8a8b00244dc804f0122081404782f30e6a126c249845f005e21543ed89cf127a1f5c543807d0a2610dc091828b0ad6047427282b10a8a14144c7485586f21d3e49e89cb0e8b10945134735805e1cc654c878a8d5700dc506464b886a2612307c157012908260e582088013002444d40a987de02a220fc605083b11c45c1415586661b8202bc4db09ae1072004c009114e21ec1b2835f09320d7444987f70eba2ae45ce820512a90026004887a809b055c307400982aa002421f88a7083e)) (q (ReplayFast.packedGroup 6 0x15242728515041329441aa8b3306ad03e6195802f10662984221856b0ade27744ed856501f1057609a85c9076a057405b898b09e6095c16540f9807e1f0c3e384a9121a082406d80f9021a01940e582430b862812104c18b0312047c09e8a4683bf23ac073c24101ce00bc199832b0a3a05a410483651032115c221807d0ae6167c51584710532068423d81df07161c72104c49d005e01f41c2837d065614441048818848309040734277807e021c033813d0812030450987cd0f9e166a120c02f00fa15ac4ed849d06561104182836515be1cfc14c84a9040a1f24354824103c207e4410813104ee2a9c28a848e860b1104017807d070a181c2b589db093a0df41958335071e1e3c2a9822304120e9c39f873d15ba0a6441082050d520784254880b026209dc55385150a960f7c1eb86d5149a101c41c42778b120622073c0e70bda16bc57140e786020cac113802f06821dac3b78805074e11c456e807d11a615cc2b785550aca12a445a8305039601a4035800b0082010c073827714f10c16354820502390c061b2880485ff00bc08e88d285f314142a442f188e21bb40d0820503961aa2159c5e300f90a661be826780fa15cc2b5855513ba21bc53c4263958a0e42118c0fd08c508be07b86c884470df41fb8946844300bc117411d856204ac08e87ca841300fc2b1857914ba196c0eac1cb167d064e0c9833a818b13cc0bf40ad874e10d40ae406f8396095c00b406d82722b6a026c205177100260268973018a0024017807d0ade0134036806f015a082441985650ae615542cf8b8f00b61f0c486810115720814111822108e22ecc0fa81f312ae002c0c6803903aa007c1ae809b06aa0a2c13382b113160c6c0998231016e0f2c0c2423182022e3c5188267045b0ed405b42098012013403780ad013e18dc1318630815b0134036883300120134036806f138a00bc03e856f0aca15cc2aa859f1572081431882f3027a016c49a8471176607cc4ab800b001a0634056890d0072075400f8b7f0136058a056c02f00fa15c42cb856f090e15942b98a2b01c604b4056806502f208b44f44207887e0ed420041b38ab203b20aec135080102b601780e3025a23a419e80ac82b7056c486406f82ba0024037806d009a07420aec23102ba081c0808169009a06cc4d741d58072154c1048a5c83670024017807d0ade15942b585ef0072027c19a8361008a0a9c2a9878f00ce072c0ea844d074e2bdc5de8269031a06cc2a7834b017e27f2103c06d009a0a644198009005e01f42b7803d0036004c2b2815d00da01345cb85530f1e297422683a7039610fc10342a786c20a9a14cc06d009a2e5c026890d05320814004806f0f1e154c2278453005e08c402683a900fa15bc2b285730aaa26bc3e287c1008a0a9c23881f500ce07540e780df05650a66004815d009a183c04a8263827a098a0bbc17700cd098e486866b137d08c6036804d1065081e0da81b703fe0b4c0bf415d801201bc036804d02ba07465cb81a78212154a0aec04d00da05720cac37f17010576004802f00fa15bc2b28b9706da154c3c786a7135e20cc0ad844d074e01144868869075d056e4d78935152620ca037c06d009a00245d4806f106902a622284bd08b6156c31c406f936223944ac8045005e0cd403e878f0ad615bc1d385ef0aca17a41538067068624e40e581cf01b6113425e837f036618941a6839701860eec30f862708b611242a780a1015101b6062804d00da05740278a6b02a22b04085803700de1f0c3e38bbe80db013403689348127048c54181d080db0024049804d00da29d40ad89be80db0024062804d012601b40aec1090666025e0fe86ac80db00bc03e836b15aa013c1aa83bf078a29d45c78037172a01d45df82230cb204f417682f1137e15c42cb856b13b6048c0e88a73174201b404b890d138e262c0d3826909fa0b62049c04d012624d206ec24f0171024e06280dd0125056e082802f00fa15ac4ed8a7312190376004802f00fa15ac02680dc8213115c4ab40dd866a26bc1bf83f88127031402680dd0f8e26fc3e18093044608840878205001200bc03e856f0bd215cc2aa8a39009e01341118221177229e44ab818d006e056c03a835d068611345de890d025a04220adc7c30f8e072c5df82310786125c4e384371535042601b87c30f8e01d41ae89df089a10c40db81b5169a07fc131828a81bb002401780c500fa15ac4ed804d027a056c06d8105135e24345af8a1f07e60fc4017807d0ae2165c09681790616271c182898b0a0a0dd417b817b084226fc2b784870ae628ac06e81090a26124c2a4415b818a00240268195005e01f42b987c7137e1f0c0ad815d177e081a0cac009005e01f42b785e9009e013419a82990f8e26fc3e1890d02b6057401a89ff06ba048c2db8a1713be255c1d3844d15ee099c145819517790a6609e802f00fa15ac4ed8573009e26bc4df8b5f143e0fc41f9843101ba0d7403a8037040f2edc4ab40dd8f821f144df812d005e01f42b885970ad617bc2b98a39066a285c4ef83ab089e150c2af86770c7a1874314866901ba0c1417f830b1316143c4e384f908561414289872c81bb05f40bc842b01ba125c1dd82350a1a0d220e8c12314c503661e180d8818b01344e240a98c2e243a026c04d06ca0314054881c823310fc0c14109805e) (q (ReplayFast.packedGroup 6 0x79c121407981be004c10f8ab903a200bc22f87c70f862a5423881f900f1037e00980df169e0d941af86911055037e24a8013043e2ae45ba806517160de44da40b183f2132a02ccb75043610e40ab8057154201645538831064a2ab2042c31f149101e607c898a80cb0dec5c5401b88460e3200cc45712c1004e07380f7138e03dc03c801906ba0bfc4198079003203dc1ae82ff08e22e5c01788eb0f8e1f0c01f8a610ae615ac2b78a2b13ba276c2b2848701be004c0e581e700ca036c042898b01fe006c23f8453067a113c0584085887e04dc2e48185121a04f4043837112fd004e00c835d01ee01e417f8b9711d629842b784870ae628ac2b5803f08e2039c0bf8493010a03fc23f844d08a60cf4227801281bf0c541928208802700bc00d898b002602c63e187c7172e0d7421f80b1070626fc33c83c1082e146c52840b193ba1f043e28b97005e0cd415985d3010e037c1088213027a036c08089e7121a26fc05883ed07d6052c12c81ba80370f5c080843f02b9004e5cb835d021a037c1c189bf087219e41e0801300360f9c32981b681bf27745cb802f066a021c09e843f02ba279c48680df137d0216530856b13ba0d7417f8b97005e0c7c0fc8109047e0e0c10289bf010a10e436683c1027a191a0bfc7c30f8e11c423d89f9089a13cc07f81df063e07e421f813705ba140c265835506ae0f441e2846b164a0612084c31f03f208fc10282b281ef01e400c835d01ce0d9407b82ff107d03de00c836500f20d74073802f092a0bfc07b807d06fa11c42b983851456181c23d89f90726113427984f70a5614bc410831f03f205fc1d987090996174203cc0e700f2271c0d28079021200bc0d381b1131613dc0e585a0836301e44ab41a7834a072c03c8109005e255c0d38a85067e17aa0d3c3a700f206944ab81cb021200bc0ef85a0834b00641ae81a50d9601e441941a580f204240738957138e0c14530856f0bd22a141d381a701fe06920d3c1df034b11c423f407980320d74073835f06ca0ccc03c837f105626ec08584950d5a01dc11c86e080f300bc0d3807d070a181c2b785e90ae6167c515837d066600641b2835d01ce01e422b8a85074e06c408586550d5a01dc340823903961b840d28495141d06c641f8495090213cc27b817f104101e640c896114ea125403c895c834f0ccc00c835f06ba039c57483a111c623d41808a75021623c403b8423087e1ca411c870e81ef0d9419d880481bf0fbc41489bc803303dc00c81a70332039c113802f037a09ac0d8849304321f743f083cb138e264404082990ade154c10882130aca11e410e803f01be0d3210cc02f04d606c42498199044e0cd40ea80ff13161f143e083d7010215cc2b5856f0bb215942f483410432087616b81e90591086601f82fd069906c6117898b0362271a0dec8f5116a23ac46983a1036311c41c340f78462069c0fc801901ce089c01780f705ae04dc0de40f783f20c7c0f48b17047a124c10c821d045e06c43e387c301ed0b5e41981d5107d09ae48681d5122906f60cc802f066a00fc530834d0aa61e3c2b5856f070a113422985650c0e01a40e5829b002e194c13580a502ee1bcc0de84e084d724341ca89148463039c47583a1005e2e2c3c78a5f074e077e279817e81ef03dc00d8688836300dc0f486610362093c135823103bd0b2e21f8b7083bf00dc0f481de83731cfc39e828a8033069c07382d70032154c4e3844f08a611c43f087dd013e00bc19a837d00fa1e3c2b58a550ba500660dc802f03aa006407fc4f71315006609a802f03aa06e401c82cb106603f40f48b650b2600640298051074e1bd41a0824f0bd628ac4fc84930b861f1c07f42cb805e0d343c780db074e02dc12b82cb13150b5e07388f505ae234c238802f01f223d424a88ea85af069c0dcc02f063e07e4099826905be0b5c27982ad007211c42fc844d037200740c680bb03ee0e9c53385b2872b12544a341a781ce0e541d781a687af262c1e6c13112190f2e4c8813112290f0e01f8aa4875f00bc28881d512c10e8624a88f4872b2ba42a9417f887e05fa06fc0df0b350bf609880df014e05dc166819105fa166a1adc02f06b5075624a822e8343115c2db85eb0b3e15545dc81d503410e1e27b813114810b2604085730bb20474158820514da0b221adc3810c210d3653083cd143508de0fc8b4681f313dc0958a4081cf03e4073823702160cac1ae833b005e01dc0e5844303161ac408f80810ae615ac2cf89dd069a04f4017837f06b606844ab435b86be0d6c4a9437f88ae04241af8952869b072c0178a750caa2ec41a6435b86fa256c043434d91f628544ae4237893a039c07c833b15d20ccc1a6835d021601dc11b86ac869b0cac12181cb06760cac01788c50886042c0c5811f010215cc19fc59f03410cee1ae82ff83d21b2a178c4d509ae152a118c4ad08b908be1be841483bf2ce411740f9893a039c07c81df065614740d38169005e0cd403e837d0ad60e1428885530f1e289c303878d0f12114c227842104460e6411888fb142a0fcc253842e83bf03e40178ae9068617ac2aa859f05e2231207cc0e7065607a412180f903be0cac58b81f9131607a41218205005e04720efc205005e0a6207cc32b01ce07a41218205162e07e417f40e7893a077c07380f8860b00bc4ea42418a9a) (ReplayFast.packedGroup 6 0x128c0d9413f91e229d447140f7801603dc01a813f020a2714005816b16c226e20b5c02f00fa15bc2f48343070a181c2b585ef13ba1e3c0638af2827f002c47940f7813e002c3ea87d911e620f44e280e594c200bc0ae858281c3002c4c740ab93ba196a032c147150101060178a2e8017002c5a78065005e02ac070898b025e02042b9856b0aaa276c02088ea81c302ac017807d0ae615ac2aa89db027e04bc020800b015600bc03e83850c0e2d4c03c85110aa61e3c2b589dd0bde03dc226803703d22f14070816b0ae6155403281bd11e2238c238849d087a144c1bc80e5082d05ae01b81e900aa0dac53a8a530fa2273407d849d087a177c1ab846b021e056e19389f481c314442a9878f005e01f42b589dd0bde0e14303807916a6276c2b98555013e04fc0ad816b06fa2bcc06380e082d723c40b788f482b7002c28885530f1e00bc03e856b13ba17bc1c2860701ee07a40a8c05516dd04fe017807d070a181c03c8b5300ca234c4c6899105321274102898281ef2d4c462895d15e6031c29d40ab802624d40058061002600bc19a82270156066401b81e900fa154c3c788bd0efe1dec2b585af08a6113c238822f03aa0df414c89dd0bde124c49f8603144e08141088399018e24bc4c1893b07da150c1b585df0b4a19740ed84dd0e0503961dc830d0692176c2328490818f11dc57a8a810d0e070c0d68a07018d03862a9802f00fa04bc2b589db0ae617642aa844f08a61e3c19a841508ea11e42e98399075a184c30c855d0bf60924277855f00821da206ec25501b901960058b4f0016089c058803703d207e407280e10aa611340da818d01ee00bc03e856b0bde27742b985550aa6114c3c7806108e229e40328211135e0dac37f85df053a1c3207bc0b1001607a40fc80e501c200bc03e83850c0e15ac5a9822f03aa0df45798493084203dc190823f040a0a6207bc9cd14ea0ffc4dd40e191d600bc03e83850c0e03945a9807911e223d42898433093a0382072c013126a004c00580b1006e07a42a9844d005e01f42b9855503f206d40c68a79040a039411781d5092603dc49f40e5802622f2070c32105f102c628883888157004c5e3855280cb0e04025847715ea011c51a85b48083050407c400b80ca20cc0328013044e00bc49a87c50f8214442a9807d089a15bc2b88565090e165c05888eb08e2038410f800b02b6243432c812d01c623a4055813d00d605e40208043052216e2005c02f002624d42888553089a255c03e856f0aca11c4070856b13b615cc2aa878f074e1f043e2822701ca262c07f82b105d204fc565800b0322166a072c1f90b01038603e856f0aca15cc2aa89570f821f1411381f503e6002c0c888e914ba019c48681cb01c208dc2cd82af131502c60098935005e01f42b785650ad627742b985d90f1e0e9c2a9844d0a22255c113803f069a0d6c4748a3514ba036c4d7890d137e072c57b83c1046e095c4c5812f01ca2aac4e3406580ca004c017881500fa15ac1c2860700f22d4c41f8839093a144c0588805043e123a058cb53107201e441f8af30842293458983c1105501960b58065044e00bc03e8221070a181c0cb807916a602c40a886591376284c4da415182a200bc03e856b13b615cc2aa8227044204f407f81f91572261a058c02f00fa0e14303819716a605442b785650ad6276c2b98555044e08843c783a7157a11344db806f012a04f4058817f01fe23fa0bfc13d00722e445c9817f01fe26320bfc13d01fe261c3cf817e816302c42c087750eee2424488817f82fe29920cbc02f00fa089c1108013157224ba0bfc05b03c211ac0e4406582d600bc03e83850c0e019403c8b5302ba23d40a788f082df2eac07f4065805e01f41c286070ade15942b589dd157a14440098227066a22f41be806503aa2bcc1118211042609dc49f416b82a200bc55e844d0a22004c1028065043e01f42b785650ae61554113876b0ede22f423881f503e6002c0c888e90cea019c45a81cb01c208dc2cd82af11a50546017807d070a181c55e851100262f1c03c8b5312c2257424e851302a2123a0aec07d070a181c2b589dd06fa0d34333816f15e505462888205043e0194462410d807209a411b8b1b003a065c26480ba80df00bc09680e31466277c2b7844d0aca121c035806f015504262f7856a81ff04ac07cc2b11596003408b40f7864208fa073c37d0c0e1814304838513ba159433d866702d6286a072c4f706120b3203cc49510b10196017837d0c5a01f200cc50b057a148c29486de8027004c00c835d00f22ae4072804f171a02540a8806502161b2c31a84db09aa10fc1f340e5802601e455c801901bf03945cb4079843e004a032c7c306be1eda00cc013169e004c336803d0cca054410f8ac108be0064195849d0d52072c03281e7005e19d40dc4065839600bc0d0802f0cea206200cc013043e19945ba845f00f20064032849301ce090c0f380de80cb271c03289cc8033004c03c821f15720db422f8665010605a4113802f066600641a1870b0e2a17b42d7808101ee039c121871b03de0aa415082ab05c60a3437487170e4a0c3c25b80a30582097a07bc227047208ec380871b05c606fc14b82150b760c3a073c32b064a037e3ef87e3146101e60098b4f01be004c10f845f15822ae40e8807909261f1c3e18831064a))))) (q (q (q (ReplayFast.packedGroup 6 0x3042e642eb86ca099a173c02f14390b8e1b0800a85c3115c4bd426786fa099a16fc00912d90b76587888885af04b448242d586ca2e2a168c04f01290b2621282888583017c2b642bf969e213c0f888da857316344c541c981be0ae40e48996857b039446d42b981be209210bc0550216085a073c02301cd0ad601789d314690abe072888085130df45ad868e8197117c03880730442032c59d41ed86fa17942f489dd0bde18240f2ca8115ea102c1c741ab931626044c380d9110106260d5829682a7115c12940d986be002a02ec431078219e44f3841700ba0a2202bc10b0d9607b40f2805702b2054c5b986330c69015e365810b00ae0624322831500e2036431a42a985622602151ca810afe057214fc15302b22efa130c13504c10a7609186510ad62bf214cca0915f903ce0ff83b5026a10fc079811b079229f2130c10103fe081c21f84a903060b3c14f82ed065904664de89d915e1043e022826080ef042c08c405380ee01cc029810e852f0a845a142958356207a147cb530afe28d2146c457071109de221827683df0afc0f7417582ea29da0cac3370329029e26080a6832711cc0c9428782b2192a103c135040d0a161c085d68507114c584427d86d6284213cc37d007e2a7c57c40bd8096144c247848b040a119405e4277865225420b5c35f02d509ae017835f0e61099e1c88539143509861bc83631551097e00a87bc84b315ec57a42578bde2bd2129c02f0fe60d1210dc21b043a15e2045c579011509460968a0914650926254813503fe2d141034177804a05da11fc21f0d5108f61058266847710ec352408b8416022a11bcb5b072108c62b5820b1519029e14980a704c108b611682310e3e149c39542318a4a14d4391422d8a6614c428f872081970324065808e84470f6c345422181220bcc047421b807e2d4210cc66f16cd001e303838500fa001c551421580261eaa104c05b06ad07fe09a8101045907de01a89ee83e32d3c072417b807e2cc20bac25304aa2cd20b8cb4f001100ee01d822702e200243d541718eda00ec105803b02f600ec11382850506089435081fd033207fc15c824f0d661aec0f881f70a3a05c435c85410a7a1af435f84b3052a133c2e3865d099905c610a82b90076089c35082510d6a093c359827d084a05c435b82d105de1afc36081ef0c460b9a0b8c2150b7a27742df838502ea05c403f894d0e8507de0f882150b7e0e1401d8227050a0a0c112827d06621adc10481f6842b16f44ee85bf070a1d1c32b8766841300ec185817500fe1d920fbc03b04120c2c3c081f70ecd082601d87e50ee207de1be8b5b072507c601d823300761df43eb875d0eda11c41be82b316b60014000839302e21efa0dac35f022905ee24c87d68277082c4aa403b8f2e00ec3be876d05060a1c0af875d024605041be807f0ad60e144ee86510c0e2a0409d838f01ca10843d189e70f4d04ee3ae812300fe05ec1be81410ad62774043803d15021944141828702be290c01b803506ba12bc2558461036a1a543428699047204ec34d82d503e211e434e41b5895e12ac521803708c20d7412786970d321a4c0ce81b483e31eec33c87d2836b1e1433c878682f705043ae81230ad60df44ee8087007a2a041c286070ca207c439c873b14e20df41c780e5044104461af80e481f32a2c2b5406f86ca039201dc77d03ee1e5c5a780f9007601bc08881b502f61ccc0058740836b08643a6417b83a21d72088c06f0e6e1d2c3b98a930f4501be037873706c61e8a037c365140100ee5a78215041200ec39b874b0ee60884519812d01c615c42cb817b043e2e6a01dcb4f04a6095402d801f007601bc005875c80df2d3c143827d022209443b187410ef204b403780e303f204ec0da87a084131e9c10487d2842b2d3c56f40f983ee1e5c5a782150e6e1e9c3a581230cf615ac1c285ef0c0e086c3d1805b14e21e9c02d822104a6095400f80390f062d3c39b81230cf60e14303856b13b615cc2aa8083071e0dc410f86590f6204f407c807917720dbc3ce87b3037e0bac09c84330a261bea110c4210852293c3d9421b969e1cdc1bc804506c60c341c783b9084210a452687b284332d3c10d8218843b0e14530421b83be280400542198f7607443a042158eba1f5c5a78adf0015082639d81df0ead07de3cb8283050e100c0b1866481bb0ed406e41f5851e0aec12f82e081bb00d408280dc83df12ec5a541e1884a26920efc3650015076e2fa85fc83ab0fb41dd41d1805e0d7c4e1810683930d8c4cf41bd87f605ea0ddc12b005a02020dcc13d0cd506de2148392836b0ac437241b1854601da0d3c10b08861ac20d2c4db07c5068609c83bc832f02645b6419185da058a0c6c4ff0a0d046e1d8809d0169045e08b811b001a0dd40fb416f807e0ad207bc3b500d9039607b800b11e6002c4e2800b1226089c072883d02de15e42f8860715e610840c6893d02d61e3c4dc83a700aa0dac08589e514320fa433e881f0d8506365798335025a2d4c4ef8a171396031c0bfca75137105be00583851466112c49e82cb131d03963ea80e482bb0de455f40e5805e01f42b785e906861e3c19a80e5097a01f42b785650ad60d3401f86f7053618540bb407580aa0dac03a84e707d10396017815d0f1e00bc03e856f0bd20d0c25e8565069a1bdc072829b04f2) (ReplayFast.packedGroup 6 0x2ec4444011829e01841a3836d06c60134074806d02d20e2445088890022213c0228761044e085419b843f04921b3c42e842304ce22a45bc832b09261994560845f047e28c455382ab04ee15341fe83e88023009c022836306f20cdc0f68343002227742f7824b02ee1a1c5408ab702ba05340a584d1038618242b28069035a074c31f401186c6009c0f68343161a12f402283370ac218145b4806902ba074c0cd80c7002202fc050839b036505de4ee85ef049a2a020a7c389009a01b40a7835f0fee0afc0bb88a1017702ec453417780da0d7c1a3804d01d20afc5a7824905962174157817381320cb20a7c04d111104261af83790ad615bc2f785650bd22adc1538b6916160dbc0e0829b088a12f40b9404d8712013408481d1029d0426026814f15c604241af8379008a0c3419b856b0ade15942f482a716d22c2c1b781d30336030c1cb845902ee06ca0a7c06d009a0d7c0f880d910790136026838880af053c4d5404d868e015c174804d022b00b4517404d80da015c1a382e906f2236c5a781c9005a2ac451284150ae610a421284930aaa26ac02689a480af01b402b802d06f22ac420a856b06a627742f789ab022a236c15f866d047e209401e83e0822b0de45128a81073e2bd420589a480af01b41ae8363044e08544128b4f00ae236c12489a5142a2412036c11510f60e24036835f0a2204540b582de822b0e24036835f022a0dd445341cf8396073a1f3c00910a10736571856f0aca15ac2f7835f0f1e154c25e8379005e0e640e682a686eb0de4036835f005e0e640b583d0869f10142e9422180560e62036c34f06f20d1c444838912d6236c0168221156220942b9804f14720f9c17483eb134a10c44d4849906160e64214835d1356284c09e8375120a0ed4036822993fe26040e5822886eb26a4558856b13b615cc515802d0f5a1ea44bf819706ea0fcc1f88a4b08f6114422a82b116b1013602689a887d7109418589a887cf20944f68a6b134a04f4124866b120906de24a81b6809b01344c143e1839626221dec37906c6008c1cc434f871222241de896a811315ac02589dd0bde02245408205027a12341a7859487bf12541ecc42306490ef64318ab08673108c4b442df85be233a196c1290659031e2bc85f1018d0cb60258338824b05041588125022d07563ff8009103506d601481d481d30ba444488a701d210a421288a911420e2405d81b5077a213c43d8493043e260a074c35f02ba181c30285e70bde2d74074884300960a3c1518af510e204f41dc832c81d3057430485650c0a17bc30385e702e200243f5822701d10f5e21486dc87a30024479434b8386137c5038466821f01841af843d06f2057408786070c0a036c2f385ef161a2b1c1d383b906da0f82054c04506c60de4014815d0696043c303860501c6179c2f78b0d068602a418643cb91822d3c4a043bd86f20d7c2ba43b3851a0ccc1b686d086931344269834881d30d7c0228029021e2d9c03480e906850ba6174892e873f0de403e8a250ad6108458942e9927a219c17480d912510ba649e8867073e2464174849906f2001c3c5439f801209ac0b58499116d0e6624c841483632c740d843398dde22ea05dc0bb16b90ba61af892885a711c44f8427588622c4a133c0270c0e181430485e70aca0d0c1a08069033605da126c40b158d086643381df127907561bc8363066e148410c8a2904c62c7c30386050c121114229850d14f617bc2b2863d0c820e64563837f0a86188406181d4812b299404a41cf860e08d20e6c1cf04e9030601f837d004e2c841338391151207340e986070c0a17742d889dd010e03041748551031e11c4565847d08f613ac25c84510a860ce4008839f14f5084e01f837d0c0a18244ee85650112021c37b8a1b0426084406085988497092c126854e854325a400488ca84e30b4c57541af854206bc13843b186461532084c10914c10ebe1b189f6875b0de45898ad683c30784494434b86f205742f9834a81df161c07742eb80520baa1d0c02f13f5069626a81a4872b00bc59e438d801222121c3c0091341041e1b0810686ff00a4580423b893a08ea1b7c02f06850d6e21889e6850b008c142424185e2090205ec381017900960128b6a8147030c0514357805a0c921a9c9a9092a267a1a6c02f068b082c4fd433f87020012198c2b1022d067e006819e865b10c420c401b86f6006a162c13112090af615e88cc8527146c24740a38526028c25d82c50b09029e06180a683130b4c0c4423d959201fa04aca57012903b62c380ec83e7215c093812110c1071e24581c7091d0016105823d08e2001400081f313ae2c62194c4db0c650176172805c830b15cc558415782ae0612192c37d09e90c7e1b5846916450c565668ab0861f0dec211830b80fa288c347430989b613641a9423789320df411b40578872015a110c36311c102ee1af85e50bd22c4c304842102b9027604e8039027209a41d880ba82c708840b1405f80be11ac1ab42758c4a2d9a078c05506d62792053c0a70cbe03c2077c0c301dd09ce262827281af1314152827481a3035c068423b865608ea182c361156d0c061ed83d90a99095601f8300849f0d9459041f7849e09540fb42158f2e1d743eb87c3042a00ea180c9dd15c10bf61be823c85f315cc1738a2b074e193c24042ef85d2)) (q (ReplayFast.packedGroup 6 0xe0c002889a8117003c045422186ca08da104c011137107c6008889283db0a244274007800e1a3a0f3c499087a1b74212886683cb008c18541e38616109449f41d7884a2f020eac441026e0c8c0e983dd15b9074e22085050761074642d88b3039b0e0c0024015803a00520dac1b512ed071e0aa89a4838712640aa41b5939622840da89be83830dac282814d063a0c4c08741b5934a002401782fd11e105561468154836723c40d5c37d000903de21e80f6833f07f4357419b88e227e41058bc91495047601483651451045e09582b1023a020410285730ad60b442aa89db027a045a0cacb4f12d505de1b28a26803308b400c40178986005a068c4bf0b51005600a80d082d72e54132416789a20a0a069c0d302cd058e174892c81fb09cc15280fd0b8103461d180d082bb07240a740d181a20f220a7c89301ca265a0a6c36b0141052e02a836b140504c609888d90282249a098c149028622e2077c05501de0dac02f8b62821f017c184810e8123016c0488208802f194c27380168223041c4e3410f94a229fc145410d806e085a084c81d123a038c47e410793560d9441f40b7876e02da077c4db171103b619c897c81d3071c112848e8033006437140d985ea0bcc24740cb81962082037c8a9107e01bc4d540cb86ca2602061c03f051d02f6234848a817729844c484150ad608ac12a408786fa00fc043813d06b502462428090811f058c04740af93ba082c4a640a986d60d52050c43d0481021602a827c80cf051c1284057809e04ac4c8404f8ca2273200dc25b0262006a026c10b159d0116093812b115d006e0cf80ae8023013400d8a610036013402783bd004601141b1801103320de419b856b0ade0e142f785650c0e2b1c55b8a5d00ce0e3c14d81c1018607642d1863b0c36119c252846d069e0eea027c9a9003605ac00d804f01b202ea027c01b02d601341b1801b002206641bc804f044e021405085630be2041c1538b69158e2adc14d81c10186076409380568143006c1c28ae280af03b42d5404f803601340088199039a0b7a026c04f003605ac00d835f009a0de402b8065801620f202bc02f00ca015a042c01b002206640848ac280cb0e640ea40578012201a027c825009b013c00d804d002207a41a3806500ae047c034812b035501a60fc810c80cb006c026804f01b20d1c0348057010a019416281aa810b015c00d804d009e0364065405780d2013c11382150036013406c801103d200dc1bc834700ae0ba4407807f0ad6277434382050f5e19141218493067608f2032c04f009600440f481f9048a0214249820506762a2202bc0690036013402780d906f201fc2b5838513ba181c3438065036e081402b89a480d30284027c0a9009e01a44b540a9809e01b64b580091199013e00d804d06f2001405e80a9009e047c00d804d093209ac00881f70f5e01b446d40a9809e006c1a380a8809f006c026849904d600441bc80bf06ba013c355886d11b5013e05e801b009a12641358379017e0d74008834705d221b403f85731472236c1b9804f045102f6074896b009a006c1bc8005017903a603480bc81970d1c16b82e881770de41af80ba817f126411e40bd809a004401b80bd06ba0d7c3d587af11b6013c06540bd80360de405d896b0442241205dc02f00120e6415e404d803601345a78111135102a609182e881432d3c15f835f11b5013602689a880db0cbc0f581e3146201da026c04d00d305ac00d404d87a226a200dc34705ba01a400d804d00960a3c450404d9112028403680690152125400d8347057e22a445087f7084a0132054c37900da0e4430285ef0692028415f80bc80db01a400d80110332214405d888b11462d3c21280a90ff101a61a382dd017e01a407480c700da02fa074c01b111622ac214815d04ea181205fc34705ba229c050884f043e02fc2498495130622a205fcb4f06f20e4430285ef069202f63ad8889036a1fda036c4310759009e2b387f48037006c45380bd01d2229c05e806d068e0ba4013801b06c618144ee85ef15022bd409e83b909a616543aa88a5092a06d444340bd80da009c00d8363017901b601380bf068e0ba44278a971141009e00d8363114e0de419b802700da006c4538471032a1814074c521018f1254454406d868e0ba405f8227042a0044028884e809b00a40874027804e013453d405188be199424e832b08860bc411f81e71461006e008834705d202fc028801b114e089c10a8379087e01b401b81e9101e0afc05e88a9092a0e4430289dd0bde2a0457a813d07720b0c2ca87590c8901b6008834705d202fc028801b114e1fd40748069018e0eb2028c35d05fe01b2026c04d15e618144ee85ef1502103c57a401b8806229c05f8227068e0ba40088199087e052c041804b029a00dc0f4810b101e01440a788a9092a108c00d8a890d3e19fc30281bf053617bc0eb8af501de16aa0a7c49d034e170c0b3414d8296229c0138379066e1fbc53d804d15e60a8c302840f04ad013620484050099052e05f82bf0fed02f605f80bd114103a63f38a970fe9031e24a87fa817b127405e40bf90f60d1c16e80a1046e229a05dc3e7111502864278009111101b61a383ae80d3284c555813d0772013612c8a80804f0de42bc85f10c0e0792008c347009a03a4008838900da089c10a8059109e) (q (ReplayFast.packedGroup 6 0x108c0f64075803205c4007801f961e004411b88488033003c0b880a3005e0c3c00c8a750365006600881ab11c5005e0078017003200dc10b80b28033028c007849b0405005e0b8800f0146126c08380370032213c0f8814b0396028c28e801714ea126c44088a1060e04a411a4019801e028c24d8107006e05c40088ae30ae628e400c88e311a6073c0a54019845a003e4b9800f00320e1c4764019801e0224051851d092e01d409b801911d600244f68903133a06e403b4019826e10fc085820703fe172400c82cf01e6055c46b88c308ae007a044c38d1095005e21f836b02a2081c0ff82c7035e0a5c0c4801680eb028c4c584f7092e003c03a83cd072a235c481802b022d01d64c5813502561bc2007c9c5001e020c03a80890ea21d4c09b843f06d629d402a835500be06941e28130811329d40e689be80eb226c051898b09ee066a00cc133021602dc01a843f076a01d2007c0f91136023400c80a3092e003c09b8089024e1a32044c903120e2b8c1c08088811b226c051800f092e00644c5830709ee100c0b48061079a01fc2b98a2b14721764300847d090208d411982cd08de06740df820f052207742d185ab0b5a19cc315866306a210b455d85368033028c24b800f0872100c085816900c2027c00c80d70dce1c440b280ea803300d40518497087214744c5830701ba081c0ff8a5b098e142427884170836056450580190e0e0a541ea80fc801f044c007889d121e00ac1a289b0801f044c051849702e605fc0cf8899111e0fbc1c181490416003c2bc808c833f049c09b868c82e7262c27b898b033e066c44c8173111d066e24b819a833f242c038885a82ff020c0e8890a8227028c28e80f3806a042c07940f9913a2684061c34d1361028e0bf80c3008a03e4061804513da29d4089804514ea030c0088893018600440228a7513da028c0b0c8d506fa0582051c0c3008a10e40858499033e0c8c17882db15ba074c09b80a309da0f6c2728517006e0a7c2e0419f818600440228a75093227b4001800511c5044e008811282ff0114061801114ea25ba098c31b06220a2a089c8970356239a084c37d10c9041e146822881f300440bf40e994ea07c2061c04514ea27b406180cf8a260a1c07440c392fa27244d9889f067e23ba05bc26d016d02fe0088890816700444cb40ab81f201fa054c05501510116003804510f5015e0618844808b02ac0da804500ae001c4be80b301ee247421280c9021202fa059c00712fa015c0598044819300244b540bf91fa247403388cc8167023c10a81c08157015c00381d512f9015e003805712d5023e008896e811713641ac4057800e06d443d800912c601c44664045800e25ca00fc2f915c5001e02289a9008a06d4055849900ae001c44681d710c1001e0da8045000e02ac02b811309320dec357808b00b618c404780c901aa033c57d835d017e0e6408f81f30042008c016801f016606a440b408b80220dec1748823084a079202bc0ab093206d41bd8007008a04c402b808b104e2234011810681172b740e9808b0022220c02d8222811712641bd80110116208c01181c90829041e0838414826302ac02281b500ae0dec0ea888d000a237a045c05b15ba088c0e94007826202ac0da804500ae001c045888906f61a3c303838500fe0dcc0f9411b971e1e92089c4990235022e01d842512560704174400780ae02ac0088131008a001c0e281d51335001e02b8131036a02ac022808b033e0dec003408b802212641bd84210226211c1f781490115044e09b803702c20dcc0a581cb03c616fc2de83850b622774548807f022622c20f1c36b00aa08d417b81a506a9067e144884682c3001446a405780ae02aa098c0ab0932067a08dc16102621a6a055c045133d01c6581856b1479011602283d1044a011403881b506f602aa087c029049d02ae41e88a7021e00a41b2803f00fa26242b5822b0155043e41e82d5114d01c602283d1036a089402287d70236043c01b820900aa0dac0428071122624f445381c381b61094033410f939e082401b814b03d60dac220810b0652015418f8355021e0efc18c81c2823708940da80450fae046c4e741c38ad2053208dc2090712229c558856b03822c0c4c7404f80122012022c225001201140da804f023621ac164885282370dec01781e2809f08940048045093206d4027811b03ae210208dc37b005e0c2c21288bc809f089402281b5045a079a022c225093206d41bd8009009e01140e181d50235070e00488f5109e0c8c56e8441026e18bc1da813d0cd622d208dc80905aa214a022c04f044a06d4004884f005e01f42b98a2b09320cd408d804506f61754469411b873a081a027c225009e046c11682210ff5046e0ea822500af1264468404f8386089402b811b06e622a4017807d0ad6013c093891482370c8c2828add03a60c041e7822d0a8e07c202bc1c3044a06d408d88a9005e01f402b856a823700dc24c822d023607c40a581cb02522cba0d2c62f01b22d22094c5bd1102217409486508237042c2208011026a07dc103811b076a140427d81a509620c7c44941c383860892101c2030d5d035e10383b504e1028e0e9850515ba04dc0b4810b076a0f3c199828d01ae1bac393872f0dfa028c38c422d805e0bf2112c225138908a619982030e25089600488eb036a) (ReplayFast.packedGroup 6 0x12740504059805e002c296883a80af2054402829d107100b60218025002e006403a83c108622aac02b802d06ba20f408886cd102a10a424a84830db9015e02d8a7100ca1fda013c043002e0064013805900ae20343f68801053a263202bc33500ae1fa43fa87f9001e2e8a02bc12b158615cc2b5855500ae276c2b38125100501660138011004a005c00c80590fe2037c0724059804e010c01280170032014401640578ffa194440940278086009400b801900b2009c0658056804f0cd403c87e9004e1fd43fc83ef0b1e11c41bd837680f304ac561856b13b620542b3883880b3004402c806f8fe220b4035c0df0015016610f805b0cb204f453880570fee04ac5618573011615aa02bc0e10fd901461ae805c808700640128051002e010a028c0171079010e00987f6805b03943fb4025903a005e00c8025005a010c00b802906ca0144015811d0722115c3038605070a277402b803f0aae043c1758667151206fc14d81d900b2168a02bc04306ca00ac1c88607070a0024014807d10890146021897d10fa01444bc402d88620064012801712fa00b402b8495093e1b74214891c80b30bbc03e874880af0d9443e82df123e0df4073842915f100b621a8025002e25f400c800900520d9402b83a7161a17944ed83b512f61254016826313ce0dc41be813d108a25fc45640578032009421a8a5b050e05a400b897d001208544bd8495005a0f0403a849f02aa0b0436c80bd0dae066455386530d06029c363402d802200a41b28877045e232200bc0250032002400b851d06ca00b4021804500ae124c16a402d955600941e0808e802f110428e8025003200240148365002e010c022849304c60e441d38607070a01ac29f8059005a0b54422406b8802016608f8ac310f5005e00c8025001200a41b28059074e2aac067849304c60f0400b40598032009456e8a13027a2aac4b1800900520f040088877119204ac01f810880af21e402b885e80a3108c0bb404386fa0dec150402d830e02340c54025842a00640378025005a0d9402188a713960dec3a2404386ca0cd4021841f16a500b634882090d220ba41b2833503be010c02c805106f600b445483ef08e2125454e405986ca0eca021c1df1141009600c8011004a26e400881df1125009602c801900f2022404a836506b604f409189df158615ac2b7857113b615942438597122623a407181970132010c0358179004a0aec0684095914e01e6037805900320d940ef8089043e196409e80750a26217445480e3024210a40de807881130854037805b171e087c5d3825d08d211ac04a807507821464044405980de006410a8059043101be00c836501ca213c453801900de228401f833505a501be00c836501ca229c00c81df109e028c008801903be0d94433814f00ea0d6c289813d00de10a413c40bd850e0d6c1e0841305822a9a051c01903be213c008801903be00a41b2821506fa028c0cc875f0eb61d840a782130722124c24a806f0a2608ec555850109f60f1c05e84b081470064014837d03be0d943af875b051a0e240608343092a179403789dd14de284a04fc18f106e2b8a046c13d01b60a0200cc96b00322092045c55513b60cc203bc42506ad0066008801900ed022621883a501ea138a03bc8890022057446d837d14c215ac4ee8667027a0d6c57889a480eb10c4593404d89b6022a016c8a908462282015c493092a011200fc6070bba27a200cc691132d005e1bc86f88003005c43d8001002e25aa000c001002e25cc008810d12dd0006000849f002e00644b18add074e0e2417082e6803300042498389037615cc4bd82e1145627a200bc0190056005c00f8011023605aa015c01f0056004400b804d110500ae00c810d002e26a400f801102c1007e4cf8017801200ac00b8019021a007a015c89b002f002400b801900560044016402b8032005c0158000802f005c026c10d0031005e47580170185006603a888900ea006403b8631009a0adc0fd82a90d4501de03a8077135206ac46d4077933e01d60008493001201d41c4884f0276229a03ac077003200040fe8389005e01f42b589dd092601d41e88a7506d60d5c10589cb164625342418485081a1c1203bc957138a01d60178457175e061200cc0190166267a00cc01903e2226a00cc009005e006400888e305fa082200dc59f090e006a026c001026e013424f402d821a238a015c0370926085c1be802f05fa00aa00fc011003e2252010cae3005a15ca00cc9c5002f26bc19f88ea801f0df41bd884c8003005c4bd80170032003c05184950a3a00040ca88c6800321d41be801112ca29d44b480ed0726181c302838513ba01f400088ba8033005c43d800f00da00bc0518011092a25bc53a83d912ed005e00b800f0146126c0108037003200444cc8a7506d6052c4d386ab03960dec21188dd07261834016ca39165d00ae5828b8a8043005c00780a309360064445894f0022266453a8021134d006600b8019114d00861bd842306290066007801701460f441048a75093600bc19284231395005e00b80191111005e085800f0022006400b80a300ea00840168a7506d61aac46c830f00561724458402d8f4a05ac46a40218022126c4cb8a75005a05d40e38021061d00b646088d9005a0c3a03ac1ab001d006600c8171001e028c03a8a751142)))) (q (q (ReplayFast.packedGroup 6 0x1e00188ea800b000c000891a8007006c00b8011000629d40078007000a272c00c8b14802f00141044011801e000c1138001003d003e002897b002e0044007800302e20014479800f000a000c0128a75053a272a012c00f000a000c0b88b0501c9006e007800302e2001447940118006003c0b880050022005c072801b127a0cec001401b800a24f4007800302e2005c00880e506ba00141c486cb06662c1c0e5808512260b2c1ae802f131e06c4225825b0d8a15cc2b7833d0035007e002893c802f00144534011800a000c000891e801f26a4002c01f0932009c007801715c60e143038b150022000c0b88005027d007e0078027002e009401d800302e200140158055003e29d41b5804d14a6036c08288b5146604b42b883850b2e181c478837b084a2c540db8181092623d417b803c803f000c0158055001e009c00b8025007605c4002801f06ba0134036838914ea2ac4478838506f602a402f8607078a2c540db8493008e23d200fc00f002e00140058511003d00ae0088017000605c400288e2804f000c0078017004a05c400288bc804b000c0098000802f009c0018017093202cc53a8025004e2b4c0074025870a181c012402780b2005e0018017169e032200bc8db000b003c1be8005001e000c01380550056005c000891d14ea0dac042897714a6070c47e40178056000c013800f005a07a40a8800300aa002c1ae801314a60d54066805f042a00bc1be803101b601340f48037002e01f41c28607036e03bc2ef83d300660e4c249815b122a019c4e640338006109402489cc8063000c02a8a53009a07a401b8a7501f624ec1aa805f01de177c1e983df127e12740ad402d800600ac0f48027001e00c40168151000601541b58a5301b624140b481e100ce2692015c0270066000c000800f07122474558838514ea181c0158b1512ed00ce013800f0066002c1ae837d002600bc001821500c20a341c48ab1070a181c02781b7156215cc2aa859f145600bc238809f0422010a027c00300aa0134054805f14ea0f1449d83df127e012624e8047864e00f605483bf063e2cdc0a64033805a009c0018215001e0df4018803307122ac41c28607036e26944d58b1509260702019c16900220df4001806107122ac42b58571070a27742cb8607008e1ea43d689a5130207840a38a3516a604bc0be804906ce0bec18185f704f500c601889290596000a018c00f005a26940388980805b000c53a8027811e009c001800f03d200b4059800b00260ba41ae8011000626d40a38425056a00f44ff8a531212036c128402d804e085400181e9006e003c008837d00620ba4059802f00160d742f0847100fa0acc1c282050c0e06dc4dd849d0526014a013c00f0022009c4a1896511ee1442013c003001e0044030802d00620ba40138495132e26d41c4802f051a2b8c15a84710ae60124515859f0aaa010a016c00f00220ccc041803105d200b424a8997029e26ec146838b086e1b6a016c011005a265c14689e8804f0044019802f004e26d2019c011129201dc4ca40318022004c4cb401f80060f2c0b888be801f000c4448171009e003c11380011142213c1648866801f085443d8003003e00dc0f4800f0926031c0f88055015203bc1b585df062e145452983d30a95003e0278889000605c400f81e90062228400781f110ce054421283930c162172018c031003e000c0858689111205c4027800f066a10fc00e876110ba11c4322818b0586047c09e85908063013c001801f006e085c05f401f9112007c11381fd0c85007e0018215111229a41998171009e016c00f84930056031c21e803103e2219c0e0842504021c3a018c3890666000c165801d034e220442e827f04b609bc362401f90f6016c4448a690062219c00f8b14806322245348333000605c4027800f003a0554018835d0d9608e432140318022000c3688a2906d600c401988f880b7013c45040598006089c000892880af04e4034404f81d2000a021c47f031e15dc56581a30522169c0f7402d86fa193451585af0c1a15f403f816d0725009e2128324803318140a380ae802f29d4001c003104a000c00889970006005c0168a610ad6277446d803f003222ec4d24019800600b4530856b13ba005c04388da802f005c0018019005a008c24c8227004e26941bd830f082a01141ae8090805b000c4444027957209742448074804b2c544d240179352000e00b80250006009c11687f6804f000c41e4025800600b400bc01100060094013806e8007005c001804306fa0d94003817a8087005c0018365046e013c00880431129013e01f837d00520d9405d404386b604f425a8579043a229a001c0170086000c113800900520d940274003802e010c11380030012004447184310932089c1e088bd149a23d424f83d680070d940148017044e00240218003009f013c1bd88f0809f0e64427401d887e04d425483b50202092401c80b50306007417680d2800710fc113800900520d94001835b109e04f41cc804f06e22882001c499044e0024008884907321e3c52f8003074e0312027c4990732297c3c784f30159001e11384930936001a021c017044e0f42016c227009d009e0218027004a005c00c8215005a1fdc02b8b8f005e205402c835d15f620e41bd83bf107a2b540c6805b107e2a640db405b8642) (ReplayFast.packedGroup 5 0x3a009c001001e2d3c035803a800f00045a782e3005500165c7801880070d7406f800105ca009a000c007007601a400780050002000c00a801307ea098200ac01d000700ec034800f01060004002800306ba02c401c801507820ed421883f500ea0d6c28d8b4102be0f8c04d86530171005603f80248007000402e80210006003c00a80170436013200ac00f0002017403f40038002021400240018076006c0018493001e005403b8001039200b4034804b070200bc19a807d0f1e154c1d0856b097a113c10685ef04960d2457a8477072e06b40b3863d1496174c2748542802b005400740038006003c00d8069067e00b2008c077001d000e00780770076000c00780050106004200ac02f145e0092008c0e506ba10c41da81c9006a041416380890ca6097c05c4003801e00440108003002a02ac0234015804200bc040856b13ba2a040b1829d003d00460078005010603dc008836d0392039436983530079004607b8139076a020c08280570342040c05b80150ba20f941ae80e50066011c08a8010803b0014041801c800b00ec034806d000a003c01880370872004c014803f0082006c03e835b0ad6049c09e89dd13b6291a01bc403007e009401b88e900a2006a020c361067e1444029804f050a0e142f38b1315862c2c2b080a506fd00de1b083810052038c0b783c30ac615840a285e713ba17bc1a183410d0e2b44182844f069500c6036800f000a04640134005805600ec036800f000a00c40008025003628cc2b589dd0d0e082c0164031801e020c0728005160e004c012804100350016015803b00d200141998031051a025a018c005001e020c072806d002600941b58b2308ca0a341a38a33025a15cc1298a2b0b3e15541d483ab0712091c238818f03262b2c23f84eb00e2076c02d4021828201e2002c00f011600ac002804900b229d40e68042800b00140008a7500ca018402f806714660e0c0a38230800b00dc02a836b00e6072c53a8005008a0082002ca75000a0a74018408b81e200aa022c493092e011202bc1e900ad02265558a1301aa03640af4087813a063203fc29d004d01e60a4804c80ef00ec00980688007000c15c407180061f12037c003131501b6001890c80d3000c4e2406780062702032c003126d0186001890e80bf000c4ba405b80060da202cc00312cd014e0018792809f000c3c8404d800624ca024c0031341011e00189928087000c4ce403d8006268a01dc003133d00ce00189248063000c4b8402d800625ca015c0031065009e00189be804b000c49a401f800626b200dc003135d006600187b4802f000c40840118006252a007c0031135)) (q (ReplayFast.packedGroup 2 0x1c0028123169e00ac011807b0ad6276c5be82ad028615cc2aa8003043e089c10a8013002a196457d8ad500de0f1413481f90322021c16c40178002003c0058b4f0056008c03d85710b2e15cc2cf822708ae054c0d1859d0982018c14c8179084e07d2001c0010806003c5a780690076000c005401581fe) (q (ReplayFast.packedGroup 1 0x15ac4ed800316fa024c006814314e6005c01d40038006009a002c003004e00ec0008b4f0056003c011812300f615ac4ed8a7300da0004007800b06ba) (ReplayFast.packedGroup 0 0x1d8001001200440128069000a0e24000800f02462d3c015802300f6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19260 : (runProg 6 (evenMask 217) (s19260,get4 s19260 0) p19260).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1376 := (m.upC 26 0 [10, 58] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [58] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 51] [58] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6675 := (m.poolC false [46, 51] [58] 0 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6699 := (m.poolC false [51, 63] [58] 0 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h13 h21 h22 h38 h52 h72 h77 h85 h102 h108 h110 h116 h119
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u102 (R u101 Z1889 101) 102)
  have u97 := (R u102 (R u101 Z1890 101) 102)
  have u109 := (R u102 (R u101 Z1891 101) 102)
  have u117 := (R u102 (R u101 Z1892 101) 102)
  have u69 := (R u102 (R u101 Z1893 101) 102)
  have u104 := (R u110 (R u102 (R u101 Z1933 101) 102) 110)
  have u98 := (R u110 (R u102 (R u101 Z1936 101) 102) 110)
  have u118 := (R u110 (R u102 (R u101 Z1939 101) 102) 110)
  have u70 := (R u110 (R u102 (R u101 Z1940 101) 102) 110)
  have u44 := (R u108 Z2223 108)
  have u46 := (R u110 Z2329 110)
  have u55 := (R u119 Z2806 119)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u13 (R u1 Z212 1) 13) 37)
  have good : Claims4 f s19260 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z6737,(R u1 Z3 1),(R u1 Z3 1)⟩,(R (R (R Z1146 u70 70) u85 85) u118 118),(R u110 (R Z2378 u109 109) 110),Z3668⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z6988 u52 52) u70 70) u116 116),(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,(R u91 Z1381 91),(R (R Z2779 u22 22) u38 38),(R (R Z4745 u8 8) u72 72)⟩,⟨⟨(R u108 Z604 108),(R Z7248 u98 98),(R u108 Z604 108),(R u108 Z604 108)⟩,Z1617,(R u110 Z3196 110),Z5376⟩,⟨⟨(R Z803 u8 8),(R (R (R Z7693 u52 52) u98 98) u116 116),(R Z803 u8 8),(R Z803 u8 8)⟩,(R u37 Z1971 37),Z3415,(R Z6338 u118 118)⟩⟩,⟨⟨⟨Z35,(R (R Z6835 u52 52) u116 116),Z35,Z35⟩,(R u119 Z1193 119),Z2435,Z3722⟩,⟨⟨Z463,(R (R (R Z7027 u52 52) u70 70) u116 116),Z463,Z463⟩,(R u91 Z1422 91),(R u57 Z2919 57),(R (R (R Z4799 u8 8) u22 22) u72 72)⟩,⟨⟨(R u13 Z672 13),Z7435,(R u13 Z672 13),(R u13 Z672 13)⟩,Z1647,Z3270,Z5737⟩,⟨⟨(R Z906 u22 22),(R (R (R Z7745 u98 98) u104 104) u118 118),(R Z906 u22 22),(R Z906 u22 22)⟩,Z2086,Z3496,(R Z6522 u118 118)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z6886 u70 70),(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z1251 u72 72),(R u110 Z2477 110),Z3791⟩,⟨⟨(R u27 Z518 27),(R Z7085 u98 98),(R u27 Z518 27),(R u27 Z518 27)⟩,Z1512,(R u57 Z2956 57),(R (R Z4825 u8 8) u72 72)⟩,⟨⟨(R u13 Z726 13),(R Z7502 u98 98),(R u13 Z726 13),(R u13 Z726 13)⟩,(R Z1734 u38 38),Z3307,(R Z6018 u118 118)⟩,⟨⟨(R u27 Z945 27),(R (R Z7809 u104 104) u118 118),(R u27 Z945 27),(R u27 Z945 27)⟩,(R u108 Z2201 108),Z3550,(R (R (R Z6613 u52 52) u104 104) u116 116)⟩⟩,⟨⟨⟨Z141,(R (R Z6936 u70 70) u98 98),Z141,Z141⟩,Z1331,(R (R Z2592 u98 98) u118 118),Z3862⟩,⟨⟨Z570,(R Z7137 u104 104),Z570,Z570⟩,(R u27 Z1554 27),(R (R Z3076 u44 44) u52 52),(R (R Z4890 u8 8) u72 72)⟩,⟨⟨(R Z772 u77 77),(R (R Z7563 u52 52) u116 116),(R Z772 u77 77),(R Z772 u77 77)⟩,Z1822,Z3351,(R (R (R Z6088 u52 52) u70 70) u116 116)⟩,⟨Z1016,(R u108 Z2271 108),Z3617,(R (R Z6699 u52 52) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z6747,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1150 21),Z2386,Z3691⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R (R (R (R Z6997 u52 52) u70 70) u98 98) u116 116),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,(R u91 Z1388 91),(R u119 Z2850 119),(R (R Z4758 u8 8) u72 72)⟩,⟨⟨Z608,(R (R Z7261 u52 52) u116 116),Z608,Z608⟩,Z1622,(R Z3206 u118 118),(R Z5461 u22 22)⟩,⟨⟨(R Z828 u72 72),(R Z7702 u118 118),(R Z828 u72 72),(R Z828 u72 72)⟩,Z2019,Z3439,(R (R Z6385 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6851,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1206,Z2455,Z3759⟩,⟨⟨Z478,(R (R (R Z7033 u52 52) u70 70) u116 116),Z478,Z478⟩,(R u91 Z1428 91),(R u121 Z2932 121),(R (R (R Z4804 u8 8) u22 22) u72 72)⟩,⟨⟨(R u13 Z677 13),(R (R (R Z7449 u52 52) u98 98) u116 116),(R u13 Z677 13),(R u13 Z677 13)⟩,Z1651,Z3274,Z5839⟩,⟨⟨Z914,(R (R (R (R Z7763 u52 52) u98 98) u116 116) u118 118),Z914,Z914⟩,Z2126,Z3512,(R (R (R Z6553 u52 52) u98 98) u116 116)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z6892 u70 70),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u57 (R u27 Z1267 27) 57),(R u57 Z2497 57),Z3814⟩,⟨⟨(R u91 Z544 91),Z7109,(R u91 Z544 91),(R u91 Z544 91)⟩,(R Z1524 u22 22),(R u121 Z2980 121),(R (R Z4852 u8 8) u72 72)⟩,⟨⟨(R u13 Z739 13),(R Z7522 u98 98),(R u13 Z739 13),(R u13 Z739 13)⟩,Z1786,Z3314,(R Z6055 u70 70)⟩,⟨⟨Z985,(R (R Z7816 u104 104) u118 118),Z985,Z985⟩,Z2222,Z3568,(R Z6625 u104 104)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z6943 u70 70) u118 118),(R Z164 u8 8),(R Z164 u8 8)⟩,Z1350,(R u119 Z2632 119),Z3873⟩,⟨⟨Z582,(R Z7147 u104 104),Z582,Z582⟩,(R u27 Z1570 27),(R u57 Z3111 57),Z5015⟩,⟨⟨Z777,(R Z7647 u98 98),Z777,Z777⟩,(R (R Z1843 u44 44) u52 52),Z3359,Z6135⟩,⟨Z1027,(R u108 Z2275 108),Z3635,(R Z6716 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z6785 u104 104),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1160 21),Z2404,Z3701⟩,⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),(R Z7004 u70 70),(R (R (R Z349 u69 69) u72 72) u103 103),(R (R (R Z349 u69 69) u72 72) u103 103)⟩,(R u27 Z1396 27),(R u119 (R Z2857 u103 103) 119),(R (R Z4766 u8 8) u72 72)⟩,⟨⟨Z612,(R (R Z7283 u52 52) u116 116),Z612,Z612⟩,Z1635,(R Z3237 u55 55),(R Z5490 u22 22)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R (R Z7729 u52 52) u116 116),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R (R Z2034 u8 8) u38 38),Z3449,(R Z6461 u104 104)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z6858 u104 104),(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z1224 u8 8) u22 22),(R u110 (R u108 Z2462 108) 110),Z3773⟩,⟨⟨Z485,(R Z7043 u98 98),Z485,Z485⟩,(R u21 (R u13 Z1455 13) 21),(R u121 Z2945 121),(R (R (R Z4811 u8 8) u22 22) u72 72)⟩,⟨⟨Z688,(R Z7458 u118 118),Z688,Z688⟩,Z1657,Z3281,(R Z5953 u70 70)⟩,⟨⟨Z930,(R (R Z7773 u104 104) u118 118),Z930,Z930⟩,(R u110 Z2150 110),Z3519,(R (R Z6558 u98 98) u118 118)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z6898 u70 70) u118 118),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u121 (R u91 Z1293 91) 121),Z2548,Z3830⟩,⟨⟨(R u91 Z554 91),Z7119,(R u91 Z554 91),(R u91 Z554 91)⟩,Z1541,(R u57 (R u27 Z3014 27) 57),(R (R Z4862 u8 8) u72 72)⟩,⟨⟨Z755,(R Z7531 u104 104),Z755,Z755⟩,Z1791,Z3319,(R (R Z6070 u70 70) u104 104)⟩,⟨Z1001,(R u108 Z2253 108),Z3575,(R (R Z6676 u52 52) u116 116)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R Z6954 u70 70),(R Z189 u72 72),(R Z189 u72 72)⟩,Z1355,(R u37 (R u21 Z2710 21) 37),Z3879⟩,⟨⟨(R Z591 u44 44),(R (R Z7163 u52 52) u116 116),(R Z591 u44 44),(R Z591 u44 44)⟩,(R u91 Z1591 91),(R u121 Z3132 121),(R Z5098 u22 22)⟩,⟨⟨Z787,(R Z7662 u104 104),Z787,Z787⟩,(R u37 Z1879 37),Z3376,Z6166⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),(R u37 (R u13 Z2294 13) 37),Z3644,(R Z6722 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z6802 u52 52) u116 116),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u119 Z1181 119),(R (R Z2430 u103 103) u109 109),Z3715⟩,⟨⟨(R u13 (R u1 Z411 1) 13),(R (R Z7011 u70 70) u104 104),(R u13 (R u1 Z411 1) 13),(R u13 (R u1 Z411 1) 13)⟩,(R u27 Z1400 27),Z2875,(R (R Z4778 u8 8) u72 72)⟩,⟨⟨(R u13 (R Z640 u5 5) 13),(R Z7424 u98 98),(R u13 (R Z640 u5 5) 13),(R u13 (R Z640 u5 5) 13)⟩,Z1642,(R u119 Z3251 119),Z5639⟩,⟨⟨Z883,(R (R Z7738 u98 98) u118 118),Z883,Z883⟩,(R u57 Z2070 57),Z3473,(R (R Z6479 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z6874 u52 52) u116 116),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1240,(R u108 Z2468 108),Z3782⟩,⟨⟨Z509,(R Z7072 u98 98),Z509,Z509⟩,Z1500,(R u57 Z2951 57),(R (R Z4819 u8 8) u72 72)⟩,⟨⟨(R u110 Z716 110),(R Z7467 u104 104),(R u110 Z716 110),(R u110 Z716 110)⟩,(R u37 (R u1 Z1677 1) 37),Z3299,Z5994⟩,⟨⟨Z934,(R (R (R Z7791 u52 52) u116 116) u118 118),Z934,Z934⟩,Z2170,Z3539,(R (R Z6588 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z6908 u70 70),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1319,Z2561,Z3840⟩,⟨⟨Z560,(R Z7132 u98 98),Z560,Z560⟩,Z1548,(R u121 (R u91 Z3040 91) 121),(R (R Z4879 u8 8) u72 72)⟩,⟨⟨Z760,(R (R Z7543 u104 104) u118 118),Z760,Z760⟩,(R Z1815 u97 97),Z3331,(R Z6084 u70 70)⟩,⟨(R Z1011 u52 52),(R u108 Z2260 108),Z3603,(R (R (R Z6691 u52 52) u116 116) u118 118)⟩⟩,⟨⟨⟨(R Z193 u72 72),(R Z6977 u70 70),(R Z193 u72 72),(R Z193 u72 72)⟩,(R u27 Z1376 27),Z2764,Z3884⟩,⟨⟨(R u108 Z598 108),Z7206,(R u108 Z598 108),(R u108 Z598 108)⟩,Z1608,(R Z3181 u46 46),Z5176⟩,⟨⟨(R Z798 u8 8),(R Z7679 u118 118),(R Z798 u8 8),(R Z798 u8 8)⟩,(R u37 Z1959 37),Z3384,(R Z6222 u118 118)⟩,⟨Z1132,(R u110 (R u102 Z2372 102) 110),Z3661,(R (R Z6728 u70 70) u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z6743,(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R Z1147 u70 70) u118 118),Z2382,Z3670⟩,⟨⟨Z300,(R (R Z6992 u70 70) u98 98),Z300,Z300⟩,(R u91 Z1383 91),(R u119 Z2837 119),(R (R Z4747 u8 8) u72 72)⟩,⟨⟨Z605,(R (R Z7249 u98 98) u104 104),Z605,Z605⟩,Z1618,Z3197,Z5379⟩,⟨⟨(R Z825 u72 72),(R Z7697 u104 104),(R Z825 u72 72),(R Z825 u72 72)⟩,(R u37 Z1973 37),Z3432,(R Z6362 u98 98)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z6839 u98 98),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u119 Z1194 119),Z2443,Z3750⟩,⟨⟨Z471,(R (R Z7028 u70 70) u118 118),Z471,Z471⟩,(R u91 Z1423 91),(R u57 Z2921 57),(R (R (R Z4801 u8 8) u22 22) u72 72)⟩,⟨⟨(R u13 Z673 13),(R Z7444 u98 98),(R u13 Z673 13),(R u13 Z673 13)⟩,Z1648,Z3271,Z5751⟩,⟨⟨(R Z908 u22 22),(R (R Z7747 u98 98) u104 104),(R Z908 u22 22),(R Z908 u22 22)⟩,(R u121 Z2106 121),Z3508,(R Z6534 u98 98)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z6887 u70 70),(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1252 u72 72),(R u108 Z2480 108),Z3810⟩,⟨⟨(R u27 Z522 27),(R Z7087 u104 104),(R u27 Z522 27),(R u27 Z522 27)⟩,Z1516,(R u121 Z2973 121),(R (R Z4828 u8 8) u72 72)⟩,⟨⟨(R u13 Z728 13),Z7503,(R u13 Z728 13),(R u13 Z728 13)⟩,(R Z1735 u38 38),Z3310,(R Z6030 u70 70)⟩,⟨⟨(R u27 Z954 27),(R Z7811 u104 104),(R u27 Z954 27),(R u27 Z954 27)⟩,(R u108 Z2203 108),Z3551,(R (R (R Z6614 u52 52) u104 104) u116 116)⟩⟩,⟨⟨⟨Z161,(R Z6937 u70 70),Z161,Z161⟩,Z1344,(R (R (R Z2593 u98 98) u116 116) u118 118),Z3864⟩,⟨⟨Z576,(R (R Z7141 u52 52) u116 116),Z576,Z576⟩,(R u27 Z1558 27),(R u108 Z3094 108),(R (R Z4900 u8 8) u72 72)⟩,⟨⟨(R Z773 u77 77),(R (R Z7639 u52 52) u116 116),(R Z773 u77 77),(R Z773 u77 77)⟩,Z1825,Z3352,(R (R Z6090 u70 70) u118 118)⟩,⟨Z1018,(R u108 Z2272 108),Z3620,(R (R Z6700 u52 52) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z6760 u52 52) u116 116),(R u1 Z10 1),(R u1 Z10 1)⟩,(R u21 Z1151 21),Z2389,Z3692⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R (R (R Z6998 u70 70) u98 98) u118 118),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,(R u91 Z1393 91),(R u119 (R (R Z2853 u103 103) u117 117) 119),(R (R Z4761 u8 8) u72 72)⟩,⟨⟨(R u108 Z609 108),(R Z7267 u104 104),(R u108 Z609 108),(R u108 Z609 108)⟩,Z1626,Z3211,(R Z5467 u22 22)⟩,⟨⟨(R Z829 u72 72),(R (R (R Z7708 u52 52) u104 104) u116 116),(R Z829 u72 72),(R Z829 u72 72)⟩,Z2028,Z3441,(R (R Z6386 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z6852 u52 52) u116 116),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1208,(R (R Z2456 u44 44) u46 46),Z3762⟩,⟨⟨Z480,(R (R Z7035 u70 70) u118 118),Z480,Z480⟩,(R u91 Z1429 91),(R u121 Z2934 121),(R (R (R Z4806 u8 8) u22 22) u72 72)⟩,⟨⟨(R u13 Z679 13),(R Z7452 u98 98),(R u13 Z679 13),(R u13 Z679 13)⟩,Z1652,Z3276,Z5851⟩,⟨⟨Z920,(R (R (R Z7765 u52 52) u98 98) u116 116),Z920,Z920⟩,Z2137,Z3514,(R (R (R Z6554 u52 52) u98 98) u116 116)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z6893 u70 70) u104 104),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u57 (R u27 Z1269 27) 57),Z2511,Z3816⟩,⟨⟨(R u91 Z546 91),Z7113,(R u91 Z546 91),(R u91 Z546 91)⟩,(R Z1525 u22 22),(R u121 Z2981 121),(R (R Z4856 u8 8) u72 72)⟩,⟨⟨Z742,(R (R Z7523 u98 98) u104 104),Z742,Z742⟩,Z1787,Z3315,(R (R Z6062 u70 70) u98 98)⟩,⟨⟨Z989,(R (R (R Z7843 u52 52) u116 116) u118 118),Z989,Z989⟩,(R u108 Z2250 108),Z3570,(R Z6627 u104 104)⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z6945 u70 70),(R Z166 u8 8),(R Z166 u8 8)⟩,Z1351,(R u119 Z2639 119),Z3874⟩,⟨⟨(R Z587 u44 44),(R (R (R Z7148 u52 52) u104 104) u116 116),(R Z587 u44 44),(R Z587 u44 44)⟩,(R u27 Z1571 27),(R u57 Z3112 57),Z5043⟩,⟨⟨Z778,(R (R (R Z7648 u52 52) u98 98) u116 116),Z778,Z778⟩,(R u108 Z1853 108),Z3372,(R (R Z6153 u52 52) u116 116)⟩,⟨Z1029,(R u37 Z2287 37),Z3639,(R Z6717 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z6788,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1162 21),Z2418,Z3707⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),(R (R (R Z7005 u52 52) u70 70) u116 116),(R (R (R Z350 u69 69) u72 72) u103 103),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,(R u27 Z1397 27),Z2859,(R (R Z4768 u8 8) u72 72)⟩,⟨⟨(R u13 Z621 13),(R (R (R Z7287 u52 52) u116 116) u118 118),(R u13 Z621 13),(R u13 Z621 13)⟩,Z1636,(R u119 Z3245 119),(R Z5495 u22 22)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R (R Z7733 u98 98) u104 104),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R (R Z2035 u8 8) u38 38),Z3463,(R Z6463 u104 104)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z6859 u52 52) u104 104) u116 116),(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z1225 u8 8) u22 22),(R u110 Z2464 110),Z3775⟩,⟨⟨Z506,(R Z7045 u104 104),Z506,Z506⟩,(R u21 (R u13 Z1461 13) 21),(R u57 Z2947 57),(R (R Z4813 u8 8) u72 72)⟩,⟨⟨Z709,(R Z7463 u104 104),Z709,Z709⟩,Z1658,Z3282,(R Z5954 u70 70)⟩,⟨⟨Z931,(R Z7775 u104 104),Z931,Z931⟩,(R u110 (R u108 Z2155 108) 110),Z3521,(R Z6566 u98 98)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z6900 u70 70),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u121 (R u91 Z1295 91) 121),Z2558,Z3833⟩,⟨⟨(R u91 Z555 91),(R (R Z7124 u52 52) u116 116),(R u91 Z555 91),(R u91 Z555 91)⟩,Z1544,(R u57 (R u27 Z3015 27) 57),(R (R Z4864 u8 8) u72 72)⟩,⟨⟨Z757,(R (R Z7535 u52 52) u116 116),Z757,Z757⟩,(R (R Z1812 u97 97) u103 103),Z3322,(R (R Z6072 u70 70) u104 104)⟩,⟨Z1003,(R u108 Z2256 108),Z3577,(R Z6678 u118 118)⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R (R Z6955 u52 52) u70 70) u116 116),(R Z190 u72 72),(R Z190 u72 72)⟩,Z1356,(R u37 (R u21 Z2719 21) 37),Z3880⟩,⟨⟨Z593,(R (R (R Z7167 u52 52) u116 116) u118 118),Z593,Z593⟩,(R u91 Z1596 91),Z3158,(R Z5099 u22 22)⟩,⟨⟨Z790,(R (R (R Z7663 u52 52) u104 104) u116 116),Z790,Z790⟩,(R u37 Z1880 37),Z3378,(R Z6194 u98 98)⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),(R u37 (R u13 Z2296 13) 37),Z3645,(R (R Z6723 u70 70) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z6819 u98 98),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1182,(R (R Z2432 u103 103) u109 109),Z3716⟩,⟨⟨(R u65 Z434 65),(R (R (R (R Z7012 u52 52) u70 70) u104 104) u116 116),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u27 Z1402 27),Z2879,(R (R Z4780 u8 8) u72 72)⟩,⟨⟨(R u13 (R Z642 u5 5) 13),(R Z7426 u104 104),(R u13 (R Z642 u5 5) 13),(R u13 (R Z642 u5 5) 13)⟩,Z1644,(R u119 Z3257 119),Z5711⟩,⟨⟨Z887,(R Z7740 u98 98),Z887,Z887⟩,(R u57 Z2074 57),Z3475,(R (R Z6480 u52 52) u116 116)⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u98 98),(R Z6875 u118 118),(R (R Z87 u70 70) u98 98),(R (R Z87 u70 70) u98 98)⟩,Z1242,Z2471,Z3784⟩,⟨⟨Z510,(R Z7074 u104 104),Z510,Z510⟩,Z1501,(R u57 Z2953 57),(R (R Z4822 u8 8) u72 72)⟩,⟨⟨(R (R Z718 u70 70) u77 77),(R (R Z7479 u52 52) u116 116),(R (R Z718 u70 70) u77 77),(R (R Z718 u70 70) u77 77)⟩,(R u37 (R u1 Z1678 1) 37),Z3303,Z6010⟩,⟨⟨Z935,(R (R Z7793 u52 52) u116 116),Z935,Z935⟩,(R Z2193 u44 44),Z3540,(R Z6590 u118 118)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z6909 u70 70) u104 104),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1324,(R Z2563 u52 52),Z3854⟩,⟨⟨Z565,(R (R (R Z7133 u52 52) u98 98) u116 116),Z565,Z565⟩,Z1549,(R u121 (R u91 Z3041 91) 121),(R (R Z4883 u8 8) u72 72)⟩,⟨⟨Z768,(R Z7545 u104 104),Z768,Z768⟩,(R (R Z1817 u97 97) u103 103),Z3337,(R (R (R Z6085 u52 52) u70 70) u116 116)⟩,⟨(R Z1012 u52 52),(R u108 Z2263 108),Z3613,(R (R (R Z6692 u52 52) u116 116) u118 118)⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z6978 u52 52) u70 70) u116 116),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,(R u27 Z1377 27),(R (R Z2776 u22 22) u38 38),Z3891⟩,⟨⟨(R u108 Z600 108),(R (R Z7211 u52 52) u116 116),(R u108 Z600 108),(R u108 Z600 108)⟩,Z1609,(R u110 Z3187 110),Z5177⟩,⟨⟨(R Z799 u8 8),(R (R (R Z7682 u52 52) u116 116) u118 118),(R Z799 u8 8),(R Z799 u8 8)⟩,(R u37 Z1960 37),Z3385,(R (R Z6333 u52 52) u116 116)⟩,⟨(R (R Z1142 u70 70) u85 85),(R u110 (R u102 Z2373 102) 110),Z3663,(R Z6730 u70 70)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z6744 u52 52) u116 116),(R u1 Z6 1),(R u1 Z6 1)⟩,Z1148,Z2383,Z3689⟩,⟨⟨(R (R Z321 u5 5) u8 8),(R (R (R Z6993 u70 70) u98 98) u104 104),(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,(R u91 Z1384 91),(R u119 Z2839 119),(R (R Z4751 u8 8) u72 72)⟩,⟨⟨(R u108 Z606 108),(R (R (R Z7253 u52 52) u98 98) u116 116),(R u108 Z606 108),(R u108 Z606 108)⟩,Z1620,(R u110 Z3200 110),(R Z5430 u22 22)⟩,⟨⟨Z826,Z7700,Z826,Z826⟩,Z2016,Z3433,Z6366⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z6844 u52 52) u98 98) u116 116),(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1195 u85 85),Z2444,Z3752⟩,⟨⟨Z472,(R Z7030 u70 70),Z472,Z472⟩,(R u91 Z1424 91),(R u57 Z2926 57),(R (R (R Z4802 u8 8) u22 22) u72 72)⟩,⟨⟨(R u13 Z674 13),(R (R Z7445 u98 98) u104 104),(R u13 Z674 13),(R u13 Z674 13)⟩,Z1649,Z3272,Z5776⟩,⟨⟨(R Z909 u22 22),(R (R (R Z7759 u52 52) u98 98) u116 116),(R Z909 u22 22),(R Z909 u22 22)⟩,(R (R Z2112 u97 97) u109 109),Z3509,(R Z6536 u98 98)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z6889 u70 70),(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1253 u72 72),(R u57 Z2490 57),Z3811⟩,⟨⟨(R u27 Z524 27),(R (R Z7091 u52 52) u116 116),(R u27 Z524 27),(R u27 Z524 27)⟩,Z1519,(R u121 Z2976 121),(R (R Z4832 u8 8) u72 72)⟩,⟨⟨Z729,(R (R Z7508 u52 52) u116 116),Z729,Z729⟩,(R Z1737 u38 38),Z3311,(R Z6035 u70 70)⟩,⟨⟨(R u91 Z971 91),(R (R (R (R Z7812 u52 52) u104 104) u116 116) u118 118),(R u91 Z971 91),(R u91 Z971 91)⟩,(R u108 Z2205 108),Z3563,(R (R (R Z6615 u52 52) u104 104) u116 116)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z6938 u70 70) u104 104),(R Z162 u8 8),(R Z162 u8 8)⟩,Z1345,Z2594,Z3866⟩,⟨⟨Z577,(R Z7142 u118 118),Z577,Z577⟩,(R u27 Z1564 27),(R u108 Z3097 108),Z4909⟩,⟨⟨(R Z774 u77 77),(R Z7643 u98 98),(R Z774 u77 77),(R Z774 u77 77)⟩,Z1831,Z3353,(R Z6098 u70 70)⟩,⟨Z1021,(R u108 Z2273 108),Z3632,(R Z6706 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z6782,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1154,Z2392,Z3694⟩,⟨⟨(R Z326 u5 5),(R (R Z7000 u70 70) u98 98),(R Z326 u5 5),(R Z326 u5 5)⟩,Z1394,(R u119 (R (R Z2855 u103 103) u117 117) 119),(R (R Z4764 u8 8) u72 72)⟩,⟨⟨(R u108 Z610 108),(R (R (R Z7268 u52 52) u104 104) u116 116),(R u108 Z610 108),(R u108 Z610 108)⟩,Z1628,Z3234,(R Z5470 u22 22)⟩,⟨⟨Z830,(R (R Z7723 u52 52) u116 116),Z830,Z830⟩,(R Z2032 u38 38),Z3443,(R (R Z6387 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z6853 u118 118),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1219,(R (R Z2457 u44 44) u46 46),Z3763⟩,⟨⟨Z481,Z7041,Z481,Z481⟩,Z1447,(R u121 Z2936 121),(R (R (R Z4807 u8 8) u22 22) u72 72)⟩,⟨⟨Z682,(R Z7453 u104 104),Z682,Z682⟩,Z1654,Z3278,Z5852⟩,⟨⟨Z921,(R Z7771 u104 104),Z921,Z921⟩,(R (R Z2140 u44 44) u46 46),Z3515,(R (R (R Z6555 u52 52) u98 98) u116 116)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z6896 u70 70),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u57 (R u27 Z1270 27) 57),Z2541,Z3817⟩,⟨⟨(R u91 Z548 91),(R (R Z7114 u52 52) u116 116),(R u91 Z548 91),(R u91 Z548 91)⟩,(R Z1526 u22 22),(R u57 (R u27 Z3003 27) 57),(R (R Z4858 u8 8) u72 72)⟩,⟨⟨Z744,(R (R (R Z7527 u52 52) u98 98) u116 116),Z744,Z744⟩,Z1788,Z3316,(R Z6066 u70 70)⟩,⟨⟨Z992,(R (R Z7845 u52 52) u116 116),Z992,Z992⟩,(R u108 Z2251 108),Z3572,(R (R Z6673 u52 52) u116 116)⟩⟩,⟨⟨⟨(R Z167 u8 8),(R Z6950 u70 70),(R Z167 u8 8),(R Z167 u8 8)⟩,Z1352,(R u37 Z2706 37),Z3875⟩,⟨⟨(R Z588 u44 44),(R (R Z7149 u104 104) u118 118),(R Z588 u44 44),(R Z588 u44 44)⟩,(R u91 Z1585 91),(R u57 Z3118 57),(R Z5091 u22 22)⟩,⟨⟨Z781,(R (R Z7649 u98 98) u118 118),Z781,Z781⟩,(R (R (R Z1867 u98 98) u104 104) u116 116),Z3373,(R (R Z6154 u52 52) u116 116)⟩,⟨Z1032,(R u37 Z2290 37),Z3641,(R Z6720 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z6789 u52 52) u116 116),(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1173 u55 55),Z2427,Z3708⟩,⟨⟨(R (R Z352 u69 69) u103 103),(R (R Z7006 u70 70) u118 118),(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,(R u27 Z1398 27),Z2873,(R (R (R Z4769 u8 8) u22 22) u72 72)⟩,⟨⟨(R u13 Z628 13),(R (R Z7289 u52 52) u116 116),(R u13 Z628 13),(R u13 Z628 13)⟩,Z1640,(R u119 Z3246 119),Z5545⟩,⟨⟨(R u65 Z859 65),(R Z7736 u98 98),(R u65 Z859 65),(R u65 Z859 65)⟩,(R (R Z2037 u8 8) u38 38),Z3470,(R (R Z6477 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z6860 u104 104) u118 118),(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R Z1227 u8 8) u22 22),(R u110 Z2465 110),Z3776⟩,⟨⟨Z507,(R (R Z7049 u52 52) u116 116),Z507,Z507⟩,(R u21 (R u13 Z1467 13) 21),(R u57 Z2948 57),(R (R Z4814 u8 8) u72 72)⟩,⟨⟨(R u110 Z710 110),(R (R (R Z7464 u52 52) u104 104) u116 116),(R u110 Z710 110),(R u110 Z710 110)⟩,(R u37 (R u1 Z1666 1) 37),Z3284,(R Z5955 u70 70)⟩,⟨⟨Z932,(R (R Z7787 u52 52) u116 116),Z932,Z932⟩,(R u110 (R u108 Z2156 108) 110),Z3522,(R Z6572 u104 104)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z6906 u70 70),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u121 (R u91 Z1296 91) 121),Z2559,Z3835⟩,⟨⟨(R u91 Z557 91),(R Z7128 u98 98),(R u91 Z557 91),(R u91 Z557 91)⟩,Z1546,(R u121 (R u91 Z3029 91) 121),(R (R Z4867 u8 8) u72 72)⟩,⟨⟨Z758,(R Z7536 u118 118),Z758,Z758⟩,(R (R Z1813 u97 97) u103 103),Z3326,(R Z6081 u70 70)⟩,⟨Z1006,(R u108 Z2257 108),Z3578,(R (R (R Z6689 u52 52) u116 116) u118 118)⟩⟩,⟨⟨⟨Z191,(R (R Z6972 u70 70) u98 98),Z191,Z191⟩,Z1357,Z2754,Z3881⟩,⟨⟨(R u108 Z595 108),(R (R Z7169 u52 52) u116 116),(R u108 Z595 108),(R u108 Z595 108)⟩,(R u91 Z1598 91),Z3167,Z5158⟩,⟨⟨Z793,(R (R Z7664 u104 104) u118 118),Z793,Z793⟩,(R u37 Z1885 37),Z3380,(R (R Z6218 u52 52) u116 116)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),(R u110 (R u102 Z2369 102) 110),Z3656,(R Z6726 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z6825 u52 52) u116 116),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u119 Z1183 119),(R Z2433 u103 103),Z3718⟩,⟨⟨(R u65 Z441 65),(R (R (R Z7013 u70 70) u104 104) u118 118),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u27 Z1403 27),(R u119 Z2894 119),(R (R Z4782 u8 8) u72 72)⟩,⟨⟨(R u13 (R Z643 u5 5) 13),(R (R Z7430 u52 52) u116 116),(R u13 (R Z643 u5 5) 13),(R u13 (R Z643 u5 5) 13)⟩,Z1645,Z3264,Z5732⟩,⟨⟨Z898,(R (R Z7743 u98 98) u104 104),Z898,Z898⟩,(R u57 Z2076 57),Z3491,(R Z6494 u98 98)⟩⟩,⟨⟨⟨Z88,(R (R (R Z6878 u52 52) u116 116) u118 118),Z88,Z88⟩,(R Z1248 u72 72),(R u110 (R u108 Z2473 108) 110),Z3786⟩,⟨⟨Z511,(R (R Z7078 u52 52) u116 116),Z511,Z511⟩,Z1504,(R u57 Z2954 57),(R (R Z4823 u8 8) u72 72)⟩,⟨⟨Z724,(R (R (R Z7483 u52 52) u116 116) u118 118),Z724,Z724⟩,Z1726,Z3304,(R (R Z6014 u52 52) u116 116)⟩,⟨⟨(R u27 Z938 27),(R Z7795 u118 118),(R u27 Z938 27),(R u27 Z938 27)⟩,(R u108 Z2197 108),Z3545,(R Z6609 u104 104)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z6913 u52 52) u70 70) u116 116),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1329,(R (R (R Z2588 u98 98) u116 116) u118 118),Z3859⟩,⟨⟨Z566,(R (R Z7134 u98 98) u118 118),Z566,Z566⟩,Z1550,(R (R Z3073 u44 44) u52 52),(R (R Z4885 u8 8) u72 72)⟩,⟨⟨Z770,(R (R Z7557 u52 52) u116 116),Z770,Z770⟩,Z1818,Z3339,(R (R (R Z6086 u52 52) u70 70) u116 116)⟩,⟨(R Z1013 u52 52),(R u108 Z2265 108),Z3615,(R (R Z6697 u52 52) u116 116)⟩⟩,⟨⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R Z6979 u70 70) u118 118),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,(R u91 Z1378 91),(R (R Z2777 u22 22) u38 38),(R (R Z4741 u8 8) u72 72)⟩,⟨⟨Z602,(R (R Z7234 u52 52) u116 116),Z602,Z602⟩,Z1610,Z3188,Z5179⟩,⟨⟨(R Z801 u8 8),(R (R Z7684 u52 52) u116 116),(R Z801 u8 8),(R Z801 u8 8)⟩,(R u37 Z1962 37),Z3388,(R (R Z6334 u52 52) u116 116)⟩,⟨(R (R (R Z1144 u70 70) u85 85) u118 118),(R u110 Z2374 110),Z3665,Z6733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z6745 u118 118),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u21 Z1149 21),Z2385,Z3690⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R (R Z6996 u70 70) u98 98),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,(R u91 Z1385 91),(R u119 Z2841 119),(R (R Z4757 u8 8) u72 72)⟩,⟨⟨(R u108 Z607 108),(R Z7257 u104 104),(R u108 Z607 108),(R u108 Z607 108)⟩,Z1621,(R u110 Z3203 110),(R Z5460 u22 22)⟩,⟨⟨(R Z827 u72 72),(R (R Z7701 u52 52) u116 116),(R Z827 u72 72),(R Z827 u72 72)⟩,Z2017,Z3437,Z6382⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z6847 u98 98),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1201,Z2445,Z3756⟩,⟨⟨Z475,(R (R (R (R Z7031 u52 52) u70 70) u116 116) u118 118),Z475,Z475⟩,(R u91 Z1426 91),(R u57 Z2929 57),(R (R (R Z4803 u8 8) u22 22) u72 72)⟩,⟨⟨(R u13 Z676 13),(R Z7448 u98 98),(R u13 Z676 13),(R u13 Z676 13)⟩,Z1650,Z3273,Z5824⟩,⟨⟨Z910,(R (R Z7760 u98 98) u118 118),Z910,Z910⟩,Z2117,Z3510,(R Z6550 u98 98)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z6891 u70 70) u98 98),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u57 (R u27 Z1258 27) 57),(R u57 Z2493 57),Z3813⟩,⟨⟨(R u27 Z531 27),(R Z7108 u98 98),(R u27 Z531 27),(R u27 Z531 27)⟩,(R Z1521 u22 22),(R u121 Z2979 121),(R (R Z4834 u8 8) u72 72)⟩,⟨⟨Z733,(R (R Z7518 u52 52) u116 116),Z733,Z733⟩,Z1765,Z3313,(R Z6042 u70 70)⟩,⟨⟨(R u91 Z980 91),(R (R (R Z7814 u52 52) u104 104) u116 116),(R u91 Z980 91),(R u91 Z980 91)⟩,Z2207,Z3564,(R (R (R Z6616 u52 52) u104 104) u116 116)⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R (R Z6942 u52 52) u70 70) u116 116),(R Z163 u8 8),(R Z163 u8 8)⟩,Z1347,(R (R Z2616 u52 52) u55 55),Z3868⟩,⟨⟨Z579,Z7144,Z579,Z579⟩,(R u27 Z1566 27),(R Z3100 u116 116),(R Z4962 u22 22)⟩,⟨⟨(R Z776 u77 77),(R (R Z7644 u98 98) u104 104),(R Z776 u77 77),(R Z776 u77 77)⟩,(R (R Z1842 u44 44) u52 52),Z3357,Z6110⟩,⟨Z1026,(R u108 Z2274 108),Z3633,(R Z6713 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z6784,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1156,Z2395,Z3696⟩,⟨⟨(R (R (R Z348 u69 69) u72 72) u103 103),(R (R Z7001 u70 70) u104 104),(R (R (R Z348 u69 69) u72 72) u103 103),(R (R (R Z348 u69 69) u72 72) u103 103)⟩,(R u27 Z1395 27),(R u119 (R (R Z2856 u103 103) u117 117) 119),(R (R Z4765 u8 8) u72 72)⟩,⟨⟨(R u108 Z611 108),(R (R Z7269 u104 104) u118 118),(R u108 Z611 108),(R u108 Z611 108)⟩,Z1631,(R Z3236 u55 55),(R Z5488 u22 22)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R (R (R Z7727 u52 52) u116 116) u118 118),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R (R Z2033 u8 8) u38 38),Z3446,(R (R Z6388 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6855,(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R Z1222 u8 8) u22 22),(R (R Z2458 u44 44) u46 46),Z3764⟩,⟨⟨Z484,Z7042,Z484,Z484⟩,(R u21 Z1449 21),(R u121 Z2943 121),(R (R (R Z4809 u8 8) u22 22) u72 72)⟩,⟨⟨Z685,(R (R Z7457 u52 52) u116 116),Z685,Z685⟩,Z1656,Z3280,Z5858⟩,⟨⟨Z924,(R (R (R Z7772 u52 52) u104 104) u116 116),Z924,Z924⟩,(R u108 Z2147 108),Z3517,(R (R (R Z6556 u52 52) u98 98) u116 116)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z6897 u52 52) u70 70) u116 116),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u121 (R u91 Z1284 91) 121),Z2547,Z3823⟩,⟨⟨(R u91 Z550 91),(R Z7115 u118 118),(R u91 Z550 91),(R u91 Z550 91)⟩,Z1539,(R u57 (R u27 Z3012 27) 57),(R (R Z4861 u8 8) u72 72)⟩,⟨⟨Z749,(R (R Z7528 u98 98) u118 118),Z749,Z749⟩,Z1789,Z3317,(R Z6068 u70 70)⟩,⟨⟨Z995,(R (R (R Z7850 u52 52) u116 116) u118 118),Z995,Z995⟩,(R u108 Z2252 108),Z3574,(R (R Z6675 u52 52) u116 116)⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z6951 u70 70) u104 104),(R Z188 u72 72),(R Z188 u72 72)⟩,Z1354,(R u37 Z2708 37),Z3876⟩,⟨⟨(R Z590 u44 44),(R Z7151 u104 104),(R Z590 u44 44),(R Z590 u44 44)⟩,(R u91 Z1586 91),(R u57 Z3124 57),(R Z5092 u22 22)⟩,⟨⟨Z784,(R (R Z7656 u52 52) u116 116),Z784,Z784⟩,(R u37 Z1878 37),Z3375,(R (R Z6155 u52 52) u116 116)⟩,⟨(R Z1039 u116 116),(R u37 (R u13 Z2291 13) 37),Z3642,(R (R Z6721 u70 70) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z6796 u98 98),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1180,(R (R Z2429 u103 103) u109 109),Z3713⟩,⟨⟨Z406,(R Z7008 u70 70),Z406,Z406⟩,(R u27 Z1399 27),Z2874,(R (R Z4771 u8 8) u72 72)⟩,⟨⟨(R u13 (R Z639 u5 5) 13),(R (R Z7407 u52 52) u116 116),(R u13 (R Z639 u5 5) 13),(R u13 (R Z639 u5 5) 13)⟩,Z1641,Z3247,Z5611⟩,⟨⟨(R u65 Z866 65),(R (R (R Z7737 u52 52) u98 98) u116 116),(R u65 Z866 65),(R u65 Z866 65)⟩,(R u57 Z2067 57),Z3472,(R (R Z6478 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z6862 u104 104),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1228,(R u108 Z2467 108),Z3780⟩,⟨⟨Z508,Z7070,Z508,Z508⟩,(R (R Z1494 u77 77) u85 85),(R u57 Z2950 57),(R (R Z4815 u8 8) u72 72)⟩,⟨⟨(R u110 Z713 110),(R (R Z7465 u104 104) u118 118),(R u110 Z713 110),(R u110 Z713 110)⟩,(R u37 (R u1 Z1672 1) 37),Z3289,(R Z5990 u98 98)⟩,⟨⟨Z933,(R Z7788 u118 118),Z933,Z933⟩,(R u108 Z2159 108),Z3524,(R (R Z6586 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z6907 u70 70) u98 98),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1307,Z2560,Z3839⟩,⟨⟨(R u91 Z558 91),(R (R Z7129 u98 98) u104 104),(R u91 Z558 91),(R u91 Z558 91)⟩,Z1547,(R u121 (R u91 Z3038 91) 121),(R (R Z4872 u8 8) u72 72)⟩,⟨⟨Z759,(R (R (R Z7542 u52 52) u104 104) u116 116),Z759,Z759⟩,(R (R Z1814 u97 97) u103 103),Z3327,(R Z6082 u70 70)⟩,⟨Z1010,(R u108 Z2259 108),Z3602,(R (R (R Z6690 u52 52) u116 116) u118 118)⟩⟩,⟨⟨⟨(R Z192 u72 72),(R Z6973 u70 70),(R Z192 u72 72),(R Z192 u72 72)⟩,(R u27 Z1365 27),Z2758,Z3882⟩,⟨⟨Z596,(R Z7192 u98 98),Z596,Z596⟩,Z1606,Z3173,Z5172⟩,⟨⟨Z796,(R (R Z7678 u52 52) u116 116),Z796,Z796⟩,(R (R u37 (R Z1888 u5 5) 37) u38 38),Z3382,(R (R Z6220 u52 52) u116 116)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),(R u110 (R u102 Z2370 102) 110),Z3658,(R (R (R Z6727 u52 52) u70 70) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z6830,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,(R u119 Z1184 119),(R (R Z2434 u103 103) u109 109),Z3721⟩,⟨⟨Z459,(R (R Z7015 u70 70) u104 104),Z459,Z459⟩,(R u91 Z1421 91),(R (R (R Z2911 u104 104) u116 116) u118 118),(R (R Z4792 u8 8) u72 72)⟩,⟨⟨Z671,(R Z7431 u118 118),Z671,Z671⟩,Z1646,Z3269,Z5735⟩,⟨⟨(R Z904 u22 22),(R (R (R (R Z7744 u52 52) u98 98) u104 104) u116 116),(R Z904 u22 22),(R Z904 u22 22)⟩,(R u57 Z2083 57),Z3495,(R (R Z6520 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z6880 u52 52) u116 116),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1249,(R u110 (R u108 Z2474 108) 110),Z3789⟩,⟨⟨(R u27 Z515 27),Z7083,(R u27 Z515 27),(R u27 Z515 27)⟩,Z1507,(R u57 Z2955 57),(R (R Z4824 u8 8) u72 72)⟩,⟨⟨(R u13 Z725 13),(R (R Z7485 u52 52) u116 116),(R u13 Z725 13),(R u13 Z725 13)⟩,Z1732,Z3305,(R (R Z6016 u52 52) u116 116)⟩,⟨⟨(R u27 Z941 27),(R (R (R Z7808 u52 52) u104 104) u116 116),(R u27 Z941 27),(R u27 Z941 27)⟩,(R u108 Z2198 108),Z3546,(R Z6611 u104 104)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z6934 u70 70),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1330,(R (R (R Z2590 u98 98) u116 116) u118 118),Z3861⟩,⟨⟨Z567,(R Z7136 u98 98),Z567,Z567⟩,Z1552,(R Z3074 u52 52),(R (R Z4886 u8 8) u72 72)⟩,⟨⟨(R Z771 u77 77),(R (R (R Z7561 u52 52) u116 116) u118 118),(R Z771 u77 77),(R Z771 u77 77)⟩,Z1819,Z3341,(R (R (R Z6087 u52 52) u70 70) u116 116)⟩,⟨(R Z1014 u52 52),(R u108 Z2269 108),Z3616,(R (R Z6698 u52 52) u116 116)⟩⟩,⟨⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R Z6983 u70 70),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,(R u91 Z1379 91),(R (R Z2778 u22 22) u38 38),(R (R Z4744 u8 8) u72 72)⟩,⟨⟨Z603,(R (R Z7244 u52 52) u116 116),Z603,Z603⟩,Z1614,(R u110 Z3194 110),(R Z5317 u22 22)⟩,⟨⟨(R Z802 u8 8),(R Z7688 u98 98),(R Z802 u8 8),(R Z802 u8 8)⟩,(R u37 Z1969 37),Z3390,(R (R Z6335 u52 52) u116 116)⟩,⟨(R (R (R Z1145 u70 70) u85 85) u118 118),(R u110 (R u102 Z2375 102) 110),Z3666,Z6736⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19260 ok19260)
