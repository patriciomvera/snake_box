import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s33814 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408175) (lf 107763951239216) (lf 57349)) (node (lf 53328528793625) (lf 1026927930309902400) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115557187741) (lf 16576462856) (lf 106115557187741) (lf 106115557187741)) (node (lf 7852564517) (lf 999913472794427400) (lf 7852564517) (lf 7852564517))) (node (node (lf 122891) (lf 3490135) (lf 122891) (lf 122891)) (node (lf 15503581351) (lf 6641539518842936737816) (lf 15503581351) (lf 15503581351)) (node (lf 1597507) (lf 1112496870032703508) (lf 1597507) (lf 1597507)) (node (lf 110620845065368920025317422) (lf 8781587004781436207116) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 86321931657363) (lf 109964249595915) (lf 86321931657363) (lf 86321931657363)) (node (lf 8781505959783715618958) (lf 954848889352650780) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 7449747535) (lf 14899634270) (lf 7449747535) (lf 7449747535)) (node (lf 16980549813) (lf 87970862596116) (lf 16980549813) (lf 16980549813))) (node (node (lf 33537051025429) (lf 92367030124555) (lf 33537051025429) (lf 33537051025429)) (node (lf 1515671) (lf 1134999473396580392) (lf 1515671) (lf 1515671)) (node (lf 14363033800) (lf 9529573384) (lf 14363033800) (lf 14363033800)) (node (lf 17047617728) (lf 8191237158922709663770) (lf 17047617728) (lf 17047617728)))) (node (node (node (lf 1138823) (lf 3506487) (lf 15972810822) (lf 1138823)) (node (lf 12953329821) (lf 1026937272601968724) (lf 12953329821) (lf 12953329821)) (node (lf 139100905971869) (lf 806229005090111500) (lf 139100905971869) (lf 139100905971869)) (node (lf 16040911075) (lf 6493920523659648335884) (lf 16040911075) (lf 16040911075))) (node (node (lf 9961593105863866925062) (lf 3506533) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 11879653541) (lf 864774697781821464) (lf 11879653541) (lf 11879653541)) (node (lf 8412670172895966150788) (lf 882790197346467866) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 62129856716849) (lf 8191048001141289992206) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 2080579607) (lf 878297595318222876) (lf 2080579607) (lf 2080579607)) (node (lf 11879702701) (lf 1134992876326813724) (lf 11879702701) (lf 11879702701)) (node (lf 62128917192777) (lf 1112496872717058108) (lf 62128917192777) (lf 62128917192777)) (node (lf 8523849851) (lf 103364025614356) (lf 8523849851) (lf 8523849851))) (node (node (lf 103914654638221) (lf 1026915282369413164) (lf 103914654638221) (lf 103914654638221)) (node (lf 8120639541) (lf 1080959575597514798) (lf 8120639541) (lf 8120639541)) (node (lf 14967070931) (lf 738675003700232200) (lf 14967070931) (lf 14967070931)) (node (lf 3195149) (lf 103364830920736) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1409392645) (lf 3547567) (lf 936852081955356732) (lf 1409392645)) (node (lf 55528894308389) (lf 131954482479200) (lf 55528894308389) (lf 55528894308389)) (node (lf 8523341855) (lf 936847138179645452) (lf 8523341855) (lf 8523341855)) (node (lf 131956832010408) (lf 720652910891106316) (lf 131956832010408) (lf 131956832010408))) (node (node (lf 96767761825932) (lf 3309935) (lf 96767761825932) (lf 96767761825932)) (node (lf 103915728511141) (lf 6346436651858344083484) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027399365) (lf 936847139521822752) (lf 14027399365) (lf 14027399365)) (node (lf 958547) (lf 8781388847497343172622) (lf 958547) (lf 958547))) (node (node (lf 31338296188949) (lf 1135014318951071772) (lf 31338296188949) (lf 31338296188949)) (node (lf 483379) (lf 864777996316704798) (lf 483379) (lf 483379)) (node (lf 46734814781461) (lf 122052099489843) (lf 46734814781461) (lf 46734814781461)) (node (lf 2072701) (lf 8781532965983954173972) (lf 2072701) (lf 2072701))) (node (node (lf 52228882915343) (lf 1080971124630487086) (lf 52228882915343) (lf 52228882915343)) (node (lf 11585104751533025091634) (lf 1144019866924875840) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 69825498701911) (lf 999887084514967560) (lf 69825498701911) (lf 69825498701911)) (node (lf 3375385) (lf 7674728328156437577760) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1543626759) (lf 3293515) (lf 1543626759) (lf 1543626759)) (node (lf 125906229436549) (lf 126456924405862) (lf 125906229436549) (lf 125906229436549)) (node (lf 35738221944865) (lf 882783596854009870) (lf 35738221944865) (lf 35738221944865)) (node (lf 8389533741) (lf 130851279847436) (lf 8389533741) (lf 8389533741))) (node (node (lf 10403111059) (lf 3473785) (lf 10403111059) (lf 10403111059)) (node (lf 61027123585039) (lf 9297933718055750565916) (lf 61027123585039) (lf 61027123585039)) (node (lf 1695883) (lf 1071955128611618852) (lf 1695883) (lf 1695883)) (node (lf 1728691) (lf 8191237152325639897102) (lf 1728691) (lf 1728691))) (node (node (lf 50031738740763) (lf 1144021518340046878) (lf 50031738740763) (lf 50031738740763)) (node (lf 103915996881045) (lf 7084333443002902364200) (lf 103915996881045) (lf 103915996881045)) (node (lf 16443416773) (lf 639588113840177160) (lf 16443416773) (lf 16443416773)) (node (lf 17114816751) (lf 96767358402586) (lf 17114816751) (lf 17114816751))) (node (node (lf 87421577519247) (lf 1144021519816441908) (lf 87421577519247) (lf 87421577519247)) (node (lf 33539064438813) (lf 98417028366344) (lf 33539064438813) (lf 33539064438813)) (node (lf 9371950412022486253726) (lf 15972810760) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3244321) (lf 792723699068698660) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 90119) (lf 3178801) (lf 130853695766576) (lf 90119)) (node (lf 53330676293657) (lf 1135014321366990912) (lf 53330676293657) (lf 53330676293657)) (node (lf 139100906021045) (lf 135803645329416) (lf 139100906021045) (lf 139100906021045)) (node (lf 15369789605) (lf 5903597691702104670220) (lf 15369789605) (lf 15369789605))) (node (node (lf 1269899) (lf 3162463) (lf 1269899) (lf 1269899)) (node (lf 22542605918217) (lf 711652310450946072) (lf 22542605918217) (lf 22542605918217)) (node (lf 1614019) (lf 936847138716516372) (lf 1614019) (lf 1614019)) (node (lf 140203773485287) (lf 81373390077966) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 117108525703317) (lf 878307490654584856) (lf 117108525703317) (lf 117108525703317)) (node (lf 35737416622125) (lf 9371900838335818137628) (lf 35737416622125) (lf 35737416622125)) (node (lf 5302181903) (lf 882803945067020336) (lf 5302181903) (lf 5302181903)) (node (lf 1135041811574325428) (lf 720657308937617428) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 33537319477261) (lf 1134999473396146216) (lf 33537319477261) (lf 33537319477261)) (node (lf 1466519) (lf 7084360466799689891884) (lf 1466519) (lf 1466519)) (node (lf 14228717720) (lf 999877188910170120) (lf 14228717720) (lf 14228717720)) (node (lf 3227907) (lf 1071941381092065306) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1204363) (lf 3440955) (lf 846773491667009584) (lf 1204363)) (node (lf 2617548835) (lf 116561319755860) (lf 2617548835) (lf 2617548835)) (node (lf 9298023808194401697948) (lf 806234502648332300) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15504023753) (lf 8191020978444014092300) (lf 15504023753) (lf 15504023753))) (node (node (lf 11745353871) (lf 3457383) (lf 11745353871) (lf 11745353871)) (node (lf 1417261) (lf 6346391615862070296604) (lf 1417261) (lf 1417261)) (node (lf 98531217785703672605851654) (lf 1071955127940530202) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175194321) (lf 6493974567954688507918) (lf 16175194321) (lf 16175194321))) (node (node (lf 5838725143) (lf 900805696709787676) (lf 5838725143) (lf 5838725143)) (node (lf 132504104607919) (lf 9297915704756752678942) (lf 132504104607919) (lf 132504104607919)) (node (lf 1513271053890756680) (lf 135802839941188) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 8523833435) (lf 122055723565076) (lf 8523833435) (lf 8523833435))) (node (node (lf 10537312397) (lf 107213927415852) (lf 10537312397) (lf 10537312397)) (node (lf 3825541145) (lf 864790090944610356) (lf 3825541145) (lf 3825541145)) (node (lf 16980287645) (lf 882790193923571720) (lf 16980287645) (lf 16980287645)) (node (lf 3326221) (lf 122056528871456) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4630683653) (lf 3260741) (lf 999906875724578884) (lf 4630683653)) (node (lf 88255274414894044026257412) (lf 139651063988320) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17114341567) (lf 1071955127001006092) (lf 17114341567) (lf 17114341567)) (node (lf 876643) (lf 6493992581253686394892) (lf 876643) (lf 876643))) (node (node (lf 114361021759630) (lf 3359091) (lf 114361021759630) (lf 114361021759630)) (node (lf 846773498580074636) (lf 7822176177757792567324) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 745551) (lf 11006271524) (lf 745551) (lf 745551)) (node (lf 811091) (lf 9530032142) (lf 811091) (lf 811091))) (node (node (lf 10330428896601853558792) (lf 878304192522305566) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1532083) (lf 900806794946347038) (lf 1532083) (lf 1532083)) (node (lf 1531287650685190164) (lf 130849266253875) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 2072827) (lf 8191291198819703324692) (lf 2072827) (lf 2072827))) (node (node (lf 86441664234464075638292494) (lf 878304193998700596) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 1126004373065261234) (lf 126451891093600) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 69825364451415) (lf 846766893925957640) (lf 69825364451415) (lf 69825364451415)) (node (lf 3490073) (lf 999887084515278880) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4765048839) (lf 3244369) (lf 4765048839) (lf 4765048839)) (node (lf 8412526037914533249156) (lf 131954482544752) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 11806208975238511067168) (lf 135799216062478) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 1639378441600843820) (lf 8191147079233580695564) (lf 1639378441600843820) (lf 1639378441600843820))) (node (node (lf 1220629) (lf 3219847) (lf 1220629) (lf 1220629)) (node (lf 11142328850567594819598) (lf 8855220867485170778140) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1794187) (lf 12617932860) (lf 1794187) (lf 1794187)) (node (lf 8121131109) (lf 1071934784022298638) (lf 8121131109) (lf 8121131109))) (node (node (lf 85232590957988797898440714) (lf 878300894658461736) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 9002857885867424759972) (lf 810740299956912168) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 52232641470535) (lf 9395339272) (lf 52232641470535) (lf 52232641470535)) (node (lf 17114718399) (lf 114359544709146) (lf 17114718399) (lf 17114718399))) (node (node (lf 122608365592719) (lf 107214866743354) (lf 122608365592719) (lf 122608365592719)) (node (lf 35738221977629) (lf 135800692178952) (lf 35738221977629) (lf 35738221977629)) (node (lf 1585320401457250336) (lf 999895880608120840) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3457315) (lf 846766894597242916) (lf 3457315) (lf 3457315))))) (node (node (node (node (lf 286739) (lf 3326257) (lf 122058407919676) (lf 286739)) (node (lf 10625756967207516209176) (lf 109964249792584) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 106115557138605) (lf 135804584968200) (lf 106115557138605) (lf 106115557138605)) (node (lf 15369543845) (lf 7231763265011608305676) (lf 15369543845) (lf 15369543845))) (node (node (lf 1206988891270258698) (lf 3490145) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 31338833158153) (lf 6862945483724127797272) (lf 31338833158153) (lf 31338833158153)) (node (lf 55531042054213) (lf 12013748250) (lf 55531042054213) (lf 55531042054213)) (node (lf 9372026984762366017710) (lf 666610814874189838) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 6641530511650192507012) (lf 1026927927625547800) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 62126769446959) (lf 1080949679992864796) (lf 62126769446959) (lf 62126769446959)) (node (lf 14966989007) (lf 135801497763888) (lf 14966989007) (lf 14966989007)) (node (lf 974935) (lf 90169885884436) (lf 974935) (lf 974935))) (node (node (lf 86322065875085) (lf 810742500255236140) (lf 86322065875085) (lf 86322065875085)) (node (lf 1368215) (lf 864785692898099244) (lf 1368215) (lf 1368215)) (node (lf 6376087579) (lf 9932275720) (lf 6376087579) (lf 6376087579)) (node (lf 3547567) (lf 90170691190816) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597587) (lf 3309885) (lf 8781532981377116962864) (lf 1597587)) (node (lf 15235063971) (lf 1026938372113596502) (lf 15235063971) (lf 15235063971)) (node (lf 4362592303) (lf 806241099718197260) (lf 4362592303) (lf 4362592303)) (node (lf 16175112393) (lf 6493947545257412608012) (lf 16175112393) (lf 16175112393))) (node (node (lf 14026924173) (lf 3195245) (lf 14026924173) (lf 14026924173)) (node (lf 33538393350157) (lf 7822131141761518780444) (lf 33538393350157) (lf 33538393350157)) (node (lf 44535120453701) (lf 10737836064) (lf 44535120453701) (lf 44535120453701)) (node (lf 132507191877809) (lf 7674566188674247294990) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14429642899) (lf 963877533110681628) (lf 14429642899) (lf 14429642899)) (node (lf 12953460909) (lf 774706003769131038) (lf 12953460909) (lf 12953460909)) (node (lf 5839167571) (lf 1112511166905303108) (lf 5839167571) (lf 5839167571)) (node (lf 17114833147) (lf 8191147083631627206676) (lf 17114833147) (lf 17114833147))) (node (node (lf 1302559) (lf 878304193596047406) (lf 1302559) (lf 1302559)) (node (lf 12416622761) (lf 1035926878395613236) (lf 12416622761) (lf 12416622761)) (node (lf 138553096568988) (lf 1071941381091704840) (lf 138553096568988) (lf 138553096568988)) (node (lf 3260687) (lf 7674638256163890004000) (lf 3260687) (lf 3260687)))) (node (node (node (lf 13221601413) (lf 3211591) (lf 8781650085962545086532) (lf 13221601413)) (node (lf 99517413499043) (lf 1080989267981631588) (lf 99517413499043) (lf 99517413499043)) (node (lf 12819226783) (lf 1112473779885522958) (lf 12819226783) (lf 12819226783)) (node (lf 16846282987) (lf 8191093036038052151308) (lf 16846282987) (lf 16846282987))) (node (node (lf 1812111379) (lf 3195253) (lf 1812111379) (lf 1812111379)) (node (lf 103365704188044) (lf 9371702679952213475356) (lf 103365704188044) (lf 103365704188044)) (node (lf 1695949) (lf 846775147242684452) (lf 1695949) (lf 1695949)) (node (lf 2007267) (lf 7231916388498450808846) (lf 2007267) (lf 2007267))) (node (node (lf 10805780629) (lf 963877533244899358) (lf 10805780629) (lf 10805780629)) (node (lf 33538930286613) (lf 6420241649148895789096) (lf 33538930286613) (lf 33538930286613)) (node (lf 14295916741) (lf 999913478498795600) (lf 14295916741) (lf 14295916741)) (node (lf 16980549821) (lf 6493974574551758274586) (lf 16980549821) (lf 16980549821))) (node (node (lf 88521357615255) (lf 963877534721294388) (lf 88521357615255) (lf 88521357615255)) (node (lf 1548349) (lf 98415686025224) (lf 1548349) (lf 1548349)) (node (lf 105784551419033653416149022) (lf 999889283538255880) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3293467) (lf 96768029491236) (lf 3293467) (lf 3293467)))) (node (node (node (lf 40134925950983) (lf 3375445) (lf 40134925950983) (lf 40134925950983)) (node (lf 2751782947) (lf 139651063988344) (lf 2751782947) (lf 2751782947)) (node (lf 106115557171361) (lf 806229005626982420) (lf 106115557171361) (lf 106115557171361)) (node (lf 62129856929895) (lf 882782497476739084) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 46731190542357) (lf 3441021) (lf 46731190542357) (lf 46731190542357)) (node (lf 131404458762415) (lf 8855247889082935050268) (lf 131404458762415) (lf 131404458762415)) (node (lf 1712333) (lf 16577495108) (lf 1712333) (lf 1712333)) (node (lf 8389566549) (lf 84672327663636) (lf 8389566549) (lf 8389566549))) (node (node (lf 8043618172539944263818) (lf 878307491728326696) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 516153) (lf 837761897721184296) (lf 516153) (lf 516153)) (node (lf 14967038163) (lf 76970511663112) (lf 14967038163) (lf 14967038163)) (node (lf 17114833137) (lf 7231916395095520575514) (lf 17114833137) (lf 17114833137))) (node (node (lf 8191210140627843104910) (lf 1080971125435793466) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 68723570810925) (lf 98418102239240) (lf 68723570810925) (lf 68723570810925)) (node (lf 6913024035) (lf 1071960072789655560) (lf 6913024035) (lf 6913024035)) (node (lf 3309861) (lf 8781532974780047196196) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1138821) (lf 3522869) (lf 122058944790596) (lf 1138821)) (node (lf 106113677910169) (lf 109964249989192) (lf 106113677910169) (lf 106113677910169)) (node (lf 139101174472877) (lf 806222408020246540) (lf 139101174472877) (lf 139101174472877)) (node (lf 61029808365639) (lf 8781289767206029213708) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 7527046286980775231620) (lf 3375461) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 97318121824421) (lf 774702706844860440) (lf 97318121824421) (lf 97318121824421)) (node (lf 8412670172896167502018) (lf 846775146571595802) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9372022478413690945710) (lf 6936669404126758780942) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 7822230220957683957892) (lf 756690508633669660) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 62126769446953) (lf 1035913684256079900) (lf 62126769446953) (lf 62126769446953)) (node (lf 14966972559) (lf 1071953475719815216) (lf 14966972559) (lf 14966972559)) (node (lf 206716307161204) (lf 7674584206371291693076) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 12684861595) (lf 878307491996762156) (lf 12684861595) (lf 12684861595)) (node (lf 1515577) (lf 9371909854331165917228) (lf 1515577) (lf 1515577)) (node (lf 1827035) (lf 81368558239752) (lf 1827035) (lf 1827035)) (node (lf 3227913) (lf 7674584212968361459744) (lf 3227913) (lf 3227913)))) (node (node (node (lf 872488965) (lf 3408193) (lf 8781587024572645507120) (lf 872488965)) (node (lf 55528088969251) (lf 1144031966183538774) (lf 55528088969251) (lf 55528088969251)) (node (lf 4228341791) (lf 882782500765073420) (lf 4228341791) (lf 4228341791)) (node (lf 131956832239816) (lf 6051252709085342334988) (lf 131956832239816) (lf 131956832239816))) (node (node (lf 11879587981) (lf 3342701) (lf 11879587981) (lf 11879587981)) (node (lf 4094009381) (lf 8855148809891132719132) (lf 4094009381) (lf 4094009381)) (node (lf 1477224663142154308) (lf 882793495881351200) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 16174948529) (lf 6936714440123032567822) (lf 16174948529) (lf 16174948529))) (node (node (lf 7895918115861830975622) (lf 1035935127148740636) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16174817457) (lf 810734800788160542) (lf 16174817457) (lf 16174817457)) (node (lf 14430150867) (lf 114354578571315) (lf 14430150867) (lf 14430150867)) (node (lf 17114816747) (lf 8781496937186935144468) (lf 17114816747) (lf 17114816747))) (node (node (lf 34636831121423) (lf 107214061436974) (lf 34636831121423) (lf 34636831121423)) (node (lf 12416524441) (lf 8855337980866691924032) (lf 12416524441) (lf 12416524441)) (node (lf 1826911) (lf 846764694902669320) (lf 1826911) (lf 1826911)) (node (lf 3490067) (lf 846764695573987360) (lf 3490067) (lf 3490067)))) (node (node (node (lf 1105927) (lf 3457353) (lf 8781650092559614853200) (lf 1105927)) (node (lf 125905692598437) (lf 1135032463510175844) (lf 125905692598437) (lf 125905692598437)) (node (lf 35738356260913) (lf 792711603165724686) (lf 35738356260913) (lf 35738356260913)) (node (lf 8389484645) (lf 107761535320076) (lf 8389484645) (lf 8389484645))) (node (node (lf 82814444134824463330082835) (lf 3375481) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 34637904994319) (lf 7084324429206577840156) (lf 34637904994319) (lf 34637904994319)) (node (lf 1679499) (lf 98417297113124) (lf 1679499) (lf 1679499)) (node (lf 2056403) (lf 7231970431693979353102) (lf 2056403) (lf 2056403))) (node (node (lf 1269787) (lf 1035935127282958366) (lf 1269787) (lf 1269787)) (node (lf 93091568025198314593337364) (lf 774711502937882664) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1745045) (lf 1071971072536854608) (lf 1745045) (lf 1745045)) (node (lf 14093884496544902529118) (lf 7231862351899992031258) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 122606352326807) (lf 1035935128759353396) (lf 122606352326807) (lf 122606352326807)) (node (lf 68723839311931) (lf 135799215603720) (lf 68723839311931) (lf 68723839311931)) (node (lf 1004422578034032798) (lf 13153894408) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3490079) (lf 114360215797796) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9740205152082650513412) (lf 3359063) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 6912598055) (lf 7084252369413516525592) (lf 6912598055) (lf 6912598055)) (node (lf 12953526449) (lf 9933086740) (lf 12953526449) (lf 12953526449)) (node (lf 69826572574767) (lf 936825693676290060) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 83418980732527781374738436) (lf 3408255) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 855780697969049742) (lf 9371783744745506291740) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1679501) (lf 13959299123) (lf 1679501) (lf 1679501)) (node (lf 7852433461) (lf 693635711173345300) (lf 7852433461) (lf 7852433461))) (node (node (lf 18143888236565) (lf 1026913083346157608) (lf 18143888236565) (lf 18143888236565)) (node (lf 93696104730989123072213014) (lf 9298023796645367906344) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14430150857) (lf 666610811518697480) (lf 14430150857) (lf 14430150857)) (node (lf 17047716080) (lf 7231970438291049119770) (lf 17047716080) (lf 17047716080))) (node (node (lf 18144022470681) (lf 900827140743299136) (lf 18144022470681) (lf 18144022470681)) (node (lf 95509714830349899919622172) (lf 107764152565768) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 8634112179769926238370) (lf 1071964470836232200) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3457321) (lf 8191291207615796346916) (lf 3457321) (lf 3457321)))))) (node (node (node (node (node (lf 90117) (lf 3440943) (lf 11811733552) (lf 90117)) (node (lf 53330676293663) (lf 1035935129564659776) (lf 53330676293663) (lf 53330676293663)) (node (lf 139101174472891) (lf 114354578415624) (lf 139101174472891) (lf 139101174472891)) (node (lf 6778560549) (lf 1071971067906097160) (lf 6778560549) (lf 6778560549))) (node (node (lf 221195) (lf 3539287) (lf 221195) (lf 221195)) (node (lf 15503515783) (lf 6862900447727854010392) (lf 15503515783) (lf 15503515783)) (node (lf 565315) (lf 98416223371284) (lf 565315) (lf 565315)) (node (lf 110621361578709332567638062) (lf 8781650055176219508748) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 99516071190675) (lf 13087211531) (lf 99516071190675) (lf 99516071190675)) (node (lf 1071961176664227982) (lf 8412670146501176623132) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5436465167) (lf 15972810803) (lf 5436465167) (lf 5436465167)) (node (lf 16443547861) (lf 6493974571253223391252) (lf 16443547861) (lf 16443547861))) (node (node (lf 33537051025421) (lf 92367030345768) (lf 33537051025421) (lf 33537051025421)) (node (lf 2023609) (lf 1144006672785539112) (lf 2023609) (lf 2023609)) (node (lf 117661972889752) (lf 792711602964119560) (lf 117661972889752) (lf 117661972889752)) (node (lf 16913400000) (lf 8781532969282489057306) (lf 16913400000) (lf 16913400000)))) (node (node (node (lf 1204359) (lf 3522871) (lf 122059750096976) (lf 1204359)) (node (lf 12953329817) (lf 1026937276360065108) (lf 12953329817) (lf 12953329817)) (node (lf 139100905906333) (lf 1112473779751305228) (lf 139100905906333) (lf 139100905906333)) (node (lf 16040911015) (lf 7231790286609372577804) (lf 16040911015) (lf 16040911015))) (node (node (lf 9961593105864873598986) (lf 3359079) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 12416524453) (lf 864774699392434200) (lf 12416524453) (lf 12416524453)) (node (lf 56630687899719) (lf 98416626024474) (lf 56630687899719) (lf 56630687899719)) (node (lf 7583965233) (lf 8781343811501069385742) (lf 7583965233) (lf 7583965233))) (node (node (lf 5838675991) (lf 878300893853155356) (lf 5838675991) (lf 5838675991)) (node (lf 106114751783081) (lf 1144000075715772444) (lf 106114751783081) (lf 106114751783081)) (node (lf 1513262256791076936) (lf 103366106071100) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 8389615723) (lf 107762072190996) (lf 8389615723) (lf 8389615723))) (node (node (lf 10805813389) (lf 1026927928967725100) (lf 10805813389) (lf 10805813389)) (node (lf 4362543145) (lf 95665565466670) (lf 4362543145) (lf 4362543145)) (node (lf 16846151899) (lf 10334978056) (lf 16846151899) (lf 16846151899)) (node (lf 3244301) (lf 107762877497376) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2483134469) (lf 3178821) (lf 999902477678067772) (lf 2483134469)) (node (lf 55528894341157) (lf 8053850123) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953575611) (lf 1112503466565697548) (lf 12953575611) (lf 12953575611)) (node (lf 131956697792680) (lf 7674566187574735667212) (lf 131956697792680) (lf 131956697792680))) (node (node (lf 114359947870348) (lf 3441009) (lf 114359947870348) (lf 114359947870348)) (node (lf 97318390243469) (lf 6641584557038233780252) (lf 97318390243469) (lf 97318390243469)) (node (lf 1646789) (lf 1112511164489383968) (lf 1646789) (lf 1646789)) (node (lf 1007715) (lf 96766553096206) (lf 1007715) (lf 1007715))) (node (node (lf 31337759285257) (lf 1144021518205829148) (lf 31337759285257) (lf 31337759285257)) (node (lf 417827) (lf 8855301933377975222302) (lf 417827) (lf 417827)) (node (lf 64327135043605) (lf 122057803939910) (lf 64327135043605) (lf 64327135043605)) (node (lf 8389615677) (lf 936830091722801172) (lf 8389615677) (lf 8389615677))) (node (node (lf 52228882882575) (lf 107214061633582) (lf 52228882882575) (lf 52228882882575)) (node (lf 94905178124558541550665754) (lf 9298239982621621616704) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332690001951) (lf 1071944679626637320) (lf 53332690001951) (lf 53332690001951)) (node (lf 3408153) (lf 8191237162221244547104) (lf 3408153) (lf 3408153)))) (node (node (node (lf 2617368583) (lf 3342667) (lf 2617368583) (lf 2617368583)) (node (lf 6641602578041397330052) (lf 1135033563021803622) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 11806208975238779568176) (lf 882803942785318926) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 8389435437) (lf 7231916387398939181068) (lf 8389435437) (lf 8389435437))) (node (node (lf 14161207443) (lf 3506553) (lf 14161207443) (lf 14161207443)) (node (lf 11142112670088899641358) (lf 6641611578635998052380) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1794243) (lf 12013928496) (lf 1794243) (lf 1794243)) (node (lf 9224480056518695862450) (lf 8781532962685419290638) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 85231410240267290920763402) (lf 878296496611885096) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 134702859460773) (lf 9297942731852075089960) (lf 134702859460773) (lf 134702859460773)) (node (lf 14295802005) (lf 666609712007053320) (lf 14295802005) (lf 14295802005)) (node (lf 17114816735) (lf 103364428267546) (lf 17114816735) (lf 17114816735))) (node (node (lf 105014032031887) (lf 878307492936286266) (lf 105014032031887) (lf 105014032031887)) (node (lf 68723570860077) (lf 90163376324616) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332689952801) (lf 882802288551657480) (lf 53332689952801) (lf 53332689952801)) (node (lf 3277089) (lf 8191147092427720228900) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 155655) (lf 3211569) (lf 107764756545596) (lf 155655)) (node (lf 10625612834976808796184) (lf 1144021520621748288) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 103916399599773) (lf 122052099334152) (lf 103916399599773) (lf 103916399599773)) (node (lf 125909316706469) (lf 6051171644292049518604) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1155085) (lf 3318163) (lf 1155085) (lf 1155085)) (node (lf 26940786663433) (lf 8412426949922274918424) (lf 26940786663433) (lf 26940786663433)) (node (lf 1728707) (lf 1112503467102568468) (lf 1728707) (lf 1728707)) (node (lf 140203773452495) (lf 6493920524759159963662) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 99516071190661) (lf 900827138058944536) (lf 99516071190661) (lf 99516071190661)) (node (lf 62125695688749) (lf 963856088607408156) (lf 62125695688749) (lf 62125695688749)) (node (lf 7449862223) (lf 882802291974373424) (lf 7449862223) (lf 7449862223)) (node (lf 991351) (lf 7674566191972782178324) (lf 991351) (lf 991351))) (node (node (lf 33537050976269) (lf 1135014319756378152) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564839) (lf 810742497369554988) (lf 1564839) (lf 1564839)) (node (lf 1794139) (lf 693635708220506120) (lf 1794139) (lf 1794139)) (node (lf 3252619) (lf 8191291202118238208026) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1335435) (lf 3522875) (lf 882802288686039088) (lf 1335435)) (node (lf 6644080675) (lf 1135023667417153620) (lf 6644080675) (lf 6644080675)) (node (lf 9298023808194401632412) (lf 1112479277309526028) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 16175128777) (lf 8781316788803793485836) (lf 16175128777) (lf 16175128777))) (node (node (lf 7600842271574514024582) (lf 3506535) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 33538393350181) (lf 6641539521041959993372) (lf 33538393350181) (lf 33538393350181)) (node (lf 98531217821732469624815622) (lf 1112519960179884058) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16175194289) (lf 6936696425724523053070) (lf 16175194289) (lf 16175194289))) (node (node (lf 10268893331) (lf 900827138327379996) (lf 10268893331) (lf 10268893331)) (node (lf 16174686383) (lf 6641602572536254922782) (lf 16174686383) (lf 16174686383)) (node (lf 14027432137) (lf 936856486645727300) (lf 14027432137) (lf 14027432137)) (node (lf 8523833403) (lf 130851816718356) (lf 8523833403) (lf 8523833403))) (node (node (lf 12684861589) (lf 1135014320024813612) (lf 12684861589) (lf 12684861589)) (node (lf 8120639529) (lf 8855337974269622157364) (lf 8120639529) (lf 8120639529)) (node (lf 16980222109) (lf 84667093172232) (lf 16980222109) (lf 16980222109)) (node (lf 3162383) (lf 130852622024736) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4630814725) (lf 3293509) (lf 1071964470836248644) (lf 4630814725)) (node (lf 88255274414894044227608580) (lf 1035953267949748324) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 12819325103) (lf 1112519959240359948) (lf 12819325103) (lf 12819325103)) (node (lf 1007723) (lf 7231862344203410636812) (lf 1007723) (lf 1007723))) (node (node (lf 114361021759628) (lf 3391859) (lf 114361021759628) (lf 114361021759628)) (node (lf 103365905588388) (lf 756690505747988508) (lf 103365905588388) (lf 103365905588388)) (node (lf 876623) (lf 12013830180) (lf 876623) (lf 876623)) (node (lf 111830139851395718072385586) (lf 114358739402766) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10330428900450345598984) (lf 878307491057238046) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1466531) (lf 1026907583170740254) (lf 1466531) (lf 1466531)) (node (lf 1745107) (lf 130853897093190) (lf 1745107) (lf 1745107)) (node (lf 16980598973) (lf 8781587009179482718228) (lf 16980598973) (lf 16980598973))) (node (node (lf 86441664369572614550798358) (lf 878307492533633076) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 9224227824150620029082) (lf 131949449314400) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 52232909938719) (lf 882795691481792520) (lf 52232909938719) (lf 52232909938719)) (node (lf 3162395) (lf 1071944679626948640) (lf 3162395) (lf 3162395)))) (node (node (node (lf 10134610055) (lf 3260753) (lf 10134610055) (lf 10134610055)) (node (lf 8412526040113556504708) (lf 1135039060579942512) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11806208974138999439392) (lf 936847138313863182) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 1639378441198141484) (lf 8781442889593360089100) (lf 1639378441198141484) (lf 1639378441198141484))) (node (node (lf 29138736029715) (lf 3375485) (lf 29138736029715) (lf 29138736029715)) (node (lf 97318524477583) (lf 783712105122873372) (lf 97318524477583) (lf 97318524477583)) (node (lf 1925259) (lf 12617441340) (lf 1925259) (lf 1925259)) (node (lf 8121131093) (lf 8191291195521168441358) (lf 8121131093) (lf 8121131093))) (node (node (lf 102815008792731) (lf 878304193193394216) (lf 102815008792731) (lf 102815008792731)) (node (lf 9002857885867424759956) (lf 9297969753449839362088) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 52232641372183) (lf 792710503452475400) (lf 52232641372183) (lf 52232641372183)) (node (lf 17114587327) (lf 122056126218266) (lf 17114587327) (lf 17114587327))) (node (node (lf 7010483411371519295630) (lf 1026922978950807610) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 68723839311925) (lf 417800) (lf 68723839311925) (lf 68723839311925)) (node (lf 193520556703776) (lf 1071953475719790600) (lf 193520556703776) (lf 193520556703776)) (node (lf 3522851) (lf 882795691616272420) (lf 3522851) (lf 3522851))))) (node (node (node (node (lf 548883) (lf 3391797) (lf 130854501072956) (lf 548883)) (node (lf 10805829789) (lf 1026930679290298440) (lf 10805829789) (lf 10805829789)) (node (lf 106115557138589) (lf 130849266098184) (lf 106115557138589) (lf 106115557138589)) (node (lf 134705543946405) (lf 639588117598289932) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 9887652997285959254020) (lf 3514795) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 31339370061833) (lf 756688306724732952) (lf 31339370061833) (lf 31339370061833)) (node (lf 11953868501719538221060) (lf 792718200235491354) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 8855513644349823500462) (lf 7674512145478718750734) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 7822122132367603810436) (lf 1080971123154092056) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 35737416605737) (lf 85769960816668) (lf 35737416605737) (lf 35737416605737)) (node (lf 16040730831) (lf 936845484885434416) (lf 16040730831) (lf 16040730831)) (node (lf 2089207) (lf 6493992585651732906004) (lf 2089207) (lf 2089207))) (node (node (lf 103914386186389) (lf 878300894926897196) (lf 103914386186389) (lf 103914386186389)) (node (lf 2023591) (lf 8855301941074556616748) (lf 2023591) (lf 2023591)) (node (lf 6107586587) (lf 792714901499052040) (lf 6107586587) (lf 6107586587)) (node (lf 3383707) (lf 6493992592248802672672) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597603) (lf 3326269) (lf 936845484885590064) (lf 1597603)) (node (lf 1351717) (lf 1026938375871692886) (lf 1351717) (lf 1351717)) (node (lf 4362592287) (lf 846775145632071692) (lf 4362592287) (lf 4362592287)) (node (lf 16175112361) (lf 7231817308207136849932) (lf 16175112361) (lf 16175112361))) (node (node (lf 11879587983) (lf 3244397) (lf 11879587983) (lf 11879587983)) (node (lf 4094042157) (lf 7895918118056491204636) (lf 4094042157) (lf 4094042157)) (node (lf 40136939708425) (lf 12013797408) (lf 40136939708425) (lf 40136939708425)) (node (lf 1974481) (lf 8781370833098833657870) (lf 1974481) (lf 1974481))) (node (node (lf 10671546503) (lf 107212853477404) (lf 10671546503) (lf 10671546503)) (node (lf 16174686381) (lf 774706005379743774) (lf 16174686381) (lf 16174686381)) (node (lf 6107603027) (lf 1071964470836232243) (lf 6107603027) (lf 6107603027)) (node (lf 16980599019) (lf 8781442893991406600212) (lf 16980599019) (lf 16980599019))) (node (node (lf 18144022454287) (lf 878307492130979886) (lf 18144022454287) (lf 18144022454287)) (node (lf 12416622745) (lf 864793389479493690) (lf 12416622745) (lf 12416622745)) (node (lf 138553096503452) (lf 738678302235164680) (lf 138553096503452) (lf 138553096503452)) (node (lf 3293455) (lf 8191147090228696973344) (lf 3293455) (lf 3293455)))) (node (node (node (lf 11074183301) (lf 3227975) (lf 999913472794427462) (lf 11074183301)) (node (lf 125906229436579) (lf 125353654681700) (lf 125906229436579) (lf 125906229436579)) (node (lf 17114325167) (lf 806234502782550030) (lf 17114325167) (lf 17114325167)) (node (lf 137454927306978) (lf 8781388846397831544844) (lf 137454927306978) (lf 137454927306978))) (node (node (lf 5570207763) (lf 3309941) (lf 5570207763) (lf 5570207763)) (node (lf 846773498580074636) (lf 6420241642551826022428) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1679555) (lf 882795691481915428) (lf 1679555) (lf 1679555)) (node (lf 2007251) (lf 792711604440793102) (lf 2007251) (lf 2007251))) (node (node (lf 12416393365) (lf 107212987695134) (lf 12416393365) (lf 12416393365)) (node (lf 64325255864357) (lf 6641602578033813061672) (lf 64325255864357) (lf 64325255864357)) (node (lf 14295916693) (lf 999913474472263760) (lf 14295916693) (lf 14295916693)) (node (lf 2072765) (lf 720660607472500762) (lf 2072765) (lf 2072765))) (node (node (lf 88521357615247) (lf 107214464090164) (lf 88521357615247) (lf 88521357615247)) (node (lf 35738222026805) (lf 76973799997448) (lf 35738222026805) (lf 35738222026805)) (node (lf 105785658228184424664121374) (lf 1071946878649925640) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3326235) (lf 103365099356196) (lf 3326235) (lf 3326235)))) (node (node (node (lf 40134926082057) (lf 3391829) (lf 40134926082057) (lf 40134926082057)) (node (lf 3154452519) (lf 5829873772398985314328) (lf 3154452519) (lf 3154452519)) (node (lf 106115557105825) (lf 806234503185203220) (lf 106115557105825) (lf 106115557105825)) (node (lf 69826572574827) (lf 7674728317161321299980) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 46732801155093) (lf 3539325) (lf 46732801155093) (lf 46732801155093)) (node (lf 131403519221903) (lf 837755299040804892) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027432077) (lf 573491) (lf 14027432077) (lf 14027432077)) (node (lf 8389566517) (lf 6493947549655459119124) (lf 8389566517) (lf 8389566517))) (node (node (lf 8043618171440365453450) (lf 900827139132686376) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 466967) (lf 9297996775047603634216) (lf 466967) (lf 466967)) (node (lf 14430134423) (lf 936825693675814920) (lf 14430134423) (lf 14430134423)) (node (lf 17114833089) (lf 792718201510559770) (lf 17114833089) (lf 17114833089))) (node (node (lf 8191210140627843072142) (lf 107214866939962) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 68723570810909) (lf 135801497583624) (lf 68723570810909) (lf 68723570810909)) (node (lf 106993846205060452603936802) (lf 107756837699592) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3375401) (lf 936838887815823396) (lf 3375401) (lf 3375401))))) (node (node (node (node (lf 1204357) (lf 3359031) (lf 130855037943876) (lf 1204357)) (node (lf 12953329823) (lf 1135017070347386952) (lf 12953329823) (lf 12953329823)) (node (lf 139101174472861) (lf 1112467182681440268) (lf 139101174472861) (lf 139101174472861)) (node (lf 61029808136231) (lf 5903624713299868942348) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1171471) (lf 3391845) (lf 1171471) (lf 1171471)) (node (lf 11342766245) (lf 7084360455804573614104) (lf 11342766245) (lf 11342766245)) (node (lf 7822338331541218279556) (lf 1112492472388780058) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1974385) (lf 7231817309306648477710) (lf 1974385) (lf 1974385))) (node (node (lf 7822230220957885309060) (lf 878294296783290396) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11216124826914795126824) (lf 1080949680529866780) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 16040714383) (lf 1112519961656279088) (lf 16040714383) (lf 16040714383)) (node (lf 1693419988264583224) (lf 8191093040436098662420) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 88521223348365) (lf 900827139401121836) (lf 88521223348365) (lf 88521223348365)) (node (lf 4362543157) (lf 94566053838892) (lf 4362543157) (lf 4362543157)) (node (lf 1794259) (lf 936830091722391560) (lf 1794259) (lf 1794259)) (node (lf 3260681) (lf 8191093047033168429088) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1409359877) (lf 3440961) (lf 8781650074967428808752) (lf 1409359877)) (node (lf 55528894275619) (lf 125353654517856) (lf 55528894275619) (lf 55528894275619)) (node (lf 8523341883) (lf 1112496869495832588) (lf 8523341883) (lf 8523341883)) (node (lf 131956832239784) (lf 87970325725196) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 14027071629) (lf 3162479) (lf 14027071629) (lf 14027071629)) (node (lf 3020201997) (lf 711654511084814364) (lf 3020201997) (lf 3020201997)) (node (lf 1477224663142154248) (lf 1112496870838009888) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 974965) (lf 7231862345302922264590) (lf 974965) (lf 974965))) (node (node (lf 1253401) (lf 1080971123422527516) (lf 1253401) (lf 1253401)) (node (lf 8855301943827497320616) (lf 810734802398773278) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14430134419) (lf 114361222430790) (lf 14430134419) (lf 14430134419)) (node (lf 17114816699) (lf 882786895523250196) (lf 17114816699) (lf 17114816699))) (node (node (lf 52229017165839) (lf 1026916381881040942) (lf 52229017165839) (lf 52229017165839)) (node (lf 1531963) (lf 1080969471202164800) (lf 1531963) (lf 1531963)) (node (lf 53332690034775) (lf 882793492458504200) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195157) (lf 8191201133424225517600) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1006706695) (lf 3162443) (lf 1006706695) (lf 1006706695)) (node (lf 125906229469349) (lf 1144039659006836836) (lf 125906229469349) (lf 125906229469349)) (node (lf 35738356162593) (lf 792711607729127438) (lf 35738356162593) (lf 35738356162593)) (node (lf 7181475885) (lf 9395814412) (lf 7181475885) (lf 7181475885))) (node (node (lf 10134659219) (lf 3408249) (lf 10134659219) (lf 10134659219)) (node (lf 61027123601455) (lf 7822194192156302082076) (lf 61027123601455) (lf 61027123601455)) (node (lf 1695939) (lf 135800692457508) (lf 1695939) (lf 1695939)) (node (lf 2056371) (lf 846754799969337358) (lf 2056371) (lf 2056371))) (node (node (lf 32437673631771) (lf 1080971123556745246) (lf 32437673631771) (lf 32437673631771)) (node (lf 93091568007182266614972436) (lf 9371720700947792756776) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 16443416773) (lf 1071971068510322768) (lf 16443416773) (lf 16443416773)) (node (lf 14093884496544902529086) (lf 738675005982015514) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 105014166282383) (lf 1080971125033140276) (lf 105014166282383) (lf 105014166282383)) (node (lf 33539064504365) (lf 98416222961672) (lf 33539064504365) (lf 33539064504365)) (node (lf 1144036915530088606) (lf 573448) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3522847) (lf 122056797306916) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9740205152083657170950) (lf 3408215) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 11745435815) (lf 7379400274593406222360) (lf 11745435815) (lf 11745435815)) (node (lf 12953526433) (lf 1112485874916261908) (lf 12953526433) (lf 12953526433)) (node (lf 61030076833839) (lf 999876089399001100) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 83418980840616371656237074) (lf 3441023) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 1071961176731410598) (lf 7822284264148849655836) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1695823) (lf 13960110160) (lf 1695823) (lf 1695823)) (node (lf 112434676557187076642734132) (lf 7674539170375017906196) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 18143888236557) (lf 1026927928699289640) (lf 18143888236557) (lf 18143888236557)) (node (lf 1515699) (lf 9371810772940340330536) (lf 1515699) (lf 1515699)) (node (lf 14430150809) (lf 693632409685573640) (lf 14430150809) (lf 14430150809)) (node (lf 139654890127552) (lf 846761397039104026) (lf 139654890127552) (lf 139654890127552))) (node (node (lf 35736342749213) (lf 954870336271843392) (lf 35736342749213) (lf 35736342749213)) (node (lf 95509714830349899516968988) (lf 107760126033928) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1876069) (lf 114354578571272) (lf 1876069) (lf 1876069)) (node (lf 3506473) (lf 8781587017975575740452) (lf 3506473) (lf 3506473)))))) (node (node (node (node (node (lf 155653) (lf 3457327) (lf 114361021104176) (lf 155653)) (node (lf 53328528777241) (lf 1080971125838446656) (lf 53328528777241) (lf 53328528777241)) (node (lf 103916399665325) (lf 114361222430728) (lf 103916399665325) (lf 103916399665325)) (node (lf 13134604253569890156580) (lf 1071978764487606280) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 1155211) (lf 3391835) (lf 1155211) (lf 1155211)) (node (lf 8486285992611741450374) (lf 7084261376612771282968) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 581699) (lf 135799618715668) (lf 581699) (lf 581699)) (node (lf 132507192058031) (lf 5682263785514463297550) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 86321931657349) (lf 878288798956634136) (lf 86321931657349) (lf 86321931657349)) (node (lf 1450033) (lf 8855392004271011168284) (lf 1450033) (lf 1450033)) (node (lf 6375989319) (lf 15973376110) (lf 6375989319) (lf 6375989319)) (node (lf 16443547829) (lf 6936696429023057936404) (lf 16443547829) (lf 16443547829))) (node (node (lf 18143888187405) (lf 107213658980392) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564851) (lf 9372080988917983051816) (lf 1564851) (lf 1564851)) (node (lf 14363033752) (lf 846754799297871880) (lf 14363033752) (lf 14363033752)) (node (lf 3162371) (lf 936833390257684506) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1335431) (lf 3359035) (lf 130855843250256) (lf 1335431)) (node (lf 864779649745649816) (lf 1035944475614822484) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 7084401006900703232156) (lf 806232303625043980) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1108016365720846502) (lf 666609715362562060) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 81605370723245044522893318) (lf 3408231) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 12416589993) (lf 900803494800850968) (lf 12416589993) (lf 12416589993)) (node (lf 98531217821735768226848834) (lf 135800021368858) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1657386792661942320) (lf 6051252710184853962766) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 2080563219) (lf 878304192388087836) (lf 2080563219) (lf 2080563219)) (node (lf 11879702697) (lf 756691605259616286) (lf 11879702697) (lf 11879702697)) (node (lf 1513271052884099144) (lf 1071960077420576828) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 8389615707) (lf 9932685332) (lf 8389615707) (lf 8389615707))) (node (node (lf 12684894365) (lf 1035935128222482476) (lf 12684894365) (lf 12684894365)) (node (lf 4362543129) (lf 837768493180338228) (lf 4362543129) (lf 4362543129)) (node (lf 14967070875) (lf 792718200033984520) (lf 14967070875) (lf 14967070875)) (node (lf 3260685) (lf 10737991712) (lf 3260685) (lf 3260685)))) (node (node (node (lf 4630618117) (lf 3195205) (lf 1071960072789737532) (lf 4630618117)) (node (lf 88255274414894044227608610) (lf 13087211616) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12953575599) (lf 999897532962947084) (lf 12953575599) (lf 12953575599)) (node (lf 1925227) (lf 8191075021639542636556) (lf 1925227) (lf 1925227))) (node (node (lf 114361021612172) (lf 3457393) (lf 114361021612172) (lf 114361021612172)) (node (lf 103915728511117) (lf 6862945485923151052828) (lf 103915728511117) (lf 103915728511117)) (node (lf 1712329) (lf 1071944679626792992) (lf 1712329) (lf 1712329)) (node (lf 1007699) (lf 103363622961166) (lf 1007699) (lf 1007699))) (node (node (lf 31338296188937) (lf 878297595452440606) (lf 31338296188937) (lf 31338296188937)) (node (lf 417811) (lf 864777997927317534) (lf 417811) (lf 417811)) (node (lf 1531270608053633044) (lf 122053777408070) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 8389566525) (lf 999880487445512212) (lf 8389566525) (lf 8389566525))) (node (node (lf 52231030431759) (lf 1135014320159031342) (lf 52231030431759) (lf 52231030431759)) (node (lf 138001394393243) (lf 109959216627784) (lf 138001394393243) (lf 138001394393243)) (node (lf 53332689936415) (lf 11006148616) (lf 53332689936415) (lf 53332689936415)) (node (lf 3424537) (lf 8781532972581023940640) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4764852231) (lf 3178833) (lf 4764852231) (lf 4764852231)) (node (lf 8412526040113757855906) (lf 1144040762276560998) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 11806208975238779568160) (lf 882783600276701198) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1639378441600843876) (lf 792710504929165324) (lf 1639378441600843876) (lf 1639378441600843876))) (node (node (lf 14161240211) (lf 3539321) (lf 14161240211) (lf 14161240211)) (node (lf 11142328850567662002214) (lf 7822203199355556839452) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1925315) (lf 16577331248) (lf 1925315) (lf 1925315)) (node (lf 2007157) (lf 936826793187917838) (lf 2007157) (lf 2007157))) (node (node (lf 85232590831888008332066826) (lf 783718703467708456) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 134702322458773) (lf 6862999535715749363752) (lf 134702322458773) (lf 134702322458773)) (node (lf 16443416725) (lf 693631310173929480) (lf 16443416725) (lf 16443416725)) (node (lf 17114816703) (lf 107762474844186) (lf 17114816703) (lf 17114816703))) (node (node (lf 122606218076303) (lf 900827140340645946) (lf 122606218076303) (lf 122606218076303)) (node (lf 68723570860061) (lf 98417296834568) (lf 68723570860061) (lf 68723570860061)) (node (lf 193520556818512) (lf 96761721257992) (lf 193520556818512) (lf 193520556818512)) (node (lf 3326241) (lf 8781442902787499622436) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 286727) (lf 3244337) (lf 12617039932) (lf 286727)) (node (lf 10625756950164884652056) (lf 954873085252239432) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 139100906021037) (lf 122057803939848) (lf 139100906021037) (lf 139100906021037)) (node (lf 16443547845) (lf 78074720927756) (lf 16443547845) (lf 16443547845))) (node (node (lf 1206980094170578948) (lf 3375457) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 31339370061861) (lf 711652312061558808) (lf 31339370061861) (lf 31339370061861)) (node (lf 1859779) (lf 999897533499818004) (lf 1859779) (lf 1859779)) (node (lf 140203773452463) (lf 6936642382528994508814) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 117110136316053) (lf 107212585041944) (lf 117110136316053) (lf 117110136316053)) (node (lf 35737416622121) (lf 963856090218020892) (lf 35737416622121) (lf 35737416622121)) (node (lf 6375989263) (lf 1112496871911751728) (lf 6375989263) (lf 6375989263)) (node (lf 1040503) (lf 8191075026037589147668) (lf 1040503) (lf 1040503))) (node (node (lf 88521223397517) (lf 1144021519011135528) (lf 88521223397517) (lf 88521223397517)) (node (lf 1564823) (lf 9297969755648862617644) (lf 1564823) (lf 1564823)) (node (lf 6376087635) (lf 720657306387382280) (lf 6376087635) (lf 6376087635)) (node (lf 3326211) (lf 8781587012478017601562) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1597579) (lf 3195197) (lf 7674728336952530599984) (lf 1597579)) (node (lf 10699552943005363372067) (lf 1144030866671910996) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 1564735) (lf 12013633548) (lf 1564735) (lf 1564735)) (node (lf 16175128745) (lf 6051225687487578062860) (lf 16175128745) (lf 16175128745))) (node (node (lf 10805698701) (lf 3539303) (lf 10805698701) (lf 10805698701)) (node (lf 26941055082509) (lf 6862900449926877265948) (lf 26941055082509) (lf 26941055082509)) (node (lf 98531217821735768159698950) (lf 738678303241830432) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175194321) (lf 7231844330904412749838) (lf 16175194321) (lf 16175194321))) (node (node (lf 10671562903) (lf 954848892238331932) (lf 10671562903) (lf 10671562903)) (node (lf 106114751766697) (lf 7084324430306089467934) (lf 106114751766697) (lf 106114751766697)) (node (lf 16174948553) (lf 1112503470323793988) (lf 16174948553) (lf 16174948553)) (node (lf 8255266875) (lf 7231916391796985692180) (lf 8255266875) (lf 8255266875))) (node (node (lf 12684861581) (lf 1144021519279570988) (lf 12684861581) (lf 12684861581)) (node (lf 8120639513) (lf 98964100350004) (lf 8120639513) (lf 8120639513)) (node (lf 138553096569036) (lf 936833390257324040) (lf 138553096569036) (lf 138553096569036)) (node (lf 3211535) (lf 7231916398394055458848) (lf 3211535) (lf 3211535)))) (node (node (node (lf 10000375941) (lf 3342661) (lf 8191291225207982391364) (lf 10000375941)) (node (lf 95119098552483) (lf 1035953271707844708) (lf 95119098552483) (lf 95119098552483)) (node (lf 12819325087) (lf 806225706689396750) (lf 12819325087) (lf 12819325087)) (node (lf 8255299691) (lf 738667309400621068) (lf 8255299691) (lf 8255299691))) (node (node (lf 1204243) (lf 3473779) (lf 1204243) (lf 1204243)) (node (lf 96768634421388) (lf 756690507358601244) (lf 96768634421388) (lf 96768634421388)) (node (lf 647179) (lf 11006828580) (lf 647179) (lf 647179)) (node (lf 2023669) (lf 122055320911886) (lf 2023669) (lf 2023669))) (node (node (lf 10268893333) (lf 900827138461597726) (lf 10268893333) (lf 10268893333)) (node (lf 1466515) (lf 86869472444446) (lf 1466515) (lf 1466515)) (node (lf 14295916741) (lf 130849870561350) (lf 14295916741) (lf 14295916741)) (node (lf 16980598973) (lf 8781650059574266019860) (lf 16980598973) (lf 16980598973))) (node (node (lf 86441664369572614550798350) (lf 900827139937992756) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1126003273486450842) (lf 98416626425882) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 69825364451359) (lf 90164651393032) (lf 69825364451359) (lf 69825364451359)) (node (lf 3195163) (lf 8191291205416773091360) (lf 3195163) (lf 3195163)))) (node (node (node (lf 11208351879) (lf 3293521) (lf 11208351879) (lf 11208351879)) (node (lf 8412526040113757855876) (lf 1144046259834699888) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12953575601) (lf 1112503466699915278) (lf 12953575601) (lf 12953575601)) (node (lf 1639378441600794668) (lf 7231970430594467725324) (lf 1639378441600794668) (lf 1639378441600794668))) (node (node (lf 46730922074131) (lf 3391869) (lf 46730922074131) (lf 46730922074131)) (node (lf 131403519221927) (lf 9371729701549977747484) (lf 131403519221927) (lf 131403519221927)) (node (lf 8634058124478226382986) (lf 16577429564) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 8121131061) (lf 8781587005880947834894) (lf 8121131061) (lf 8121131061))) (node (node (lf 6862900449933387776138) (lf 864783491727163403) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 9002839869819446395028) (lf 9371756729744811786280) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12618104422856248672278) (lf 846753699786227720) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 140203773386943) (lf 130852219371546) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 8191075032088930599054) (lf 1026927929907249210) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 68723839311917) (lf 1466376) (lf 68723839311917) (lf 68723839311917)) (node (lf 1859683) (lf 882808885621522440) (lf 1859683) (lf 1859683)) (node (lf 3195173) (lf 7674728330355460833316) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424565) (lf 13153910852) (lf 77978150488493595035746308)) (node (lf 106113677910173) (lf 1035937878545055816) (lf 106113677910173) (lf 106113677910173)) (node (lf 139101174472885) (lf 130853897093128) (lf 139101174472885) (lf 139101174472885)) (node (lf 1099004218327990436) (lf 7674485122781442850828) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 11610988677) (lf 3539297) (lf 11610988677) (lf 11610988677)) (node (lf 10920724719606218145828) (lf 7084324427007554584600) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 11953940559313576148996) (lf 792718204798894106) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9372026984762365821102) (lf 84671925010446) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 7822230220957885309074) (lf 107212585238552) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 62125695672361) (lf 1144000075715575836) (lf 62125695672361) (lf 62125695672361)) (node (lf 14027448463) (lf 936845487502917680) (lf 14027448463) (lf 14027448463)) (node (lf 2023655) (lf 7231862348601457147924) (lf 2023655) (lf 2023655))) (node (node (lf 10537361557) (lf 878304193461829676) (lf 10537361557) (lf 10537361557)) (node (lf 2023575) (lf 900814491527741484) (lf 2023575) (lf 2023575)) (node (lf 8255135771) (lf 846758097832804360) (lf 8255135771) (lf 8255135771)) (node (lf 3178761) (lf 6936714450018637217824) (lf 3178761) (lf 3178761)))) (node (node (node (lf 7158066364012550996100) (lf 3350935) (lf 999895880608301104) (lf 7158066364012550996100)) (node (lf 24741763391523) (lf 117660831383638) (lf 24741763391523) (lf 24741763391523)) (node (lf 8523358271) (lf 882782497342382092) (lf 8523358271) (lf 8523358271)) (node (lf 15369576617) (lf 693631313126834188) (lf 15369576617) (lf 15369576617))) (node (node (lf 14027071631) (lf 3260781) (lf 14027071631) (lf 14027071631)) (node (lf 3288702989) (lf 711654509474201628) (lf 3288702989) (lf 3288702989)) (node (lf 44535120453641) (lf 10738393120) (lf 44535120453641) (lf 44535120453641)) (node (lf 1974449) (lf 90169483231246) (lf 1974449) (lf 1974449))) (node (node (lf 14429708439) (lf 1026906486276390940) (lf 14429708439) (lf 14429708439)) (node (lf 12953460905) (lf 9371720695450234617886) (lf 12953460905) (lf 12953460905)) (node (lf 5704933395) (lf 1071964475467087940) (lf 5704933395) (lf 5704933395)) (node (lf 16980599003) (lf 7231970434992514236436) (lf 16980599003) (lf 16980599003))) (node (node (lf 52229017165851) (lf 900827139535339566) (lf 52229017165851) (lf 52229017165851)) (node (lf 12953526441) (lf 102262635233338) (lf 12953526441) (lf 12953526441)) (node (lf 1135026967093543068) (lf 10737680392) (lf 1135026967093543068) (lf 1135026967093543068)) (node (lf 3326223) (lf 8781442900588476366880) (lf 3326223) (lf 3326223)))) (node (node (node (lf 13221666949) (lf 3342663) (lf 1071971067906097222) (lf 13221666949)) (node (lf 99517413531813) (lf 125357412778084) (lf 99517413531813) (lf 99517413531813)) (node (lf 17114325151) (lf 12013649934) (lf 17114325151) (lf 17114325151)) (node (lf 7584178277) (lf 96766418878476) (lf 7584178277) (lf 7584178277))) (node (node (lf 1812127763) (lf 3342709) (lf 1812127763) (lf 1812127763)) (node (lf 1433647) (lf 6641602571436743295004) (lf 1433647) (lf 1433647)) (node (lf 1794253) (lf 882803944261713956) (lf 1794253) (lf 1794253)) (node (lf 2007219) (lf 8191147080333092323342) (lf 2007219) (lf 2007219))) (node (node (lf 12416458905) (lf 1026907585788018718) (lf 12416458905) (lf 12416458905)) (node (lf 33538661720085) (lf 6862963506918730334248) (lf 33538661720085) (lf 33538661720085)) (node (lf 1745093) (lf 1112511167710609488) (lf 1745093) (lf 1745093)) (node (lf 16980549821) (lf 7674566195271317061658) (lf 16980549821) (lf 16980549821))) (node (node (lf 105014166282395) (lf 1026919680415924276) (lf 105014166282395) (lf 105014166282395)) (node (lf 35738222026797) (lf 135799081369608) (lf 35738222026797) (lf 35738222026797)) (node (lf 140202699579551) (lf 11811553288) (lf 140202699579551) (lf 140202699579551)) (node (lf 3359007) (lf 107763145932836) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9740061028098481635332) (lf 3473749) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 6912548903) (lf 6198808653873847435288) (lf 6912548903) (lf 6912548903)) (node (lf 12953559217) (lf 9932529684) (lf 12953559217) (lf 12953559217)) (node (lf 69826572574823) (lf 8191237151226128269324) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 46732801187861) (lf 3359103) (lf 46732801187861) (lf 46732801187861)) (node (lf 131403384938639) (lf 8412553052910864777244) (lf 131403384938639) (lf 131403384938639)) (node (lf 1679557) (lf 1466438) (lf 1679557) (lf 1679557)) (node (lf 7852564565) (lf 6936669407425293664276) (lf 7852564565) (lf 7852564565))) (node (node (lf 8043618172539877081226) (lf 954870334661230632) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 516135) (lf 9371783751342576058408) (lf 516135) (lf 516135)) (node (lf 14967038103) (lf 999876089398525960) (lf 14967038103) (lf 14967038103)) (node (lf 17114734785) (lf 7674638252865355120666) (lf 17114734785) (lf 17114734785))) (node (node (lf 8191210140077751713934) (lf 1135014320964337722) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 95509714830349899919687724) (lf 103366105989128) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 15504023779) (lf 936856480001851400) (lf 15504023779) (lf 15504023779)) (node (lf 3408169) (lf 999889283538534436) (lf 3408169) (lf 3408169))))) (node (node (node (node (lf 1335429) (lf 3424567) (lf 13959299142) (lf 1335429)) (node (lf 10805813401) (lf 1144024269602144328) (lf 10805813401) (lf 10805813401)) (node (lf 103915996946589) (lf 806225706555179020) (lf 103915996946589) (lf 103915996946589)) (node (lf 13208400242012121219110) (lf 6051198665889813790732) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 25840603750407) (lf 3424613) (lf 25840603750407) (lf 25840603750407)) (node (lf 11879653543) (lf 810731503863889944) (lf 11879653543) (lf 11879653543)) (node (lf 8412634141899923931268) (lf 882790193923776538) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7584211025) (lf 693632412638461966) (lf 7584211025) (lf 7584211025))) (node (node (lf 1237015) (lf 878296495806578716) (lf 1237015) (lf 1237015)) (node (lf 11216124835161333678124) (lf 9298239962830412316700) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1712209) (lf 882808885621522483) (lf 1712209) (lf 1712209)) (node (lf 206716307161144) (lf 8781388850795878055956) (lf 206716307161144) (lf 206716307161144))) (node (node (lf 103914654638229) (lf 954870334929666092) (lf 103914654638229) (lf 103914654638229)) (node (lf 3825639465) (lf 1144008871808598060) (lf 3825639465) (lf 3825639465)) (node (lf 2056411) (lf 999880487445102600) (lf 2056411) (lf 2056411)) (node (lf 3326217) (lf 8781388857392947822624) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2483101701) (lf 3506497) (lf 882808885755805756) (lf 2483101701)) (node (lf 29140078370853) (lf 125357412614240) (lf 29140078370853) (lf 29140078370853)) (node (lf 4228243487) (lf 98415686500364) (lf 4228243487) (lf 4228243487)) (node (lf 1080990369708572840) (lf 6936696424625011425292) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 14027202701) (lf 3211631) (lf 14027202701) (lf 14027202701)) (node (lf 4094009357) (lf 9297870667660967264284) (lf 4094009357) (lf 4094009357)) (node (lf 1477224663142137864) (lf 98417028677664) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 1007733) (lf 738668408912248846) (lf 1007733) (lf 1007733))) (node (node (lf 18143619768329) (lf 85771236081692) (lf 18143619768329) (lf 18143619768329)) (node (lf 1466419) (lf 7084387480700872769566) (lf 1466419) (lf 1466419)) (node (lf 8043744303020015894674) (lf 114357195898950) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16846250171) (lf 7674728321559367811092) (lf 16846250171) (lf 16846250171))) (node (node (lf 17044242358287) (lf 1026927929101942830) (lf 17044242358287) (lf 17044242358287)) (node (lf 34638710399003) (lf 105561170116672) (lf 34638710399003) (lf 34638710399003)) (node (lf 69825498701915) (lf 87965628104712) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227925) (lf 8781496943784004911136) (lf 3227925) (lf 3227925)))) (node (node (node (lf 2617319431) (lf 3195211) (lf 2617319431) (lf 2617319431)) (node (lf 99517413499013) (lf 1144039662764933220) (lf 99517413499013) (lf 99517413499013)) (node (lf 35738222010417) (lf 1112485874513608718) (lf 35738222010417) (lf 35738222010417)) (node (lf 8389533797) (lf 114358605185036) (lf 8389533797) (lf 8389533797))) (node (node (lf 10403094675) (lf 3424633) (lf 10403094675) (lf 10403094675)) (node (lf 61026184060943) (lf 774704904257503260) (lf 61026184060943) (lf 61026184060943)) (node (lf 1794255) (lf 936838887815667748) (lf 1794255) (lf 1794255)) (node (lf 1859795) (lf 8191201123528620867598) (lf 1859795) (lf 1859795))) (node (node (lf 50031738724379) (lf 107212987891742) (lf 50031738724379) (lf 50031738724379)) (node (lf 103916265447589) (lf 6641611585233067819048) (lf 103916265447589) (lf 103916265447589)) (node (lf 14295802005) (lf 1112519963803762768) (lf 14295802005) (lf 14295802005)) (node (lf 14093884496544902398014) (lf 7674584209669826576410) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 122606352326799) (lf 107214464286772) (lf 122606352326799) (lf 122606352326799)) (node (lf 33539064504349) (lf 135799618306056) (lf 33539064504349) (lf 33539064504349)) (node (lf 1144036915530023070) (lf 13959299080) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3178785) (lf 130852890460196) (lf 3178785) (lf 3178785)))) (node (node (node (lf 9740205152083657170948) (lf 3424599) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 15503532199) (lf 6198817661073102192664) (lf 15503532199) (lf 15503532199)) (node (lf 12953460897) (lf 846775146168942612) (lf 12953460897) (lf 12953460897)) (node (lf 69826438291503) (lf 1071933684510670860) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 83418980840616371454885892) (lf 3473791) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1071953480082833550) (lf 864776896805077020) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 5436465223) (lf 13959618640) (lf 5436465223) (lf 5436465223)) (node (lf 16980549861) (lf 8781343814799604269076) (lf 16980549861) (lf 16980549861))) (node (node (lf 33537319477275) (lf 1035935127954047016) (lf 33537319477275) (lf 33537319477275)) (node (lf 1564857) (lf 92367030583336) (lf 1564857) (lf 1564857)) (node (lf 14430052505) (lf 720654007852449800) (lf 14430052505) (lf 14430052505)) (node (lf 17047716032) (lf 882790194058133530) (lf 17047716032) (lf 17047716032))) (node (node (lf 53328528793629) (lf 107215269396544) (lf 53328528793629) (lf 53328528793629)) (node (lf 106115557187765) (lf 135802839924744) (lf 106115557187765) (lf 106115557187765)) (node (lf 6778806341) (lf 122052099489800) (lf 6778806341) (lf 6778806341)) (node (lf 3522857) (lf 8781650068370359042084) (lf 3522857) (lf 3522857)))))) (node (node (node (node (node (lf 286725) (lf 3522863) (lf 122057602613296) (lf 286725)) (node (lf 53330676293661) (lf 107215269593152) (lf 53330676293661) (lf 53330676293661)) (node (lf 103916399665309) (lf 114357195898888) (lf 103916399665309) (lf 103916399665309)) (node (lf 15369789637) (lf 5460875833932270125068) (lf 15369789637) (lf 15369789637))) (node (node (lf 1171595) (lf 3539291) (lf 1171595) (lf 1171595)) (node (lf 1384489) (lf 7379409281792660979736) (lf 1384489) (lf 1384489)) (node (lf 811075) (lf 936830091722645524) (lf 811075) (lf 811075)) (node (lf 140203907735727) (lf 6051198666989325418510) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 99516339658901) (lf 878300893584719896) (lf 99516339658901) (lf 99516339658901)) (node (lf 26941189365801) (lf 954848890963263516) (lf 26941189365801) (lf 26941189365801)) (node (lf 7449731143) (lf 882802288551682096) (lf 7449731143) (lf 7449731143)) (node (lf 16443416757) (lf 7231844334202947633172) (lf 16443416757) (lf 16443416757))) (node (node (lf 33537319477269) (lf 1134999473395925003) (lf 33537319477269) (lf 33537319477269)) (node (lf 1466535) (lf 6862999537914772619308) (lf 1466535) (lf 1466535)) (node (lf 14362935448) (lf 882783596853706760) (lf 14362935448) (lf 14362935448)) (node (lf 3195139) (lf 999883785980395546) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597575) (lf 3391803) (lf 130856782774366) (lf 1597575)) (node (lf 1335331) (lf 1080980471888609364) (lf 1335331) (lf 1335331)) (node (lf 9298023808194401697964) (lf 1112477078286237708) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 16175128805) (lf 7674512144379207122956) (lf 16175128805) (lf 16175128805))) (node (node (lf 10671480967) (lf 3424615) (lf 10671480967) (lf 10671480967)) (node (lf 828759099802173604) (lf 83570937561112) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 98530627489893313900199942) (lf 936847139119169562) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1974511) (lf 87970459942926) (lf 1974511) (lf 1974511))) (node (node (lf 2080563207) (lf 878307490923020316) (lf 2080563207) (lf 2080563207)) (node (lf 12953460911) (lf 756691606870229022) (lf 12953460911) (lf 12953460911)) (node (lf 1513271053890756686) (lf 107764152582212) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 8389615675) (lf 114359142055956) (lf 8389615675) (lf 8389615675))) (node (node (lf 103914386137229) (lf 1080971124496269356) (lf 103914386137229) (lf 103914386137229)) (node (lf 8120705081) (lf 7822284277342989189172) (lf 8120705081) (lf 8120705081)) (node (lf 16846119067) (lf 846761396367736840) (lf 16846119067) (lf 16846119067)) (node (lf 3293453) (lf 114359947362336) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2483200005) (lf 3227973) (lf 936856480001867844) (lf 2483200005)) (node (lf 88255274378863047984037892) (lf 138551552344160) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953575583) (lf 1112511163147206668) (lf 12953575583) (lf 12953575583)) (node (lf 909419) (lf 90169349013516) (lf 909419) (lf 909419))) (node (node (lf 936845490254889100) (lf 3482023) (lf 936845490254889100) (lf 936845490254889100)) (node (lf 103915460010125) (lf 7084306414808068325404) (lf 103915460010125) (lf 103915460010125)) (node (lf 647235) (lf 1071944680231256096) (lf 647235) (lf 647235)) (node (lf 1007667) (lf 107761669537806) (lf 1007667) (lf 1007667))) (node (node (lf 10330428900450345598996) (lf 878300893987373086) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1482931) (lf 900806793335734302) (lf 1482931) (lf 1482931)) (node (lf 1531287650685304852) (lf 135804584968262) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 1711436586065756220) (lf 1071938082557181972) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 86440483642843358226989070) (lf 1144021519413788718) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 855787295844221082) (lf 1080973869785677896) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 69825498701855) (lf 792723697592205320) (lf 69825498701855) (lf 69825498701855)) (node (lf 3473689) (lf 936836688792567840) (lf 3473689) (lf 3473689)))) (node (node (node (lf 4764917767) (lf 3211601) (lf 4764917767) (lf 4764917767)) (node (lf 8412490009117514285188) (lf 131950724448368) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 11806208975238779502624) (lf 98415820718094) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 1639371844128374828) (lf 7674638245168773726220) (lf 1639371844128374828) (lf 1639371844128374828))) (node (node (lf 7748434236364146507923) (lf 3187075) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 91277957943850287122137102) (lf 783712103512260636) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1925339) (lf 12616958003) (lf 1925339) (lf 1925339)) (node (lf 8389599349) (lf 999877188910628878) (lf 8389599349) (lf 8389599349))) (node (node (lf 85232590957989897477251082) (lf 878297596123529256) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 6936804533563976614036) (lf 7084360464600666636328) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1761367) (lf 738667307118723080) (lf 1761367) (lf 1761367)) (node (lf 17114718431) (lf 10335338522) (lf 17114718431) (lf 17114718431))) (node (node (lf 122606218043535) (lf 954870335869190202) (lf 122606218043535) (lf 122606218043535)) (node (lf 35738221977645) (lf 90167939727368) (lf 35738221977645) (lf 35738221977645)) (node (lf 193520556818464) (lf 936845484885409800) (lf 193520556818464) (lf 193520556818464)) (node (lf 3391779) (lf 7231970443788607258660) (lf 3391779) (lf 3391779))))) (node (node (node (node (lf 548871) (lf 3309873) (lf 114361826410556) (lf 548871)) (node (lf 10625756967207516225564) (lf 963880284506996808) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 139100906021021) (lf 122053777408008) (lf 139100906021021) (lf 139100906021021)) (node (lf 16443547813) (lf 6493893502061884063756) (lf 16443547813) (lf 16443547813))) (node (node (lf 1206988890263601156) (lf 3440993) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 26940786647049) (lf 9297870665461944008728) (lf 26940786647049) (lf 26940786647049)) (node (lf 1613893) (lf 1071955127537877012) (lf 1613893) (lf 1613893)) (node (lf 9372026984762366017742) (lf 7231790287708884205582) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 117110136348821) (lf 1026904287253135384) (lf 117110136348821) (lf 117110136348821)) (node (lf 62125695688745) (lf 9371909845535072895004) (lf 62125695688745) (lf 62125695688745)) (node (lf 7449731087) (lf 98418102419504) (lf 7449731087) (lf 7449731087)) (node (lf 974951) (lf 8781370836397368541204) (lf 974951) (lf 974951))) (node (node (lf 10805813403) (lf 878297596391964716) (lf 10805813403) (lf 10805813403)) (node (lf 2023615) (lf 9297996777246626889772) (lf 2023615) (lf 2023615)) (node (lf 8255168603) (lf 738671705165299720) (lf 8255168603) (lf 8255168603)) (node (lf 3514795) (lf 8781650062872800903194) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335443) (lf 3277117) (lf 8191237171017337569328) (lf 1335443)) (node (lf 11208532131) (lf 117660831187030) (lf 11208532131) (lf 11208532131)) (node (lf 4362592315) (lf 16577036300) (lf 4362592315) (lf 4362592315)) (node (lf 15503794345) (lf 84671790792716) (lf 15503794345) (lf 15503794345))) (node (node (lf 11879440525) (lf 3178861) (lf 11879440525) (lf 11879440525)) (node (lf 3288703013) (lf 7084261378811794538524) (lf 3288703013) (lf 3288703013)) (node (lf 1646665) (lf 738678307805233184) (lf 1646665) (lf 1646665)) (node (lf 16175194289) (lf 720654010402734094) (lf 16175194289) (lf 16175194289))) (node (node (lf 14429659287) (lf 954870333855924252) (lf 14429659287) (lf 14429659287)) (node (lf 11879686313) (lf 7895981169550786134046) (lf 11879686313) (lf 11879686313)) (node (lf 1080978823360118984) (lf 999906881429028932) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 8255135803) (lf 792714902975676436) (lf 8255135803) (lf 8255135803))) (node (node (lf 6936696433977169445004) (lf 878300895061114926) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12953526453) (lf 1135006070466150452) (lf 12953526453) (lf 12953526453)) (node (lf 119860996178076) (lf 999883785980035080) (lf 119860996178076) (lf 119860996178076)) (node (lf 3244303) (lf 792721500045443104) (lf 3244303) (lf 3244303)))) (node (node (node (lf 11074117765) (lf 3162439) (lf 8781587035567761784900) (lf 11074117765)) (node (lf 99517145063587) (lf 1080989264223535204) (lf 99517145063587) (lf 99517145063587)) (node (lf 17114325179) (lf 806229005224329230) (lf 17114325179) (lf 17114325179)) (node (lf 16040943843) (lf 7674584201973245181964) (lf 16040943843) (lf 16040943843))) (node (node (lf 1543675923) (lf 3506547) (lf 1543675923) (lf 1543675923)) (node (lf 103365905588364) (lf 9297915703657241051164) (lf 103365905588364) (lf 103365905588364)) (node (lf 12175328519692063621130) (lf 1112485875990003748) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 2056437) (lf 130851414065166) (lf 2056437) (lf 2056437))) (node (node (lf 10805780631) (lf 954870333990141982) (lf 10805780631) (lf 10805780631)) (node (lf 1482805) (lf 1026907584512950302) (lf 1482805) (lf 1482805)) (node (lf 14295916693) (lf 999913472794427443) (lf 14295916693) (lf 14295916693)) (node (lf 2072821) (lf 87971265249306) (lf 2072821) (lf 2072821))) (node (node (lf 86441664369572614550765582) (lf 954870335466537012) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1126004372998078618) (lf 76969236594696) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 69825364418591) (lf 936838887815544840) (lf 69825364418591) (lf 69825364418591)) (node (lf 3277083) (lf 8781587015776552484896) (lf 3277083) (lf 3277083)))) (node (node (node (lf 91269532598407) (lf 3342673) (lf 91269532598407) (lf 91269532598407)) (node (lf 1368103) (lf 138551552344184) (lf 1368103) (lf 1368103)) (node (lf 12953575585) (lf 1071955127135223822) (lf 12953575585) (lf 12953575585)) (node (lf 1957999) (lf 846753700457709580) (lf 1957999) (lf 1957999))) (node (node (lf 29139004497941) (lf 3416479) (lf 29139004497941) (lf 29139004497941)) (node (lf 105015240155279) (lf 7084360458003596869660) (lf 105015240155279) (lf 105015240155279)) (node (lf 14027432133) (lf 13154803780) (lf 14027432133) (lf 14027432133)) (node (lf 8389566565) (lf 8781650056275731136526) (lf 8389566565) (lf 8389566565))) (node (node (lf 8043492070650799079562) (lf 864783491928686632) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 9002857884217955877012) (lf 7084387486198430908456) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12618104419007622332438) (lf 882782497342062600) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 9408965512754617893054) (lf 6936768489915630878746) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 8191210140627843104918) (lf 1035935129162006586) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 68723839311901) (lf 2023432) (lf 68723839311901) (lf 68723839311901)) (node (lf 6913040483) (lf 103358791122952) (lf 6913040483) (lf 6913040483)) (node (lf 3227941) (lf 8191237164420267802660) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1106053) (lf 3506485) (lf 114362363281476) (lf 1106053)) (node (lf 10805829785) (lf 1080973874818842696) (lf 10805829785) (lf 10805829785)) (node (lf 106115557073053) (lf 130849870561288) (lf 106115557073053) (lf 106115557073053)) (node (lf 1892455) (lf 8190993956846249820172) (lf 1892455) (lf 1892455))) (node (node (lf 11611119757) (lf 3342691) (lf 11611119757) (lf 11611119757)) (node (lf 10920724719606218145800) (lf 774702705234247704) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 11953940565910645915652) (lf 1112485875318915098) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9372026984762097385646) (lf 6493947546356924235790) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 7822230218758660702340) (lf 1135014318682636312) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 62126769446957) (lf 1026906485001322524) (lf 62126769446957) (lf 62126769446957)) (node (lf 16040845519) (lf 1112511165563125808) (lf 16040845519) (lf 16040845519)) (node (lf 2023639) (lf 738671707447132180) (lf 2023639) (lf 2023639))) (node (node (lf 10537361549) (lf 864785690951942188) (lf 10537361549) (lf 10537361549)) (node (lf 9076653869361316282518) (lf 963864884700430380) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 12765696389844703002650) (lf 882786895388639240) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3211529) (lf 7231862355198526914592) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1089541) (lf 3375425) (lf 1071953475719970864) (lf 1089541)) (node (lf 29139809902627) (lf 1135024766928781398) (lf 29139809902627) (lf 29139809902627)) (node (lf 4228341807) (lf 882803942651101196) (lf 4228341807) (lf 4228341807)) (node (lf 16174882985) (lf 7674539165976971395084) (lf 16174882985) (lf 16174882985))) (node (node (lf 14027202703) (lf 3309933) (lf 14027202703) (lf 14027202703)) (node (lf 33538124849165) (lf 8412426952121298173980) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535120437257) (lf 882793492458659872) (lf 44535120437257) (lf 44535120437257)) (node (lf 16174948529) (lf 6493992582353198022670) (lf 16174948529) (lf 16174948529))) (node (node (lf 14429642887) (lf 1026927927893983260) (lf 14429642887) (lf 14429642887)) (node (lf 16174686377) (lf 7084360459103108497438) (lf 16174686377) (lf 16174686377)) (node (lf 6107619411) (lf 1112519962998456388) (lf 6107619411) (lf 6107619411)) (node (lf 16980598971) (lf 846758098504220692) (lf 16980598971) (lf 16980598971))) (node (node (lf 18144022421519) (lf 954870335063883822) (lf 18144022421519) (lf 18144022421519)) (node (lf 12953526425) (lf 1135009369001033786) (lf 12953526425) (lf 12953526425)) (node (lf 138552693850268) (lf 792721498568917000) (lf 138552693850268) (lf 138552693850268)) (node (lf 3358995) (lf 7231970441589584003104) (lf 3358995) (lf 3358995)))) (node (node (node (lf 13221798021) (lf 3424585) (lf 1071978764487606342) (lf 13221798021)) (node (lf 95119098552453) (lf 1135032459752079460) (lf 95119098552453) (lf 95119098552453)) (node (lf 1581121) (lf 16577052686) (lf 1581121) (lf 1581121)) (node (lf 7584178221) (lf 103363488743436) (lf 7584178221) (lf 7584178221))) (node (node (lf 5570256915) (lf 3252619) (lf 5570256915) (lf 5570256915)) (node (lf 26941189316623) (lf 6862963500321660567580) (lf 26941189316623) (lf 26941189316623)) (node (lf 1925325) (lf 1112496871106445348) (lf 1925325) (lf 1925325)) (node (lf 2056419) (lf 8781442890692871716878) (lf 2056419) (lf 2056419))) (node (node (lf 828750302635278484) (lf 1026927928028200990) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 93091568025198314593337380) (lf 7084324435803647606824) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 2007253) (lf 1071971067906097203) (lf 2007253) (lf 2007253)) (node (lf 2089087) (lf 90170288537626) (lf 2089087) (lf 2089087))) (node (node (lf 88521357582479) (lf 1026927929504596020) (lf 88521357582479) (lf 88521357582479)) (node (lf 35738222026781) (lf 98415820259336) (lf 35738222026781) (lf 35738222026781)) (node (lf 1144036915530088654) (lf 12616957960) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3440927) (lf 11006427172) (lf 3440927) (lf 3440927)))) (node (node (node (lf 9740205143286557491204) (lf 3490133) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 6912532515) (lf 6641530511643681980440) (lf 6912532515) (lf 6912532515)) (node (lf 12953559201) (lf 12013699092) (lf 12953559201) (lf 12953559201)) (node (lf 62129856897071) (lf 8781532961585907662860) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 83417800140907063963435012) (lf 3383707) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 131404458745999) (lf 837755300651417628) (lf 131404458745999) (lf 131404458745999)) (node (lf 13758931085) (lf 974918) (lf 13758931085) (lf 13758931085)) (node (lf 7852564533) (lf 7231817312605183361044) (lf 7852564533) (lf 7852564533))) (node (node (lf 1286173) (lf 107213658783784) (lf 1286173) (lf 1286173)) (node (lf 516119) (lf 864783495485456424) (lf 516119) (lf 516119)) (node (lf 1108007568553951382) (lf 1071933684510195720) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980517057) (lf 8781442897289941483546) (lf 16980517057) (lf 16980517057))) (node (node (lf 1318945) (lf 1144021520219095098) (lf 1318945) (lf 1318945)) (node (lf 95509714830349899919687708) (lf 107756703342600) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 15504007331) (lf 999906875724562440) (lf 15504007331) (lf 15504007331)) (node (lf 3424553) (lf 1071946878650204196) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1597573) (lf 3473719) (lf 14898937926) (lf 1597573)) (node (lf 106113677893785) (lf 116561319559252) (lf 106113677893785) (lf 106113677893785)) (node (lf 139100905971885) (lf 1112470481216372748) (lf 139100905971885) (lf 139100905971885)) (node (lf 13208400238163494748198) (lf 81373255860236) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 9961593097067773902854) (lf 3457381) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 101716705222821) (lf 7822284261949826400280) (lf 101716705222821) (lf 101716705222821)) (node (lf 8412670170696942895236) (lf 882803943590625306) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7584210993) (lf 7674539167076483022862) (lf 7584210993) (lf 7584210993))) (node (node (lf 1677910035) (lf 783712106397941788) (lf 1677910035) (lf 1677910035)) (node (lf 11216124835161333661736) (lf 9372026939125384740892) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 53331750412361) (lf 882808893070671932) (lf 53331750412361) (lf 53331750412361)) (node (lf 2056315) (lf 96766955749396) (lf 2056315) (lf 2056315))) (node (node (lf 10805813397) (lf 107213927219244) (lf 10805813397) (lf 10805813397)) (node (lf 3825639449) (lf 864786794020339758) (lf 3825639449) (lf 3825639449)) (node (lf 1794203) (lf 1071938082556772360) (lf 1794203) (lf 1794203)) (node (lf 3178765) (lf 96767761055776) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630585349) (lf 3522881) (lf 8781532987974186729532) (lf 4630585349)) (node (lf 55528357437477) (lf 126456924258400) (lf 55528357437477) (lf 55528357437477)) (node (lf 8523341871) (lf 135799081844748) (lf 8523341871) (lf 8523341871)) (node (lf 126459139653800) (lf 7231844329804901122060) (lf 126459139653800) (lf 126459139653800))) (node (node (lf 14027202721) (lf 3285391) (lf 14027202721) (lf 14027202721)) (node (lf 11068316686594672459788) (lf 9371657643955939688476) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 14027399365) (lf 135800424022048) (lf 14027399365) (lf 14027399365)) (node (lf 958563) (lf 7674584203072756809742) (lf 958563) (lf 958563))) (node (node (lf 18143619751945) (lf 107212853674012) (lf 18143619751945) (lf 18143619751945)) (node (lf 434227) (lf 837756398552432670) (lf 434227) (lf 434227)) (node (lf 1744981) (lf 135803645329478) (lf 1744981) (lf 1744981)) (node (lf 9372081034554964132026) (lf 8191237155624174780436) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 34636696870927) (lf 1035935128356700206) (lf 34636696870927) (lf 34636696870927)) (node (lf 67624059232283) (lf 1135012667535917120) (lf 67624059232283) (lf 67624059232283)) (node (lf 53332690034719) (lf 936836688792256520) (lf 53332690034719) (lf 53332690034719)) (node (lf 3277077) (lf 882793492593016864) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4764803079) (lf 3260747) (lf 4764803079) (lf 4764803079)) (node (lf 125906229502117) (lf 1080990367493259366) (lf 125906229502117) (lf 125906229502117)) (node (lf 35738222010401) (lf 846775145766289422) (lf 35738222010401) (lf 35738222010401)) (node (lf 7584129069) (lf 122055186694156) (lf 7584129069) (lf 7584129069))) (node (node (lf 14161191059) (lf 3449251) (lf 14161191059) (lf 14161191059)) (node (lf 61026049777679) (lf 774704905868115996) (lf 61026049777679) (lf 61026049777679)) (node (lf 1925327) (lf 936838890433151012) (lf 1925327) (lf 1925327)) (node (lf 1859763) (lf 882783596988366862) (lf 1859763) (lf 1859763))) (node (node (lf 50029859659795) (lf 1135014319085289502) (lf 50029859659795) (lf 50029859659795)) (node (lf 101716973625493) (lf 6862972514117985091624) (lf 101716973625493) (lf 101716973625493)) (node (lf 16443416725) (lf 1071978769118249054) (lf 16443416725) (lf 16443416725)) (node (lf 14093884494345342271550) (lf 8191093043734633545754) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 122608365609119) (lf 1135014320561684532) (lf 122608365609119) (lf 122608365609119)) (node (lf 68723570860085) (lf 98416625664008) (lf 68723570860085) (lf 68723570860085)) (node (lf 1144036915261587614) (lf 14898937864) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 3211553) (lf 7231916400593078714404) (lf 3211553) (lf 3211553)))) (node (node (node (lf 106507) (lf 3473751) (lf 106507) (lf 106507)) (node (lf 15503515811) (lf 6346391613663047041048) (lf 15503515811) (lf 15503515811)) (node (lf 7121298999747529801888) (lf 882803943187972116) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 110621361578709332567834702) (lf 8191291194421656813580) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 83418980840616371656237060) (lf 3506559) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1071961176731410574) (lf 8855301932278463594524) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 6376005711) (lf 16577593424) (lf 6376005711) (lf 6376005711)) (node (lf 16980549845) (lf 6051252713483388846100) (lf 16980549845) (lf 16980549845))) (node (node (lf 15944730714125) (lf 1080971124227833896) (lf 15944730714125) (lf 15944730714125)) (node (lf 1515687) (lf 1134999473396383784) (lf 1515687) (lf 1515687)) (node (lf 14295834777) (lf 738668406630367240) (lf 14295834777) (lf 14295834777)) (node (lf 139654890127552) (lf 7674728324857902694426) (lf 139654890127552) (lf 139654890127552))) (node (node (lf 35736342749209) (lf 1026926277485690944) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115557187757) (lf 12013060104) (lf 106115557187757) (lf 106115557187757)) (node (lf 7852564549) (lf 130849266253832) (lf 7852564549) (lf 7852564549)) (node (lf 3457325) (lf 103365904662576) (lf 3457325) (lf 3457325)))))))
set_option maxRecDepth 524288 in
private def p33814 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b8c3b4874f0aae0e5c5e183b70b0946e627c84ed0ca2193c34487810ef21d3c371854b0b5e06a404b90f904c5427e26386410c76130c2fd909f209146de7d28501235646d427d85990bc213e42308087099646b43b187670ed6352c33488b1116a23a445f880b105e0c7418f82d5050e0a3c0558ff7002e0094013806d00d613b41cb91b7069e0d7c1fd81871e8d46de13486090ca546d628e91b3860a032a8d8cdfd1bfe46be3b391ad8b3217728d5c2b3201946a624484f700a246a2896d12d209146a6308849ca34f02248d2c0dd2175468e01c9192a3430fec1a782cf04c5467e0c48090a33b03742d2816ea333132c8cc9042a337132c7dc9199856619a28cbc8b1099619a28cac039011d464e26591868bc31c5c38985e0a31b147c26684c70b6616c48c6853f2245464638b87130bad463e01c8078a31b13d427e90148f9f22fc3e7518b8ab206ac2d850ab8d5e1a52092c16702d2049485581cea3131d9c2ee474b8e961d443715131915e22dc473888b0f961e9c8985187a2ea023a8c2c4ff203d460e2ae8112a3031a9c3c1517f8cd245f683e8090a2f711bc23d8396a2f3134c26c9177869a0d2c01a5175a0fa19a28b9c1d720dd45c63a08668a2df15642c2516d8f061a1c3be516b9116203a8b4c1dd0bb1448e0229122a2cf015427a85630935076e03f8041030a02320ebc1d703b60e5a8b2c27504ad458e020809320fa199a2efc88b116d176e27b8098893f015c24f43c78bbe13742ed4369869210141b58369078e014c12880dd00694586390870d0cf21d6a8afc347020e0ecc1b55151869245428aec0770f571eac4738794a2b70e041be81f490c7218c2675159908a219a8abc08f22ab148c8a9c7a9106a21ba8a8c44d078d442627484d92212453e11085b2a29b021c889514b811e1e8c03c879991ae1e628a1c2f905021a3a884d1431f3d23d688488f4a2931eb48a3c8e9116143a68748358a28b02240438447026a07aa8a1c1f7228107c6274808909c2021c2ee85d70aea07c28a0c085010e030289fc57b0b59008627484e1004211242eb43c38682056c1e1513d86820f0a89dc837227323dc47a51378b2207040b2513581a20592899d121011d44c6046800502c944be3d6884591d22112896c555093544ae354852ea2530594893d0810f3d448e891808ca24b15642d75123892644863d488351099447e42988d70f5d209641b88f7104a0f0288ec8df1029446e0798358a23323dc412471d8e161c7288bc08908120f32889c4452225445637e83b5068e105412d8368a1df43bc1ac511384f60c8c17c5111898a14ba878c33f0dda43c2887c54b0dc543c638583a121e10c0e229868704f60c0a886c4530d25442e04282cea1130a541bc90890fe5441e380836ca1570de485587d69033113c88347918f2220621acc33f06b121ce47788728f930d1c20a83af0e020daa3c7c70b0f921e3c471871aa21323dc46c47f9918e1fe2883c089220b0d2439d83cea20720ec46ec8df11b9440638090f8a1ff4394471436f868e0dba87ec68705f943ee3fc88c711c143e61a383af06d543de7c890f5857638ea879c3ab0e160cfc376823d21e31c6c1ab90ef9026236a876c12d08aa07aa875c559023107c622381ea83db07b41c681f0907f1e4441f47c591be1f12464c87f1153231c45447938f26232436550e99072204e477881290371e4c40d8378a11b20ec3fbc8df0fed228e47b88a2918b423483b47c7918e2312095c3a9052e052c3fc88c70f8d008627484e10112021c016802b004200642ec812b043207aa873c4b117fd43963c787c8a1c7373c2588dcaa1c312dc86d50df86921c4c39d86e2a1bb0aec7eb50db8966407286cc4b52029435e2588dda9323264411f823d13a926464d0824113210bfe38785ef05fd43561a3836886db0d1c1b650d3810a43467e882bb1ca9433e15e8ffea19b10dc39383c186820f02865c8a311ee1f02864c8a311ee1fca863c7f310f323dc43c50c59ae635bc2588d7085ff128c30f42fd85fa0e2c17f50c3892642fc07c50c1845e0a1285fc849217b22fc3df50bb8b3e05ba1b3c34706cd2b1e5638b6707ba2dba1e6c3490e6e0f3285cc349078d42de218846906f2422441b50b5833e158c2d750b381ba05ba858c47908da0e5a857c8b3215b235c42350ab91be2072173c70d087e1d7c17390a991fa20164638804825704b409585d909d200d2853c043055a429604790a386361e84474880aa1430ee4839509f807e12523c5c08f0f461e2c4238494a13b120c3018494a137120c301804b092942660258483092a092484bc84b0fe3222c3f8509585ba423a849c5a509d941ee021907b011f01fc047509180960a3c259805f00f1423e04080a0a11b1b2c43d88ef1195213e473884ea1171a7c333508991ee206a843c065014142163cf908391ce1eaa840c8e70f9541fe3e688e90f5941f645b888b0f4d41ee12387ef8f46235c3f750798de21d1a448c893112141de298856ca0eb145c34b50738e2a09f41cb5071889e1cec1e5506f8a3602aa836c433040611a2835c7130d1a41a61408624a0cf19dc13c82e4a0cb15dc0978588a0c70cbc830c09705a5417e1cd833f04860f9c1ab505d854a0a741cb505b87360f4c23142578bde1872126c24d04ae00d238cc70b0e312a761cd83a51539) (ReplayFast.packedGroup 6 0x147c0d881e903ca13e4042830509f620343df4e918fc213b2406c5990ece16b42eb87170a72155c3be847f06f61f84276848d0dc642e439f47e18ca2193c37147bf8b3213e47e58f8908c205f42d981a91e8e39343e588e70fba082c09f8dfe8a3f031c3a083f5235613ec8d784fb0a0213fc8d8859909f202147e584610b6616b40bb81a9032e14fc7a38f89027e034401d80f90f7a1efc46b88bf101a1f843cd831d04220b5428f80ab00b201da3d4c1dd231114a6230820e87eb031c8d983f50a52461480e452985661d0426684c90b3216cc2d68177033e063c29f85291cf23d0c3d48f848a53166415984fb099a140c28085291c263ba474e8e9101221e7c8c488e703623cda294c501056614a23d4c091008203443cf87a311ce235c3e587bd0f5114a627d81dd0b3216e426685292362024401c879f0f46239c46b87cb0f7a46bc26684c91e8e3e2406887a982d20f7c07e43f5a366135427a83f522fa1ea480e4d49a2f61e0a3d4c2b3018e1d0427f8e7b2092011404787a9106a213427f84c71bfa12dc249853f0b6208848c043f5a3660fd480e4815802e00948c643f58a02140c26a80c70e8213ec1fa8ee923121d9c10d877c87eb031c28085b909aa1364159874109f607748d8852900720fd4047817707de060c0c587a70b62222c407831d05aa02ac011816f102914a68c48e7c87eb13ec28085b903ba46c426c82b3060a133426580910f4e222c45b880f0cce17ec294831d063e0b5414380ab002e00948c691af07e914a615984cd01221e8447487970f3e239c3e587a9106a21bc27d81dd018e16e426c874108ba0f6422c8d49015601648d78528a31b0b3c13345298072140427a904b0a5212dc14580789a931334048879f11ce1f2c3d4883510de1e9c445880f03ba16e427d82d506360a2c8d785298a02140c27a84d503ee13342648d491a9a412c09284b71f1214a40c7918ca2ff0ebc23f517da2fa41542859052a2fb140427f9056a25b13ec8d740c7818e40320a4c0d101ed031e15980c7225a02ec0a4901ca26b04ec08951318eda1772896ce5b2346376a85ac7670d29410e3b38780a083167c712c4f5216936f639b83c89787123437143f59bfe0a3c7fb40c7818e0fd40a484fb203a3b24279850f20421aa488840c785660fd418280c7178605dc6de8187225a06247128f5389e2167c8924f378f963932416c8e910593c261db847e9df3133426488af116e239c44587cb0f4e059400280929c830d7c08b43f587ea02b47204e4d899a132489a4e4187ea052472080b5208139061fa8149056602d473c91a31bf50fd60a48f37201a021c26582b31df205dc6de8461225a06240c38e250cd203742cf88b1116a05cc47488bf0776202c41783f5063e0d3c87580531ae20a3c7264dbd9c82468c6de4ef98566410c2308f090362132c77c919711d21f7c405820b063e3d4c33446ad8d5a42ce27891109ea704ec23084cd116a22dc45f888b105e1e9c1fd8091069e38d46b8828f027e3934712805301ba06540884f098566021c27d84cb232e23a4405831d063e0b540558017004a19a414382b3060a133445a88b7117e222c41787a7012235c414791a11c993be615990431e120acc2658669099a22dc44587a7012239ec0da8ef89e133c240a48f3781624072784c087226205dc7848fb91cde05ec0c28f7b1e6e07948d24f09810e3c240f2912d1ea6060c7204f0982ee3c24720912d030e16948598e249e1305dc0c4818303163d4c8d28f08a26313342658bc31cde0ad48bf4bc3856613342658bc322fe35c2821c4cd233645f47204847906a1ea20a4c1490a063b223f1c5550b5d1aee266919e8293211c27f814903ba407a0a4c847036246ac27f814920863ee40f28f7b1bde132c33488af11ce1f2c27f9043234639bc3f181790d751f8e27f9043099a13240b280d10d773cdc1cec59909f206a4892414989fe05246fe814909fe3f248cc88b5117e118428091ab116223a4405831d05aa0c7c41787df1a86415c0438847036213ec8d1828f1cf63fd4027839d02ee05f40c38f871e8a078c06e859f02e60f2439e83bd8d4e1d8434a439d84160fec09d813f069e3d140d485590235052635d814885d322fc3f14149a356211c0d881e51f4a36ac0be84cb0cd211842808503099a132445788b1116a239c47488bf0f961f7c405882f02ce0594105831d063e0fec1de80d101aa09cc1ce82e902921f14401512d831205f471a4ef9899a13248988e5a8d77211c89685030a0246ac265866909f216640f281b1116222d447488bf0fbe202c4178fa508c20c7418f827305260a3c35d817702fa061c2d788158ab23be235dc20b07f20fec09f813d068210dc35d88df10060ba235dc81d102a0de435d835aa25b46ac5e148478a06140427f84fb108e3ba48d78ee6a13f1a9c3c048478a0213fc27d8847208646bc82248478a0213fc27d8847236122ce45388df11f5211e28084ff235622cc4234bc3a346396a459c4fb015a22cc8d791a31cf522ce8d18e7c908f140427f84fb236246ac8da808709fe13ec7d28461236e466445888b311d2235c4058867108e0c7418f82d5050e0a3c0558ff5002e0094013806d00d613fc27c8bc30a5212bc25b912c9787140427f90570d4e350c6a384fb0a3e427c8dc862109ce166c2ce86950aee)) (q (ReplayFast.packedGroup 6 0x1dba0b7c08902dd14f6245853c8133021404c449b8912126a073c34d01cd0dae1a3836aa0d31c5483446258e2a189282fc6f720bd17e624685f88933122424c44a18912128224ec489093915de38b85768ac312242b051678912459a8d2c53f0b5d44a603f817f01a244a404951a3908a1e5a864c4832192124a8d0c59f0fc5158602b84f50ac2184c25047bf8b3a1efa3f1c4f50fc5467e26884dd0b5d230644588c0a33b181c30686e2a30b14642cc9168846f08dc07b512d8a360bcc34950c981e201da861c05304cd02860328081090a1e5c3d6885100ee01e404f80a1094e048c21e827320e1428602282bb0c061e2a77cc07f1df1427e3238682a0e3463c03b83a9211141663a0858b0b593f3628b85990bb13e2e86482949eab42bc3334ef980723be23cec8350f393be677c8eb09e17159c09d85829df3219c3d0808c9d6312d42924e9f891213d42aa805709353a4e02f918e8f53115c3c042a38aea45ea136c7a91d26403a132c2a3072d0076136801d04c93a460f083968f7f166c37147a98f7e1ea435190c31d211eee74f81890f753a7e72181831ea9208e1bc884110453a4e35187be8f9b23a43e64e1591f6380646e8718994f162432190a10c712eee32186410bea18923d4c4fb0b322eec3df87a91c0213ec2cc87a91d252eee8d985990f7e1a6c27d8e9f0ece46bc8cf8e150bae06c40f2874f0e2e0e7474884fd17763e9c7588ca70ae21f82758c4611bba46147934e9f8f7e3804749c4fd0a0e40925ddc71709ae05dc2d785390ab21f845dd8cc09d231efc351901c9c2b1d9c8d780a90d29380634f86a320a9356e24484ef0935355e15a8e569aa71e5c3d0c8e90f41353e2448057093931ae044919c96870d2483848cb8b3216ba45bc76905ee1a52453c3b72356055a1e5c349089a0f2a40ac96313320c344c7481186920f2a407c5590b591f2e174820a8f7f468406346bb88c20c72092c7710b59031e06384fd024a403a263c61104d1049606386bb024a02b426347bd91be229a092c4c7018e141427e812503ba408a092c0c7098e1efc28284fd024a05dc043912d1cfe060c0c58f8b234a3d22266c8351021049626380c709fa1efc2828125225a3802092c0c7098e049427e87bf0566021c28284fb099a1ef473f8d511aaa468c04887410f4e222c407831d05aa02ac036806b0d4e35223ded12d0f7d049606384c7010e1efc159812489931d9c84f41258a0a13f427d8125235e3802092c45908ba115c28284fd099a44b473f91a3007202443a083d90f3e1e843d188e711d2235c3e587970f7a04947c5818f0b3e16c485d82250a7e033406e813b01f23d22092c4fd0a0a354c6a7805f03ee142426684c9024a05a414580d100ea2d0c7a447bf810e141c28284fd1d0241640ee881502ee060c0c587be902b132c27e850705663a0427d850520b207747018039011e1e9c44588b70cce17ec3d188d70f7a1e8447487970f3e239c3e5880f2346021c18288cb063a0c7c16a8287051e02ac40a8ffa972714e437148cb8a0a141c27e805f1aae356c0fb8509099a132422b845d07b211641f588cb024a05a414580d100ea3d2c5a1c13b033e0892465cf8d031e42ec11287bf019a04ec07b44c7818e13f4263900e917f232c36548b5809a064406e8118916304b422881ea905f009413347d991261f623dfcf8d234a3d2a3ddc17d1c6d1aee27e85091d95131e06385070a12141427e84fb09960acc3df8669115e22d447388bf0f9620bc35d808509f2131c6368c6b1dd63bb47588599235e11840d8839d1d26061c72683f91d3e0eec0cb81730b6600c4072874f1d21131e3dd84cb056619a445a88bf105e22c4474880b0fbe22bc47387cb0a0e13f427d84c71c2a2d0c8d781b103ca0e745dd846117252eee0be81871df52e4e1058b931df604fc6d64b939c9a3c9a5a1c46109f61334264831f1c060a3c7fd804f168606c40f28f8d02fa46140b283fb04163d2c066834f027606a40884b43a35a1dc43b98bbb16862e4c0fe809715fd385628384fd09f63f3c8d781b103ca3d541ce8f0b0302393235dc4cb05661efc33488b711161e9c063850909fa3f3477c8e150d763ac27e6c50509fa39fc35d8fcc9df3031c15984cb0f7e19a445b888b0f4e46dc27e84fb235e06c40f28ef90d76397277cce431eaa060c77c51b78a0e13f47e786bb1d011efe06385070a12141427e84fb0e8246cc27c91b71dd63bb42cc87bea36f46cc3a080c7098e1eea861c50520451eee28284fd2045131e27c850709fa0c1427d85990f7616cc2d68fcf02ee06a40cb8f4b1f1a034429f850709fa380c2638555209d131e02484c7027e12cc86147bb8f7607948d740c7818e40328d8c8b111d2219a406c2d506391eee04391af03d2203203ec8e90f7501ee03e800100f546ae1c6847e818f031c8d0c4f109f64446359911090af237c42b519f8ece1de28cdc8d70f79466646e888e90fb237c43e519784f60bea1e4c34907914636359852e818f031c80e5185827e39343eec20b0f96239c3ee451f8ece0fd63538778818f13fc28183f5018e1d0427c851f034645f40568ee6a2fb16642d9451f8a3e461279bc86f0fcb20d43f2451f87ea13e42808503018e1d0427d85990a3e3ba43dfd1af0ece16cc2eb8197026a07ac223877c8a3f14041fa80c70e82) (ReplayFast.packedGroup 6 0x473a949c1b3013d4a463ce886ea51f3ffc05c8fa0a51b017c8fac03923e93ee62818fb8a517214c434528990da1492943d153011d156e068855a9f7313f47dc902901663b6a3e9c1dd0fa54a16020808ea507420c40452819086420c937527f8b4a07ca93ec25f022949ee3da8862a4f300fc28484b3226e44be897849498d70794635526d8e0a49b293bc0db072d00360068078a12312cc01f9090a4eb1cdc408481d855e207284bc55d022d2076323881d24a5091e84b8246a123424430191c6a4e7013427b9230903b177c40e52718096180c24b526f80ca142404f526d84be4352918c4c3246149ae2619166a4d30b74051521d82e648740b750958a1e4252933c3a10e3549961c882faa4c703e40058076a4c316bc92fc53f09254976068923ca4b711340b952598d0223043d94e4d8076016c90b87970f2a1f348418e4ca4af06cc89b51cf8106121403281b3002a473a92ac05109ee1554261849aa4a7180c845c647211549461d9836aa49f1244500524d83ce07a41cb524b832a492606e81728e7b13b40b9873d0791491e2cc85aca48b126c24e92438c0e1532920c0cd002204641a78248a47f094c01a523d836a16440b24237846e1e128fac18523ea485a720c1531c8148ee035806d072d3a460f18e90a47305cc0f18892a46f164c2ca854710ee1b2a91ac2751f16227a919c5310ada151c439887aa463157424d50938fc2424a34cc6950c4e1a62917c153029a0e5a916d083245142860ca90a0a45314349144e4d8366393404f522b81a203e2914c1bb013d489e2b8853ca44b019428481b302f6488e04f90850119424e0449092a443167c8d580dd243f16d40b9921d889a224a90dc05b00ed4866904808ca42f04fc03b52158bf64732909d0bd0f494846156808e847708ec07e41d582e616cc0ea889291a70704469520fa40e421a906c50d0382028a905c1110e0e044a904d1210929481e3d687a1011d481638390d4a40703440bf88baa40312a416a86170d2547b628691eca3ff00bc13351f1855a0a3c8f88e92a187430c1b5411b89ba1f8a08ac11b003604528fed1951aa6463a8fdc1d3015547e6147914aa3ef112c44951efa3de02328facd53011947ce156909123e3354c8ca51d98f5a1ebc3d088450f3247648ca51ef8f461e6403b51ed8382027a8f5c79f012547a68428092a3cf1e0c3c091e58e621dba8f1c21301554786227873b0edd477e45487e8a38b143c8e244cf8f9e133a8eed1a309251f4e28c85dc8ab7164443187d302c915362a6855b0dc5476e42688470119476602284b31d2608fc24a51d7809a04628e1c6a7118e1d9c8e151d58ece175a8e9d083013d47460688164a39f1eb404f51cd8e8219aa8e5c61d0bfe47028e4c5fd20e1424e28b9092a38f468c24a51c580b642528e1c4e70d1d44a61189128a383222c45251bf84e60b928dec055094146ee31186928c27182c30986e2a373070c41151b7828601d28d9c617095946be30b87570cfd46ae06e816ea2e700e4046516589ea01542b184a0a2c71644469513780b6027a898c2b5232944a630486210bf108ee11d8784a247016c84750a181ba044a83bc59b0b3a182c3715071845a1fa2832c5dd20b71cec22783c89df30b748434eb1838222ec005809e9b7b00bc08848f78c8e0b7434148ef80b61e7c841908e91db08b442d48e9807241c2473c08722e5237e03f912291af01fc8b1478b808a1e2a46ac71720c9234e020912891a313f477c48cf89fa3ac2466c483214122de28d88b6877b19441de48c78a2e462245fc517226122ee0419136913f1c3c8b242578e1e095a30fc70f0c3d1876387861c8927120c24944978906125a24ac483092915b6388856c913b1c4483b471b8e161c6a2b7c7110add1d76386875c8ebf1c343af47598e1a1d623adc70d0eb512b624284ac82c7020c0b14169810605a20b3c08302cd129624284a48957121425544a9890a12a20b2c08302c9028e04080a286af0cfc1ab435b867e0d6a052c0810149027e040809e894f1214253489b885e416a046c07f0119024603f8090812701fc0494893869236f2420c517235d1ee642087b89057210441548079082201a3fec8410ff91f6e42087da8fcf237c3f3483591be22723c6c8350f1920ce41a88328fa720d43e947b5906a1ed242ec8e910b9207e474881e802b23a400a47ed91d21fb23c3c8930f0d2206449888090ef224c43b422d918e08b244bc8c7113d1ffe46387fe90b3231c42c488b91de22fa410c8ef10411ede47787b6911323bc476488791de226a413c8ef104d036647b80d88fab23dc3ea485f9116217a418c88b10611e2646b878890a7235c42947eb91ce1faa3c2c8e70f09221647388ba90c3239c44446fb91aa1bea42fc8d30df5217646886fa8d97233c365485b919a1b2a2f9c8970be5165e4438596904322142cb44cf90be133a40fc85d099d207643084ce8fd7216c267437990420de23f4c81f06f11f9e40e8378845b1fa411647b98fd608b23dbc7e7045903663db80d88f0f1ee406c40158f0e00523c6c78d00291e263c480148f0b1e1400a50878a12020484345db810a176a8b0c43f22c1127e244849ea177022485d4171811205c20b6c08902d905ce044817282eb02240ba506f810e41ba055c08701552a761d38a9c879f0d241e7476f8e26))) (q (q (ReplayFast.packedGroup 6 0x4eb637187e1091a4aea9d5c2c7013105a6068807d0f9a20b407c816907f214fc82c53a98e921b8a9cac05f096a4e529d3c391054d4e569ca88cea74b0ecc1b3539da73a423a9d1c01b01314e862728034a73f01840db809ea53b4a7403b482f802e20ba9cec7b32737230434153998a0e4d9a9cbc50300b614949cad29100f14e4e25a88cf25223a4a9c8c2dd2147428c04841d181c207440b7538f87620d9a9c6c36104c54e2e0c98c6a8a4f13fc2935389868210e4411538784ea4e0a9c2c4410ebd4e0e2f7861ea70306e489b537f8a021a7429352ef8a124bba9bec7a30f321e7c427805f0a0e01dc78584a6a6f7159c2c14d4f89de353a9bcc5010a494dde47d875ca4030194841884f2402423a9bac461063d4dce0c48092a6e346c4333536f807e12dc249536d808a124a9b5c4c30aaa4cc28e0c5ef0c96470412b52ef909e420c03292e9013e159c977536989e214ba9b3c05f09514d963a08664a6c70ad404753618f7e16b28c9c1772349449e15a91928a93449c04645458a921b042a2535f825222729aec7210eb113de27b849aa6b701040469153260543260cb90c8a6b30ee40ab53578a2215da9aac13b0b094d4e0c18eb0a6a3016c28192a5a54a01da9a7c8d50b014d3602f84b300ed4d2e14a90fb0e354d2604b82ce95df1adc297435b86b6204c57752d18a62151a577c8db25a12a7e0f183c895372bbc54d80f1153d2e9e8aa808c953f03bc5d34a9b953629e253bc35514ed2a6e54d80f5153d4d1e0bd92dea68b09a41655343910e236a9a0c4b70a454cfe28086a10a49128627a84a0a5174a2c292533d841606c4837533b8366058a99cc053022e00bc1344afb8a124ba2577ca7915de03cc57d53378a06148a99ac1c1226d4cce15b8092a66313d424c50eb835604525c7c6eb0e352e3627c81ad01312e1e309805709412b8602d929d00f12b5e1a3834d21d52b561a38ad715c22e341f28ad495c32b5c1ef83dd15c12b5e1a48347171e2e1c1f98ad6a63f0d241a3931ea65f1d3c3c1532d834a10aa7e9c2b3055e3f4a995c03f238e4c9a98bc10d262d201e40388aca653067c2b1805502314c9e25b803f00ed4c96281908ea2bb016c8ae908e98cf016c02f8c66a3af0d1c1a691d6a6470694990c7530b614c7e0d284770ea610a2758d0812106143475847cf8f9e21aa98ec7a110ce14923c7c3ad01e61e3a98dc05b00ca35c290cc045243104c60988034a633188434953178e0e0db2578c35503022bc298ad1390e1a10fc96d86c710351cd6218830d04e61cd204ac09501894c4e1868273216d4c462818524a61f4564292530d8092124a985c52500924b82984c6ed24cd4c1e88c88eaa60b01148998492a60713f4292530189ce137497fc7150e261a3a97ec06500b6379297dc05b00f14be60c18090a5ef014c088478b89061e2a944c31d018e45ac944520da41a22ee83f88baa4ef014c08a8113068e49da895c51322554bd632385010fd54bce3518526a3a7016c8e9879ea1571d9c85552f1856a1a7c33452ef83621762976c7a3215a124c29f85b08b6f019425445b18b6213542db4e4d82f239328bad17501254bae0c790baa5d3019425352e78caa1252972c03900b6448c04f918f00ee10f4090830704e623a2971c05f094d4b868ac8492a5bf0114046473587461cd2846c6e90e311cd614b908d08d1052e090820102951cce399873509d94b7610b80a903e54b6e21f875aa5b312c429152d7891213d427652d589f2068c2d752d3890612dc3c552d18dda1c6a967c72b22794b36390875a8f1f1bac3c78146a59710d423252c988661192963c42122bd4b16380915e879705ac1e552c388664b061d3871b257f440c23244cb899621a429252bd8d46233a93dc5030a4a4a548475221810207042c8927b013d42763d187a1215a42749108494a577166428b84eca573010c94bc2bb011d41d63b39074a3b34a2c4674ce7a01e4a5c6738dd6a0530b0c04c4edba3821872673cce723b213f42819029015e3b6a8ecd1d920194ace2d785b70b161d04947c7eb115e19a28ecc4af251e47649598ffea3b3017c01f884d108a1e7490b91d8a56f1ef443e861d0d9215b28ecd1d90ab23c8295ac13d24654ace01f84950bf642747e9804f05860a84057809904ce3b140d48197044e3c848e78f62a5374a6c133522180be1e5c428807700f212a41d4923499cf339c91084fd20194ac63558767108218ec3c081e70c4642c2910ce572442403292dd25b2355488601f84af00be47d4790855923b21e84046817702f648847b151d980be1e5c4288077094e3ee609d8ced8ace1612673cfff1f7240346768ce6a197051c865889e99db156402f803f1cae33b46748fa1033e054405985af0b6e0454762859f0b3a16642cd87011ec6404437181c1013e1eb48ec87a11fa6023c02982a10c1208c41548266a55f063c864c59f0b5d339e2578e571e42339c7d04ceb89ce16ba673c05f2192233c6758ce7007e23340598ec501421e8442292850cbe1252864c03f10ce21a43d088450f32432404652ad8e36440c23152ab809a06a404c52178076485a954c19123554a9e3a085aca54b4a4429152a38b3e05ca950c155029e0e5a94fc7410b65475628b91d4a53b474c3ca529b844e005294cc7890f454a5e261900aa52b1ed443751cf81a2) (ReplayFast.packedGroup 6 0x4f2e1d093f0a78710d49f145b78a1216da9e0c43b279d48c602a9230a59f10ec96752278b42489a7aacf5509294aae27c92aaa77313e49dc53bf88264f029c6c41527dd4c5e1d99316a58f1c0496351298c9e44a29b8d1590a49430e861801ca2b3456424a52e98bf6190a962c59f031e16ca954c69f0d014a661a28343008a4a6496f510da21a1a3a92ec0532719464e9b6919325bd237e24188de8f1b140c2418081068a0d0c02d84b7007e14943c6886e8bb701442ed5253827e03da8d3c195234d48ae90980f6a43f017c99351f789fa12d49b351bf855e494a8b0c59f033216d28a6c51126d1451632a87ea8f9f27ac3e790d2a28712c484d5141887a09cc09088e8a22f040c01a49eb89fe27aa885c05b24512f0e2458bc2a21313e40d480dd0b3e487c95450d382f24972864c4c323513eee0c88c6a9dbb04fc0bc922a9c03017c90b4d4fa6e2233a52dc03d051e4e5252bc8970c09294e280869d0a49293e26086111a9d28ee2fd84989463167c0c787e29443210c42690ad21061e74434908f00f20c3c29249ff89f24322123c247092927ae2f1852293ab1adc9b449a189664ba227bc0510aaa13da34bc50d013d1a4620691f689bf1a5c26f8690932303740b649798aea176237bc6f706b125562e1935e926b1c1c0869250921f041c9df480584f219dc12b43cd8dd20ca61d5871a83e30fc41218356805702241948a5700560f441e689eb03e226841ea83db07c227fc4ea8935100a4f049628a5311f6288448788dd075a2e3a0f8c02b07a207c44ff8a53100a23ec46e881912f24f0c9fe481987561c72402c0890652295c01583d1079a27ac700847d100907c601583d103e20ccc88541f18652295c01583d101120f344f583d313aa0f5c49a92c5121e28ec10483a5278625e40f88a5b0876293c18c8469106e44e49f241f181120ca452b802b07a20f344f587730ee227fc51d8a53149e0f5c1ea842f07a625541d389351342275447292c5278620fc487897904120c64234402b83e227fc76e802b14b6206451848259076108646e871c805700ac1948a5703e21d5c21089eb27be445c4c883370f01108639581f113fe10d476e8825084100ae76e81f113fe00ac518c9eb1462108276ec1f113fe0ca452b8089079a27ac2178edd12aa450452988e503ee0e9c9f94edd83e227fc1829109146320ec46e895493771cac1e0495594a622c61d3871c83e30ca452b80870ee628ec52d88b113d610ec4dd8a3108fa38048a281f111f2255441385c7259e3b740d98fba94630ca452b877314b622c44f5843b100a23e441392cf2282086c11093e712a926ee23a8477228122c60448403079920161948a570ee6296c3bb8a4f1c0210ec395846f0eb628c433c89ba884310bc51d84211162201423248b18652295c10388b1126a26ec2118309134100ae1948a57011200ac00c93df222e1cdc1e789a104d6112c8698309137510861948a57085e226c23389d5147610841038934a21302241948a57079a27ac217880508c538061948a570ee6451451d8a5b12aa292e21d93ca8653294c37383292212380447843298e820ca452589ff103227ac04283d107c60f7c1f289a113aa24d4167847d27a144261948a530dce20644f590ed8e4e1d1a525c329103227ac1ec842f1476292c48782092582294a525ca3b065220644f5842f07b202240438a53258207dc10190ed12a922c60fb82090406243c4588954900b0e9c529432986521d043be4329865220144dd432994b61c840448087229a11144bc8a4b0652294c17e82f90dce0eac33783910e36236489c875b0eb211042dc93d8949711141938a3189d61384043914305f9201652d87210e82021421f8a31149e19e48b088f911fa22244028a4b237e442418589a1279a0b3c4ea83d10de61d1a8dfc32d0cc22682525c979061e46fa518c43f0e4202240438a3b14a61b9c525897907561c6c46c91390eba16e42e385c112aa28c4223813503e9292e5298a4b1c2a4b6a525c67d0c5a292a9fed30913a9499e3769266a55b1bb495653fb80e60a5a4c8c30513fe206452d843513aa0e6c231883b223a25e44c88a52a79b021419893cca7f31b9c38d53f784e60a529fac6f306b14f96395842f010e4f943ad89bb0cde0c8417e53f3907e11924c8c3ab13aa26449f8c6ed06ad4fbe1d793ed8e0243529f5c107035d22c6044808711614fa615d8fd8a7cf056c49a53e58cf21cac96d53e38e421d729f0c44b079d499e8819266a3a7474c8b953df811210341e653dd906e44e43ad53db912217a29ecc1f512a94f5e38d93d58e8e222446d539d8a1e4e7294bc045252e448493847ef8fde0922960c6e725814516044808703da13a427091450ee6175a9e9c7530b65460e00c802923054f4627484d9011202140d7810f0b594f3e395875c86db0ec4382825b06d94f3620882cea7971cac2e3875ca793018403187e6a403142490053c7883e16d29e2c7e710060b929e1c08504aa0b429e0c707021e43e29dfc089010a06bc08384e909b20ecc0d2836b258a1c1c2d641df8ed6077c2ee53bd81464a0c18e53bb86360e8c18e53b9835a4eaa9dbc197013148460219210a76b1d3c9d453b38b3214442ee53b1a38a0b749d753358a1a4cd29d7d28306351d368be874d0eaa4eba9d5c04f27554ebe2cc85af0a96)) (q (ReplayFast.packedGroup 6 0x4af499f8525197e32f47e584ff04da51cc7e45481a77209b47d2947b90ce21149b7853f10d21e64432884f28f551f606f9226a8371a9c31d533d913a232444f48aba67a000c35184cb11564af44f5852509f23fd413681ad283551c6955947122e30aa48b848ab8006132c99e947d1fae00fc4338845092a4dbc37a853f10d21e64432884f09961a8c24184fd11564b8c90f8647027a48cca048f11116a3d5aa3ec8690f32132c09f921f1fad506e3a9917ca67b1a8c9dc933d283551a611885f8a67b4cf4a348002a8f304fc03d8287009e026400e8177069e5012a34d3b910ce21149b7853f10d21e64432884f228e1a8c136946928f2191ca3e92ab03520aa4334947f8e8216c2a3ecf2528f74b8c7dc921ea8f322ac8105469a77213e43518483027e485c90f80092042403432392f50566162c9538668a67b000c9dc86a3267a506e1368524a67b1a8c33788ab277221bc3f2933d28d240347929447203e506c7b348ab89fa017c455546990ce21149b7853f228e13e433786a30b320e742d687411e4231d463c82b30cd23c9402f9468a67b21bc3f288690f3221b48b586a3027e485c90f8059201a118435d818705aa4cf2a3bc13f280a01ec1a7828704d1194e019823109da1ccc32954758a7e4ce2a39d1290a3e1d2ca37c5a128db15c48ea546b8e9e16b2a0dc5e30a51000e0018db4a75b16648d240038006132c6e246598e921d3c9d640038d46196400194150a494dd632386688007505443391470d46120ca0d800300924dd4159946b0cd2207c3a0858b1b221564a38541b89f2219c422914710ca1a8c24184930a7e506c9ba82b328d637846c88669035222d43a085b51b46162c04192f4a837219c42284930a7e13e43e691470d464dd4159946b0cd21d04a0d85aca8d7191c6f05375a772375a32cc6a30cb24dd429246598cb213f46ed5375a77209b232cd46b00923644002886d22d61a8c24193b92556375c154846126ea0a1c2ac92ab05524ee46eb88670f9a451c32c88b50cda368c3a0817d28e248f42cc8ddea8d721b48b58867108a1a8c2418493092a14fc2fd94731b2251ac6eb82b308c24dd414386598bf651ac6eb8867105a013c45a81a91b46020c0be946d0cb20fec1a7946f04d151b643391470cd2207c3a0858b28d951ce436916b10ce20b43e691470a361a8c027808709f24ee46eb82b308c24dd40c38287283651b43a0866907f619141a784ed006609a2a0dc5990b3e506aa38c4f9035216d2a35c04f058e51aaa37c02f023151b627c85aca8d7069c1b08119005e09aa9dac0ed0f09492689493b483230644924546989fa00fc433886510d22114427879926de12549b392e300f21bd413a853123814ed63b391d507ea15c49da5467879a519645488e089971a8c26548ab807e233c9ca886710ca21a41458845109e1e64249849526ce4b8c90b86f504ae4b4443b88aaa8af191c34f9456a8c715648505461883a09a2932c38d24c9517e425945d8bbe19b22adc0830ab5516e223841708fd51661f590f0a88b180ca2254578096180c1578f54a8ab0d1c1a58268a8a715fc2d6545189fa13fc81a544f84aa0ec420e8366a89b43ec38e48c58fc21a520c9c19302e51ca6133826906c20b3a2e4c4a9094a19fc004806725ea1ca42e488c4a897159c2c046bb85661aea294c1b50a5151260d585ae8997426c0258603055e42b42658f54a88b191c7aa444b88960beaa16c5d50ef943ae1b090ea8a5305f429453c788a611143be528fa51e30242598d3ea51f12dc2588c00a3a305e48e85241a86a5112884c6470d3e4a3a419c3fb0cd220cc45c50658b4a4ee4832942c8fdb1f343f69241247922d645a819109f2167c95593c72211511e2ac93b92211511680e84b31bb950a6a1487490e9e443c4ff54438ab24422a20c12d01c242ea9dbc4f9276d50fe44885e4903b120c40e543d83324c82a1dd2f510c950e627c8599035a16ba132c29b04c950de32388bd0d061d5c2ee5435896212dc6ed5433832e50c62cf85b4a85f188c86045d1836a16442e844cf8106164426790d2a85b065ca15c59f02e150a627c8197284150260419408a7cb16949f254278c060abc33354258e9e1b8a3aad4210b5e1d543df5423a8421d3c3df54218b6616c42ab87bea83f3e9c6ee8f271c03380480e524b8b3e492a91fc261247d47fe00d91fea83b0d1c1a5826aa837377c8698da2a8330794837802302e9505e0e98170a243024c8908492a82b140427e8dfea8270114a08d2870a49503e03581e70aea036c0a68138a81b141c971523981ba48e48d55159a2b227aaa05c4ff281316443f5540782760a1c03d5405827e485c00580f6a80716440da8166a8030d341a48172a7ff12c429253fd89624c0a9f9c1990b3e16ca9f7c0dd03264fba9f8c0dd27df014c1b081188a4f178c29353e7803e00cc13153e581ba05d29efc70521a94f6638b8135072d4f4638a863aa79f0114258915926054f361b0801c848f012c123531387464c4a910c50d2441473e28491cea48b130c922532b896e4caa469c59111a54b0e37392c2a387145c8e148f78d3e23da4d0c509134107c637781f0a6e71ba438d52f980724dca96ec2bd25f1433e15a90ce8be7114496e40d9868a0362243c4870be51e1e1a287868f730d0c3dc422d868608b23dbc3430f6d) (q (ReplayFast.packedGroup 6 0x3f841519129206a502c7b9818f282e1f7c976873701ca5092455c471224e51f491a88ab24914c0e10b858891572334022807f090622aca3d8524a49322aca0952358cde4924801865b919a01fc24184fd11a24f3c98185ff246a196c433886510d24db440f884f0f32520e2999478a49323340229413250e51449248fe0a8fb449c6ea5287a50e4c0a91ac843109a213c3ce91f71d26487c1d4823f246951ee433886510d21e84422884f0f3202349b684950bfe196c40f8533200651e69c991f7243e0ea413a80f1052a151c43b87faa8ef13f484e512788e21a8c02293630f42219c15a93050a4a449c3a0853f000609b4a22c1a50b614cf623b879aa5170ebc1cb526385763f4292fc5b10a7e49c289ac18f044943ae285940888e3000c0568470a17f210c92f419b82a2066c08850998a32077405550658f920892238c4711cb91a36343868d0c753f9632386809f771a74a224fb38a7e4dba73dc35f022911c600180ad08e1380638b8713078d11c62478471096e4312151c1dd0ece470c1e387810c460a8a552d28b25c511c62388e5491cf067c08942f785ee239a45fc151033a0d8408a45e180be2a92238cd6900061784035806d1c02140427e84ff04da39ec73e8c3f187a06940ee8599117e0e5c95084709c030164351852510d21e64993813b10ce21149b7853f10ca213c72d8cdf99da4b8a552c03f154a01e22f0ccdf0a0213f473e84ff09fa13ec73d81dd230a16642f080ab0aea22fc17a826d187a4a841cb81a508e311c41124cdf9cb61a8c66ed47b0a492a9697184a9243e048c99e4a878a7e33b23efc1d325d51f4649a836b0e0216c23cdc7530f0500362d893ed0229000e9208003001a032a2e2c03f027e0d540c38a87213105260be813f06aa0522006c00d20090fee24a8161a15e19aa006cfa71bba33740068ddd02c24ee41fd87970f360ba401f8845092614fc3e6900f08c201340d4944720463da40da817d154a48f21fdcddd02c200349dc900f0566013401f85590352511c8118f6908c206d42c8817d0fbe04ec08a8113069e03340b287d1106251fc1fd400d9bba0584006900f007e408c66f87970f2a1e6c3e68845109e0ba4249853f1e4e118409f818721a6084410585c50b8627fc9718f8499bf408c66f8f268fbf06d403b820b00161f7c3e6923c99bf403c230803f027e061c90b87dd00be3e144ff853f092642fc931400d801a4ee47ec4aa58416033489a4a87802203da3eec1b50fba434a0b0c1611f4d29ee0c380f882c33774006851902c2337c7ae81e50b4a3eec78c813f032e27fc2ec85790af62a1c55281fd14f5337e6ee8161073a337c426879d1f66380477d4fb38a323eca66fc03f092614fc4ff8f6899bb00347ec43bf8fc21884347416182c23772123c6470a0e1faa0b4c6470a0e207a0b0c00d073a05840b48f18801b00fc84d8603055e0a3c42682470f3a00320b4c13f02d221343ce921700f6017c1478ff282d305e409f84f90b7200fc84d8493092a337466f853f0a8615042fe943904da4074807805f0566118490b87970f2a1e6c0b4884f05d20efc253820b0d9622049af41619e4e0584426879d1c01058609f93b9201e05f423082b30b3213e4041803f0906124c24a853f0bf616b43a08fe5203a09b402f92170f2e1e6c0b482e9204a082c0b091089fcb034409f93b9201e05f4230804f0b32020c28c8fe5242e1e5c3cd807d002a0ba407b822704160d3c67f8cfb036209a44bc88bf04c93f9602f901c9f6707948324cbf80ee01e409d82872671153e2a7947c8ca7156487541e984ca18ea001d2410196000c0f486531157140427e90368ca7000c0f4865311563e7ca418cbe915722ac7da8f930d3a3d46987909a9157375445585250d3a3f9484d839d109a3ccc3ce813f243e40da455c5991baa219c4349147108a1e6484d936f1fca14fc34e864728e23c4c09f921f1fc1194e00181e91baa194c4558fb31f6a1a74323804f0a4a120c4338865228e2114a04936f1ea214fc8b848ab800607a432988ab197f27ac292869d207522ae00181e91baa00fc329804f0906219c4328869228e01f4422879926de125429f85fb11561a743239171197e51da8b8c4f9032e167c04c91710b6951de323869d228e51dca38858b25ea020c7b054779e6250247794cbf8c8e1a7427c9479242e0aa4004866920b24bd2455c233290a40da329cf9f0ca6149434e90088ca70e746ea859909f21464027803f010e219c434807d108a1e649b784950a7e17ec2d785ad02ee194ca3b8f1e83d322ac00181e9197e3e7aa43c56722dd521601f8867108a1254434879910ca213c02f9367243e01e47c5c89f04ea05147c54cbfa8a219bca42886710ca32fc422884f10c2159c9b792e30a7e40d42f185d113fe3dcaa42c9eb200d32fea28803f0906219c4328869108a1e649b784950a7e32fc32a89ff0b0a04ec90f903528123dca65fd45110ca213c65f92e3200532fe01f8867108a12542ff936f10ca213c65f92d110e2228c8019367113e4e52a41c867108a426c7e841e9810e13e442081e90d4e16648ea85710e2e1d9c3bc87530cb20dec23f9042a9034b8ca39c56723a949262cc8d111a1e492265fc13f10d21e6490f900291573754001c0031156132c7c84003915632fc0014fc987e643c265fc6a32902) (ReplayFast.packedGroup 6 0x354c90d4ebf85824f3275ec7130f0123a628194108957143c02d879f0f46420c3cc809f211e23a403b41d18956074405f8ddc83a312ac86b81d09a9b191c34e86689a93191c34e86668eff0aec6e241d183a212ac346c8cd1b8907460e884ab017e435c6ee41d18956353434682a9057a02fc0e880451bae37746f093230a061a7429f842ba5c214920e8c6b508fa0a8419d932f22520bb41788bef17da375c3df81a50ea61dfc2158d490ec207441e7468d817e1a326a0d0871bb51a362558d4d0d1a1ad41508ddd008a023c3cf884f0f1617ec8f1863b0c2e16dc6ff468d817e44a435a847d265e0a8402284830d1a0cec160878b011e4c142fd879f0f4214fc9e8884f10ce4604264941b0f021d2430b86230ed2416c2db8bff1bfa1b8c95085850a763af46a08dfa9d7b162c2c88eeb1b551a363c585fb0d1935362558d809a8b17d437e86429a8301fc2819145262112ae05f86b508fa12ac15e8d41096e35326a0c4ab057602fc35a847d1a823af47ec805b055201146a282d506760a1c9cb80790cbe471a75ec2bd05521ad423e82a106760b546a28d4d8f36403a6a2c05b008a140c93d91230cbe44ba6a0c4ab057a0aec1548d411d6a1ad423e932f22520a847628c5718aa0cec0d28753265a1efc17682f10efe1cec1e781d11a91350625582bd017e01147658ecf14a6219c42284930a7e4c8c76244ab817e43842554d3d85e21da426f45f58c8619042fa86148957011404780bf0f164c142fd8ebd095611f4022808f0f3e420c3d1879900b601dc03c82870f1617ec1d488cd0f42219c427830500fe120ca0d84c90c2e16dc80e850326224cdc04f91230caa048421e82730fd60a542df87f31a82351440d44ab8f461e64022805b00ee01e429f88cd017e1ad418284aa9a7306c411244ab850e04ec02d879f109e161431d85670c2e12ac02d87a110ce1e8c3cc879f210634e42818a53013e448c6818d4d228134e602d87a30f321e7c8418d391a7a4154287809f224623a6090843d05be23a275ec8cd008a023c05f83051d8219bc7728ebf1d7a3bb602294769dcb3b043c585fb008a023c23e80bf060a0a84337879f109e506c26486171dca47dc7644eeb831e05ca772c0451dca3bac774c50521393b064668045011e1e8443380bf1d820a843c585fb008a023c3d088670f3e213c05f86b50c76185c7768a5323ee3ba2776ceed27323b92346c68d0f013b0675f8a531d8150ae82e8640a84b1e84a0bc8452325443e2ab910ea24301142d685b30a7e05dc89054078e1a1c3c33f53b58d66190a99cc76b0f013f863598fe08abf0d942af8708901f13c4407518d89e24632990c19528614c3e2789246a46f011424a936d0bf651d291ac69d0a024c3a8f1c69d0a0250428e1c17f21d647aa8b1d1a71f09436e29e87e0a19707748e14efb832a16c2635c19518d533b6143834f0039321e0d59320854721d40a287f90529000e151800320091b2e7a490eb1df511c681190eb1ed1100e0c7942a84db15642d8425d8886100c449400385464074676800303ee11c402293630f461e643cf82a304ba0ad4259909100be2b643c5930500ee0a4c2ff813b0d9603a4643850704da3fea643c84f25c623b629881230f87051c3e1878790e6151a365c471056a33b4259878b0bfa17fc02293630f461e6456c828b260a4244151825d0906432c9b187a30f32017c03b879f109e1e9c2ef807f0c8e091c9789399281a14cc392870f024623b49768785190e48dc3c386ca91db0d0c47650cb85464092832c2770459337e0a8819f0b6208949c6811484bb09741518ced0e5340748488fd884bb33b4001825d02a207dc33782a304da407206dc0db0aed09b6238804526c61e8c3cc879f109e014c07482b5011601fc24184b300be2b643c5930500ee0a1c14985fb0a7e4ce43948361044e09b43c284a9023e432a473c1510ab2239a12ec2a304ba377400182a321b60164012801708e201149b187a30f320ad4045878b260a463c2fd853f050e48d212ec471008a4d8c3d18799054609741438ddd15b24072571c66b0bf618e256cc4b31d2509761518ced21b6097423882b5260a1e2c2fd804519da000c151901d0a7e4d8c3d187990f3e213c045805f00ee04ec0548ad9003a2b8c1368cde95c70694832944495b30b3c0d2944515371064112425d88e20ad4982853f008a4d8c676879f109e000c28d82a3213202ac10b825d1e863d242828cde84bb146c00180ab042e086c0e981b12132478c23882b5260a14fc3c585fb008a4d8c3d187990f3e0a8c045807f0906458c02f8e9300ee4bb407980f1044e2a6c56c825d24692b66569830d15b12a6e571830d1535458e7c2916320a54bb69da8076a46b099c13482cf083e5112720c0531c8133b61518ddc8c9b017ca0d861719da12aa2a4c17b0a9248d22c7c64d0b1e1faa924c59f02e948d60bd923ca24f1bf430a50c78e3a40d647a875a9fcb14047f242a3a86a0a8a455c5590b110a8e2389127000622ac34e8dd5054640227f0c589280e190a151c8cd008a01fc24182a31fc2197c32b8495108621348569003109e1fac3ce886923ee3a4c90f92e3268209d41d481230b7614dc14a90c70ad90a8e34d84fd1a22343c15194509fc3011404792d30caa233434e869b213a01fc241879f0fd6162c0228d111a1e))))) (q (q (q (ReplayFast.packedGroup 6 0x48642fd8045011a0af4182909d1d7e04f4772900c85df0aa4022817702f606141778e891e423bc463a8c7908e217ec24a8845228a1424792447189e2167c150801d23fe05cc20485b285df05ec0bb82a105de11c47b191a70b3e492c2268893101d11c60228ebf06c249742fd802f092a4bdc426813b0f3a486a177c2a118ae31547628e95213a492c00b93f0853b002c05b80d9119a0c140228cc9199a3ad414e808d28623b947eb429d999a332417791450f420a72177c5091fad0a760bd8f5709e2167c6668cc9282e451209ec64700b62334022807f09064a6404692190cbe04f206cc0b7119a074418280450d6e3a9c6588cb509e213149b4912b09f6137406c8faa827b1e9c46084ab0a1e501a06cd1450956505a012c13f004901ae3a981ae80bb44dc1009336804b01ec6769404802f154c2b28609078a1b8a005c0d91bba03643bf801700160c14022858f011d002e022947b053a1dfc04787a30f32231406c800b002e074401280e9283d00962418045011e1e7c3378471234e3c9a00bd47b01b20a743bf88c500160a84022808f0f4642b43cc879f109e4c1429f878b0bfe17ec2dc851900ba02ac00b802500b201b4035882f28aa09a48fa807706660cc409d813d27a20bbc5f4864d1e96336c40042ef9e860d7c400405d808a51ec3bf808f0f461e6446280d903a2507c022808f0f4633ec67f82ef05d60a848568cdb281e0e5a005c045011e1e2c2fd83051826002c807805d0cde163e811858f20390176022808f0f46466c3cc879f260a1e2c2fe85ff119a0c14241805c80170a84022800a80bb409467c8cfd2046191c02e4471a04a191c238400b8582002a609c2a1008a023c3d190ad0f1617ec60982f30d561e1c9e8901d00be47d467d8f2719b64932609c0450f164c14047879f0f461e642dc85ff203a017c8fa8077027a40945f4c84f24665032462c8cd01b23f622c7c0451dd101760c4807f0a161fac2c7858d11161e4c3fa88710a8e04fc8fa940500f601741a882948eff03643bf82a127d11dfe06c82bd201e0aa414e93e90efe011400585fb243205ec0c28f27234e3da2005c01d1d7e0d3c7938185027e47d40ed800b24551dfe15480d9057a403c17180a928f5196e427879e85c71ad4171454f8d6a18ea14ed47d01b351ec02280d90cb6153c466808f0f42219c4f5877f0a362314150829d054a2fa45f28dd10ece49348d648c5a8f603642a7877f0cb61e2c2fd8045011e1e8443389eb17da1aac9e892b11bbd1dfe32d8045011e1e8443389eb0f3e213c3c585fd0bfe17ec98291e3119a01fc24194151ba637fc60b8c131c0a504415086b50a3219543f585990c7614cc30b84a50952159c03385d9113a079443d8db10b2a222a3b6d1390eb9196e32d82f30d561dfc150876c8cb7079c15d8dc505420aec6e28ddb1bc2196c34e90d70bf64f3a3b6c2a9057a51dc19d465b9bc23644280869d263a076a2a7c0d903cf07446da40d9a8f60c1402288cd01b2478c969808f0bf61e8477688670eda27ac32d82a1118a0bcc28d854f03ce02ac02c882f23ea0cc42648f4483cf036402291e3060a023c7768cf528f6036496985fb060a01148f1808f1dda1e84433876d13d6233432d82a1118a0bcc355878727a2079a2a7c0d925a617eca3d88cd008a478c182808f1dda1db43d0886713d6196c15088c50d564f4417987870a361e8c856805328aa336c0f380ab004a01ac134839706ca153c80f4cdb86be054c91b41e7a03e079c85884c8918b0114047830523c63bb48104801a6720e5a32dcff71fea196c28d86ab0ece1a5426f84e70c4646243b386ab19b2336c0f390b10f011db602280d9011e0c148f18eed03a23e922a7c76d0a9e23123c3c06d285d19fe35a86428cb70bcc7fb40d9a8f60c1415482bd01b20a8433f88010f0e196c810932d2019200615e830505e61e1c32d90208f0f0c140228a530f0e219c80687a1108a076c24a945d1e4919fe15082bd0552074433f88011f423eac996c6ab05c520060e883051f4a1e1e52988670f4245cc241932d008a21142498533092a17fc434879910ca213c34e88cd28f119fe46681d1060a011424182f31f4a3eac34e932d14a623449e7886710ca21a42ff8845109e1e64a41849281b351ec04d83050cfe03643c3865b919a13f402f94851dda196c9a091730cbe08149954787919a3f5a06cc8cd008a120c34e932d14a6219c43288690f422114427879922e6125424985ff0a6651e406c42e388ea0cea06cc04500fe120c9968a5310ce21b443288690f422114460879922e6076c24a849302f617fc29980d900ba1e1c17140d980f201dc09e854710e221cc06c82e304e309c43c2467f919a07447c842e38d3a140432388a510024e0c7f2867f087e0b8aa44c57523a951f60e88fa6a8f7022c0e880c29a831e7c8418d40a8ef11d46eb50d7857a435a0e8c0b303a151d630a8638884f1d0421351218e824482a2ec5fb1d7d4d2e1d5934a87f7180c1fd539b85aa4e6aa28c50d0fd55116160833aa87751743d354358a7e1d04a2254318956023294ec05b25394f3638984dea7330aec15e8eb8a65b01fc970d43b14a545163cb87ad25c900360a8819f0ab20032772c0451dc945062cc92eea25f0af476250d79d7e375a84ecebf1d893bae0c580929dcb142484e4ec1a32a) (ReplayFast.packedGroup 6 0x150c5e78bd30c22405a5e9c4af202e015c27a849c979f150c793928d0a863e9a2e4c03900ee354c9424543a3463e641b392351ac601245e98bcf054212c4529886710da219442288c1092612542a185410bf617f42e486170a9d1726427869d0c8e141c24285c88547487c37a861b05464b4291acf990962294c433886510d22114427879926de503490f8fb98a7e3ee28d1c6cb1f333e641b391a3090e35ba8ffc4c30cfd468e8ff8f9923452ee625a8bb8a3ff3e6471d516190d2233a87ac4f50ac2015c25085fb0c1619947f0c7bf254d3e661b38f991fc236440ed87a110ce06141508a53095e121c323869d0d6a190c17785fb1bda0af446b44878542121a7f0c4b5251a38f479144878d6a121a7ccc3671f4638f6308936a890f1844261864286cf0d9c2438e3d1e323e646e7918b1c9d38f625886cb1ace387471c8bb980be48da243c367091e121c5dc8366978f1ad41774bb989623c825d5c05f0962219c4328869108a213c3cc849523ee01e42fd8617050e18ea365c4b100150d9e7f083671fb21b2c6b38d8f008236cc0c2808d0f42219c3d385df0c8e1a742938dd109ea15549b592470eff17ec9b246cb896a017c3658e1d246e38e2365c4b51f224a3478843679fc247fc365916121ea458425a92350cde130c34e86b51c361dfc71e836706aa2eaa3bfc3d1060a11d45e38bb9074e1dfc38e5235896a00f402f8507090a01fc04794110f3e1e8c3d08847109e1e6443391f7281a01dc29186710246218c29b85bb0ada21f444785e6a2c300f48b082bb234712d402f8a5310d21e6490b8e1ea2c312d4323869d14a6353c9ca88650bf60a1c42791f70c2e130c35a863c8d973e9c3658e5c99170c940554c8989ea15549b5849b0c1a181c00d87bf0d6a16b42c485810e9204bc3718157244e0df41db91e68d973f848ff803d090a13d42aa92b1201e468c6458c8909864dac303849b0bf6006c32382bb246a023c3d3879f0bbe1b2c335874122c1468e9f48185007a017c04987a30f32485c257855501261e8c3cc879f109e141c8d152b18aaa00f428382b725f21e7c3d1884f0f32130c8d1436786de1c141b352998036489a1b3c36f06ce0ec431d86d106fe18928ffcfe11bba47fc6b45235a48e489c3a551ff8aaa01fc27a8507090a191c34e82bb23fe05dc95951ff80860aec04987a70bbe35242fd936a9fc33f846e58fed1e2a3e5c93f8e4a9fc33f848ff92351f8238fc34e84b5251548d67f0923523fd49fe25a928ca46b3f8491a927f1e7a388c34e928b85764a1a93fc05f251a39cc91bc69d242e4a449bc5235896a405a8ffc5071bea36ec6cb8d6f0c8e1a740ed82bb030a4a1c3d3917511ae12bc46087410bf61ad48d7c779235e18e28c5c4b3251921c6259928d1e4d15960f293e4890f121c05b8fd8890f02dc8ff85651f4e02bc2438533896614ca243c603009603a43238485180e35cc601807f0576023c3d3879f0bbe091c335858b0e82121c8c5900e8a67002c72e4487857601fc301804b0c8e12140c480930f4e1e7c3d188470bbe091c856866b24e21d0c3a285330a8e21c43c986190456121a8d1c05f0d6a16042c48567027612b403a8617050e19022b2d1ff0aca02dc7d34565816e3f6405792350aca12cc02f909b2346485a91ace271b3648ae259800a8acb180c3238d7305760614005856511ae12bc3d387a30d36177c856866b24e21d0429f87830b02162423c812f02ad47fe05b9016a17b1ad4974484987560a522e2d09b109242f430182b90b89159602085648ce716440da817b00fe142c2a4808d00261e7c3d088612816219c2e986730a4d464e0219332a3133f5415d8e58a28b264c12089a2a283011c0c390d786aa03da84ec2bd05763f9a806c35504913f867f08e23008e392a7f0c04300823c523f7c18b06aa1fbc0494fbba3623522790d23521353bb60258fba9847308c6108396985f30bc61683969dd3142c2674ee5a15a125a6cac7170b09350609681ee9a731d4c9f94ced848243c22a9c2f117750bae1758bba8227154c06f811299b7016c90b4ccda4fe05ca664c4f118ea1e7c4219192853f152c29e4299853e0a641cb465382a2194a65ac559190d32c627e92d898f315cc29e4c758a22450260bc599033e16ba609c4e70b692fbe022808f0f4642b424a87a110ce1e7c4279083260a23a43cd933697d3140c69c809e963b143494e48c5898a1564400d19f26d11e6e0f3858e8f1707f4102929c8eff440c235468d85aa0a1c19d464da106448a2c7c5b715f649bc843827904ae23244aa42ed88921a5214ec2ed053915960c2809285c7421c16a82e288e30d1c1a5826285e31c5432042ef88ea1e6a14ec2f1072d005e0c281891b29002e00580b7002d079e84386770b6d005e00b829d00160a843c585fb003b13149da401783ce0aa400586b7053a0a8419d82bd004a07446da8dd7002e48642fd865f0cc6007420a84131639079e16a81e7004a360414e800b057a375c1548045002e3504046401797da2fbc0bb817b030a368c6c893ef2496005c23841e7804a079a14ec0250d1904f682e8642804b002c0128045011e1e8c3cc84c5260a14fc3c585fb1fc103661a3928a804b002c14e80b70542036415e82a9119a0c1402282ef011a48643d185fb0f32466c01285651d1204f47728f248acb)) (q (ReplayFast.packedGroup 6 0x2fe46978c37193e16640bd91730f3e213c6938bf90a3a0a8c27e805f096a129ca398d348ba314741078c4517a22e9c61e82a31892156402f803f068e15bc4288855108a1e7424a909b0bf632fc614456f80be13f42cc9473094d083e1dd90e70015078e0578ce281af0d1c1a6909681ab082c22b84c88027338c0f180af19222fb41c3838506f60e246178591036a178c27f80390ce615240bd801301ae03548b9879f0f4a1e84840886128120ba443394030ba2174c396820f13d610bc3ad84b511f621f42b7486b982a0a8c5ff41e386f60e241a4834d2496167c175815702ea05dc0cb8199036221ac2578ba703c62f6c25a8c8283c705dc2f18041011a1e94174820d041e04fc22b8bf503c616a42c44ba797a212d461e486b8bc613fc5d48ba717a204fc10682e910d627aa5d3c041174d2ea65ed8c1d22aa45ca5d2c19705d520c60d491d68f830e6c1e990e911351dfe37990ec85d7167ca0041e386920d1c0f182eb176e0f4c5d742eb86920d1c1ec83eb1749078e1a4834717522ecc1ef8bbe804b0d9c01281e30efe396c175869d0a020c148b38599095e14948d88d6c8f5341f46a442eb85d637cc0058045095e503c5ff8c6b0ab236ac0bd808d0f4e177c35a8c871bde0af46a68d490e8217ec3bc876b8ed6329a175c69d0a0219bc01c83bb1a5231ac7be817b22e61e8c3d287a10f320ba44338525095e1564175477f83c600941b38e5b0d3a0c143d48bff180237f429388670f42451c95c8dcd0efe45942b0860b0f7e35b23bfc69d0f5237f429388670f4237cc96f81890efe37ba3d4c7a900721a74280864722ce158c8b284f5095e17ec29290e32562219c15e87a1228e45cc332817b0e824c847bd8f5b194a328c91a47a987764052004c009001e4bd23bfd2b9035615647498dc4877712dc00541e383c60d9c73c8dfb007234fc012866f0efe403c9c58f8502f602343d187a50f320ba41dd855d09860baa1ddce790efe403c9c58f8502f619bc1dd477f9cf237ec01c86470cde062415e808d0f4e177c1dd856322ca13d42cc85fb0ce347342d643bb9bf639e401c808d0f4a0ba43d190ad0f3234fc8238671095e0bac29f9271092e3fcc2fd87c085d71ad428c85810b1204ec17581b10baa1ea410541e386ce009493590531cf237ec01c904703c6403c2418647035615647498ff30576023c3cf90eb287a3e120f1d0531bf600e4323866f03120af404687a70f3e20c43bf8f8522c6492c0f186b50776115c8f3477fa10243ac009923c832703741e281928cff0af433540258c8e0d9c0128c8b0d3a19fc6cc8d7103b61e9c3d085df10ce149c529877f1bf919fe645802506ce396c34e867f0c8e351c6428c83007213d42cc8555248e1f8c3a0817722ea45cc15d87a71e2e177c87a4d478cfe1a74280864703b61e9c3d085df10ce14943bfc4af09ea15543bf92468cff1a74792866f03b61e8443385271a8e350c33f477f8efe4cc275fc7050dc5322e645802485d71ad41754c8b86ce19bc69d8d3f0cfd322682e8bba85d70bac02c806d00ea0a1c5dd42eb8156322c175467f89863222012cebf06ce00946f98d910d3a191c6b8800b030a12bc35a82ef1bde0af446b85fb0c0619fc1508dcc804b3afc34e85010c8e0d9c0128f3b1ce2076c0c287a70f42177c46088670a4a12bc35a82ef207a0af446b86690bf61d048d74025896e009472d4ebf86ce40723e0c2a10cfd19c673c8025208d0d9e05782a31b6a454c151836701d21f0485e867123463afc25a803925623e428d1c2bd1f41452e6a685df10da233a3e0c2a31c7519c601c807f096a017c28384852296023ca08879f0f461e84427879910ce47dca0680770a4619c409183a90fd6051c29b85bb0f8221e42b65153a17a12d41518e3b004a3e8a871c03923c542f67d382a3815e468c1514d6d8d3a191c8b3856322ca13d42fd8d490cca0af43a08ce7035616d22cbc8230b2d0a8e96982a306ce141c34e8d6d217a12bc25890c521c62fe402182bb0ab2023c3d387a10bbe219c6a48d4d0a4e17ec3a08df7281e1ad43c1846d194d42f685e8d6900160aec6e550bd8d3a42f400594110086372a85ecd6f1dda359a6b6d237217a37b43658d6ca17b42f415e8d68a17b0a848a984af218a062404887a70bbe42f46a451539ad21a740c4809122a64de2969c2a31bb94976323925c854702bc15152b18576478a953c61122c9497634e8d4e8547468c1b382a324ba396495381ab007212d452991e310d20aa415d87991b7a3f52953c039096a017c529869d23c621a446882bd213a1e640bd805300ee3de42ac813b21413a4e02982c105420d84749525da34649728d9d1b30c814976151901681bf037c08c523783560d8416080530ab20a84749c119005e49726dec03906c2014c02f8e9300ee0a1c09d8dbd24b93afe15086111d7d48d60d5856322ca13d43058754a34749ac1b342a3815e0a8a299cf211c8d0a8e1b38533060a03a42598f21007e12cc34e8a53272a219c4328869108a213c3cc936f092a47dc151940c9f330a842384ee591b61c625e9c05f119e4a4490b4bcf896a12c43e8d2551bb10fe623c878286cf02bc1b3429f81ca0a7a1ddc3bb23c20fe43a087788a870ecc3e843678a8639742a183671bb921c677287a286cf0d9c2a188711f4d0d9e2a18ddd06ce) (q (ReplayFast.packedGroup 6 0x2d7e8779308966b10c42178b5e965f2cbc5cb8b310b9e2e72597cb99165e170459a4b998b86171c5cc51c19916055a8dac9eb252a48a25f4d229252a149a5d3c4f517d11dfe1ef877e8f0f0ab45d3429b85361e1a8d8c4c50b11157e307855ea35f0ad49314cdf8ab2337a8d1c21528b523de28788f6a12f02c484b517581ba496a035c05700d526ee21d89ba853f166c14f50658be241928b1c19f04d945561d593f88be704b42f94cc180263302050c509014108ee023823a846f011c11b51538bfe470239ec0890e792bbe2888aeea1eb1d8434750e9a1062ea20f2c5a503ca231a785c5551e15439e2cc92d48b1f420c427858e9fcb1a747f24247890a091a855c51721552fbe2588beea17b01142589286a16b00f41478078a12f02bc001506f8a4a4a4490d50298c2e0a1c806c4c30c813e6632892449f0b11f435a87829ef70eec0014861851e21827adc4fd096a4a9279dc64725e13c5e2599200991701546454e93898244aa6fec53f256535c628792688f971f2c3d84d6d897e13da6a3c647057601ec95c4d2f89e24442680c4b3027e477490d4cbfa23e2bea65ed46104cd32ce323922088a311441804ca788a24f62438c04510e2024a64fc04523b6125a648d3af211d32360d89280991712fc2ae8d5a990f167c0ca85ae8327169c0c94c8580764bb2635c2dd0639308600180c497d3158c60b44ab8f3e420c8e284aa97c31a7c9de4bd38d3e1aea32cc59923aa1d9c2b886590ef12efe0f285dc976f00fc24a4baf8a7e4df25d5c03901252ea60d9926e974f0adc7ff4b91891213d495d4b3d8626118a59bc1830562024a596c04f20511a5e02d869695fb47648fb4ad78026074456b8cee81fb03f400981d119de332c56bc057054201aa07ecad70d361a7462a801303a22bf469a847d263e0aec021808f0f46466c0098347069a349459684f526522a446478ca903160d5406888d301fa4eb46af4b2d8f0605dc6928013068e0d342d493291522323c654835501a203dc09d8b2b8986162257ec01308fa010c15d808f0f3e420c57e82d50026022c1198bed1d82016c3d1879925f60a1c09d8be906760b44211918095fb421c67a4ad78576010c4748c54822b067c0a8811482cb1f340b241158ab2045255cc51721692ade436937883370d1c1a6804d03352aa625b933f252a471254ac03f00922f6a548c18f05d52a1e2bb8586950712d467a40d58c8a4b5a009c0d5236a004a53fc51d0195083e60c81b3041d29e668282dd18a929d63b7877890d723c446e9308906300fc5d542a393b60f4c4f840d581aa33bc00983050a3a000c62a8cb30546004a2b7c4b109950a8e67a850306920d3403286a327fe21948419229013e0a8c418456587d22d920fec30502b7000c67740d586960d1c02880d502b60b1c308826a82b7004c665815b17c20a3c01e86a3272a32f20adc013060a07f4665837b070e0a9c5f6801307120dec06a856f02ae159401e828f070e0e24037886b06920d3409f8a91012e029c53a816d14fa056c6484a73896a2f4a2b7c1a70add21ae64188618d464e520fec0d500a22e320fcc4b5242d0356674801319661184182838506f611fc2b2851d0192029c15980d5012e07f42b7801308c20dec1c4815703f107f61a48347166e2abc1ee8b3c83f307f410081f915f907f655081fd14f103561bd8389165a03545c8815704022a52418c09f03663242396cc15051e3382339cbff051e33622e8d2830d7515be2ae91d681ab158c418401399c6004c06a8cb28acb0214244805122ed035662a80d5098f022c0f1442586920d3492442a3836205d42d28d008233011c80640d583c6035408c41e38a3a030a06ac385071205640f581e303660a8c2128c77009a0352212c17901d206cc1bd838902ae1094161804f1f3110961a48347084a025c67484c717ca04fc5418a7f07b62a02263c35505722caa212c347155629cc09f8bf506aa2f92151c6df0daa0d241a381ad27720b1495585db084a185419c82a302f231da151caa9156e197c55c420f83620d241a68c19184206ec0ba85a51889078e1c2837b07120e1c6174119974a324206ac1a915ad01ae1a58347098d004e6598ce30026078c1078489010e01ac2578bed096a30f46a1851909ea459c2cc936b1d3e155492384ed190617ec66c87410c8a076c15d807ba0fa19aa035cbed0912021c035805522ee016406a8119188a1224043805522ee016408c834b068e0d342ae811702760a8c03b807b007a0a1c2638c28854714741518c490f2a213c2b7411980aa0d1c1a680390aba045c08c80d7827605dc8f740d58912021c02a917700b20d2461e8d4300721594651817b22e61e8c3cc80770276035a035c5d100d630f46418d4303b6061409f91f50f4a016417486731a960bcc83781b101a919ce28e802480d7174428e82a300be01ac6228c1d1892485c17987950f32213c43491f7119e185c34d907480d714741518349251a323464782f309ea15542cc92470b5e506403545d18a3a3034435884109ea15542cc87e303ca01ac923420f83c6338c2e885d30ce6083c3968bec841f083c61e472d87120dec0ab84fd00be002c60e92170f2e1e54422884f26de2a1c25346738ba62fe461b8c7f251a349a2e9c5d317f212d469345d3896e439a2e8c1e30026338c1a4924b0ba2) (ReplayFast.packedGroup 6 0x2bb45688b1f04e6212226ccaad15f22bdc2e3875d11f62374846881915ea096c56244d1a01e37b425a903c84330ecc0ab4171814e111c2d3821909aa43bc0b84219926a0864963859f0b590f1e2bb8ab284a32c4c5798b15049f1c64117c8f5278108662d380a7088e0ecc4c8846f02ad05b60bb80a7088e169c0b68219132208bc127825102fa060c71d42519c5e06247a7424f9cae3d8c0bd8fa0845f05dc49a85b1010a169c053844702ee08644c8802102da0e3c06c92f7126a0ecc1a3870127da1ddc955824b26ca13e48cf926d04a2445c2d791bd0d2a1efc2fc861700de02c484b900b049e406c1178f7102fa3eb2127cf7f02fa3f02117c6a11bb22bf480a421982ee150a0b6c46f014d039e26884d50bb9029e1d98021014d036601083b3088a029e23f90b901b1008601084d309b20ecc86180e7014e4bb41a38223066a0ce40ab91170c761c5413f90b08207086422381ee814f008448780a70a56088c27c80c2814f24d4182853d21de243c081816d04660cc4193822f004220bc295822309ae15f426a84d1015e01b405392f70bb22acc990869915a508be49e8ade82db040c1d9834727be435436690b10506153a081d0ef126a0a849c685b081cf0ecc08180e680431ad4010410b924209cc48d402182da4e3448787790afa0ecc86a86cd068e42c423686cf27be2eec877810b0a7a0c1449a905d0a9e188c3b78021189624dc49f891f123608fc168891c82db08cc877853d060a24d447f816d0542247a0b6c919177605442d3810321de05b404383c707660d1c88b92ed049e08bc85886b527a124661e38bbb121e15f447f823321de042c29e8305126a0a8448f84c519ce0c9c48c911704a208bc49e92f7156624b21e3c2a1078e0cc441743c7864e0ecc9368bbb02a2243c2be88ff046643bc085853d060a24d449e8ac10716111c224932115660f1c19c806f016e18a426f8ad3857a39140128e82958314f487785a717760544487857d0206042c56080a702d92b062fd84af0c221314061806d25ee036455983c7188e4864698491f923624bc48f86eb24924d2c13a8938927b2b0456d8b0b15a5247e490891b161624ba47fcbbb21de042c29e890f0b4e24d41d9857d16262c345838af711fe4bdc59185c1123e1afc37a86f1162e2c84936825b15be2b3449e80d90eee1c549e08b1b163223ec33a82750f7a187249ecb13161a2c8c2e08447264224b61e382bd1cbd247e29e85a721de243c57b88ff25ee2c8c589857d161a170449a8b0701d24f0447c887325a123fe29e85a721de243c57b893f127a24d4583857d161a2c4c0a8810301d208bc88b806d02da2aec09489550b86220447f93c116461dcc59086f124652466496893d12322c2c48f50ef876646aa085cb2d06624e940858098a187169c9258bbb876611f40ab453d8d6a0ecc87790c327be1c141b5853d0726040c3088bbb02ee243c2578935265a467c12592ff08fa4d9491f84c500de2afc0058d21031232ea9b2c4d309c616ba29ec347076643bc86193df0c121c143df836b0206243c0bb89350afa16c429e93a8a1df05dc49a82a121de16c2861d3d1218517de2fb8624a1870ecc1988177126a0d1c2d8870127da430c11790b0a6bf24d42d84bbb89d213640bb89350b5d243e5dd893509b2243c27485ae961709cc58553398c4a18fa5ddc6b51775304e26b8c128f771eec80753338b9e4d7a996c33125552eee5dd87050d9a0d1c321846d20b92eee1d990d505420c9c49a915f0496467c17883b306d643541a386430c8218243df85af09a6312c97b8695177543ee40c90fb109105b6223816ca6430f1c5599010a5ef1c4c22480d8a493111438a828101b1299e5338a69247d05b60b681eaa357087c0838156a1731b340a8836a9d8349240d74ccd857a402a073c36b0da6039a0b6cccd02d9312e13f8283222d2c3e01c8ec08b4f110c1d985a708fe224c82d86b50ef12c2e375934a957f309c0128c4a8b4f086410f92f70886169c8d590b88b4f137427185a6956b110c1e44ab395662ad458585cf16292ad62e385c3161d2ace55a8ab30b822afa97bc3b308860dac36783c8a5eb4bd4818869d20594bd6351869f209d4bc615982b51cd94bb691f93dea22f042c88b445184f602a422843b987724e9c9ac52e9a5de1e52343c68705f54b6632884eca5a716640d187e2a54b1d046a645a789aa169a58ec1bb16394a468429228a40f01149039228999316646645209807e48248ca5283837635c2940c47d099149a62818843215a420c427886924c749bc57d85c30a45496e12a90ee99d719e421f871b11ea1d7a438c60310e1092e26b8cea848b00f403a40078496001c12243fb80960fea461c6cf0dae18523e3c72b0eb51a9633c875b0d4a1f1c47e473d8cee1a9446187bd11ba187435f871a8b4f42e41e480dd0b4e1cf291ec38b06fa0a9a91bd26f252a32c260bc559182d48d60bd8eb10f3e4d1a901c5591169480603291b4a3eb44644dd507fa40641fc99a51ef9f764dfa7adc05f1eb547963f08b90a3b74bbc8ecc4e72401475e288852e90e30aec4384f9989ae3e628e6c24b00e603da36cc6d70db215dc1c88624a1df0ec49f64ca784f6329a5cec34707620e5a235c45323c9119e235837108cd29ee09f8a7a973314bc0624b1f95da0c3c58f4b978dda)))) (q (q (ReplayFast.packedGroup 6 0xc749dd8721086a00242e693c926ed01663538cfb02ba338c02c869b033a2fb401d828f00d6191c03888cf1a9e12d494388650bf6420c8e2821480d73384637806b00b634d425b8a7924f501c6147807121c6294c4338865228e420c6a491c50bf6085660c882f18a501c614784b700e2200484a82dd0f5a1ecc8a388c11a9235347f286ef270e17bc45288870c0906763538cfb02ba338c02c869b033a1cb410a842700760a3c61491e3096a19ca213c6a717ca2f4402391e324221e9c2ef8d490bf612bc36f8387267108560568012833b000c0358bf91a6a067441785fb24ba349a0cec0030d99057667d8ce300b21a9c34d8013263e2a440ae819f0346323c63e8c71183a4b743d0886726f22f6c14784b718e601ac63f415d80261a9c34d805919c64c7c1a38115191e31f4323815d0cd2199c3a085fb15aa0b3c4178bdb051e31ca0aec013152231c445788b92106211c96e8c1d17b647140568c4c812b0d241a384770851016667186a70d3633ec009815d033a0f4402c8233012a068c169409586920d1c5aa8b5307a60f7c10a8b5680b305dc009805919c201ac69a8003012a068c624409594f2428a02cc17700260e1c1c285010c8e159441581a3185201ac61b842700063244180805916a2259c4b2809522ed159604887a70bbe45ac3348873063d109e60c8003186d06762b2819d084e20ae16e8c551996000c0358cee884f33840358d35000629e20cec01319d211dc36d8233002606740d08349068e30b463b82cd0082109c8c3456582ee0e1c1c2856510563494668806b1a3e000c1808c5f16a24e4404b8c329057159400981f7070e0e1423b82fb06920d1c5b08b51166a2d741cd842308ca2d8c41d86f3223a0d5a2b2c013070e0e14119856503420bec1668b508acb429c00981a318650576353856502ba1b6e3238d048acb0d241a38565158e085436d83df07ca2b0a36dc349068e2d941f98ac482bb0d241a3815d0db62dbc5b287750eee2dd45b88b730e421bb49ea93088db7057436d882b11d61a6c3a087770ee219a44b7896d16f62ddc45792cf2612502c11748eb82ba004c36d882b06920d1c47583a12612236c409890f16ae2de421488fe921f11dc3ba89bb170a23fc5ad48eb96ee243c3ba88eb23ea2e0a415c829105623744799309121f2ddc3bb877f17011b6e1a38b670eea1ddc5b68b6916d61cac21d86e707824c1c3a3415d802607dc1a4834702ba2d942178b69074e0bae412846482bb115c00981f70d360e6c36d842f08ca20ec41b883911ba446489c8889261205743a087710cd226044c18b83115e4b3ca0593c082bb1a9c1a4834708523494280877f05d6261c4c48acf1932057488448ff8de60d5c47cc23305951b6e353834916aa115c1a4801303ee23e41a4834708521b6c1c28b710efa43c43b7823322fa13e416948f987361dc45ba8b7124ce4b2a2b2c349068e23e41eb856491f30d241a38ac307a62b1210ac3d1070a0dec1a483470eea1ddc23f8b8516e62dac5c08b7f07ba4c2456788d9042a44e45258b2890e70d241a383d907d62d92417c04f28a9209e84193249003318c0358c528b63343c2d88bf08d9b2fe461b8d2b1a4e16c625a8039250d1056a3f866c876710f4090881a843f12dc274410d80b64caa010c021082610541d985b1021a087a26cd001056a396224bc1851e450f1e0229133092d098626985b284a709841298705068e48fc26c83c70d331cfc5e145e5891218522d3c6eb0e3113ae06484eb0181151686882af1c8d150e39383ab27ad13ae279809889d3140c83744d989d64e821e3c4e909c600d2173c2e70c850f0e15a90d085cf41cc31c421f88ee055a053c4b7282500861d98021014e0e2c23f821f02a21f2210fc3b30042029c1c5847f043e4d7a128c439078507362dc81cc8433171c22093e282e30f94876416d8e3246642f3402b926e00ac01a40d9925224ac01a40a782e208641e3816d014e111c216838f01b24bdc01085a7126a0ecc1a3854327da094435e854522f61ddc2f284d915762c8c58b85c704b60b9a26cc9350bca1af426c85450dd62ac45848b031496096c47d8ac911ba20622f2cb010dd62c4a128c0210a8605c410c83c702da029c223838f25ee169c49a83470bca45ec3bb82511566032c2be880084a3032c28e871904a250fc47145f98cf24b6a2f2c16d02e208641e38b1302da029c223817104320f1c97b8b230b4e2bdc39580d915d6150c216838f00420d1c2f2917b0eee2c6c53f86a48bcb2bdc5918abb149623e441389bb0bca0acc56f45e595762c8c2e3872b24b6088c3bb82e68a8b1ba437a8b068a8705c410c83c726bd14ae6ab8ffe878f087c9f54219a1de088c49a82190eee16c210cc0d902da086495583c7126a029c21692f70b4e16c45798b1524b61cac2fc43c789f205b40538447085a036497b80210b4e24d41d985430b6216bc07492ab27da166c111926d24b608cc3bb83c70a8a2b14564852b1599151634c85450bca2bdc591872b05cd17961d58b8e8a8b236c4718873112215142f290970a3a032234ccae516122c1c5828b0307561ba467545f9962a2b9c5808b1316222b2c3758679206a0ca2173cb2315d62c6c566867904e60c3c35282e70a3a14f604d80c88a571bac29543c78b720f1a295c71911b2238489c87f92782) (ReplayFast.packedGroup 6 0x3e84186470fd6003c84a411b830a05fc7a78041031605dc08d833d02ba02d474c415d89e202d46288c4f0eaa057405f8e9682bb1b5c36e9363056a313c62884f1098a28848958e9b1d46057474e433d8b3605fc7b4411b8b3605fc7b4817f03163d8c41384c502ee05fc020811b149e08cc278912b1376292c5488755067a2f342558ca895231c5c6528cab0b0e142416e813b22b91d56a1087550a961d2a525c05b149526ee27884c502fe44ac41380410236293c02d89bb149723a452549bb82fe046c30484f1098a44ac4138041149e08cc4dd8c9d19423e0c255c4ab26c526ee0bb817f0236209c02d8041137651a430b8a910f424d8a548c7ad10a242542db8f889377092c29f82b52609209e262817f008206147a7811b149e209c05f8f7109663dca413c23309e201fc89580bf1ee232546498f731eee120c05094250b1605a208dc17f1eae06140bf8f4f008205dc08d8827152226ec7b04a9180b62a42413c82715063db2548c2ad23f12a0e2788e92904f209c53c411b823629e605f8f6094973e0c2598f88823712bc278809b01160c14525869b14f2046c7b291f31ecd29e62788b9894970a3c15684af276244ac7b6499187864652474d363210a42522cdc17f0082062c0bb89911496166c7bc84b711d60eec74c88e91edd292e2cd8f7907761a8c7b7459b9932326c3f1859b0b3a28824c8c18502fe3d3c4c88555264528ee3518428944346749b5499182fe264451048e9856a23a2510ca210a3a022c0bf8041018a14740018f710d460ad49438f7c944305fc510468d80b649ec3469396944326444ddc00b1ec9264625b8f6486b30e041be81f281eb03d41ac41a7834e4eaa4c4c3af076a09a24c3c4d309b644424c1c3a1172d2606272848d0916136c307862921ea1b8a413c28f007a209a4b7c4f9013125b6139830f1091259622381f2927b09cc1868294925b224c82d877c925310c4960491f89de1262417c51710864764417491d8a7e28ea48dc2b5211622bc45c9083108e42540009362923306542cf91a722ea07ca487c2af1ffd23fe157828f102d23be25a91f091d714747bd487780b6140c01f84b7144121ce1d18b3c84a31c9c1284863876a09ec1534835815243f2308c8bb2669127e30884c3093d059699a81c10b2203440b287ac905f12c49778842905700fc8e392fa904f016c97d87ab2129205e34f93b090034e5c93d852509d20a2414888652106027c21e812127891cb615d91948de30204a2846df81de051c87f9308893b0fcc07a849c8d9b1b9c9eb41fb874e07ec96446c5874e081c95f8b8e8ce71bcc1f583568b6308242324565877208cc87844c182d602a40f6413782d64542098c1370261103e2079274893b1bc41ac88170f2221dc47985470d8a1d1a214c20f01fa33ba213c4b326cd083e1078ce3017a338c2138bed096633d2213c00b18590d36323850f10c5083e67d8ce3002607441078c2c842b016c910420f99c602e400940fd81fa338c05f80fd042a083a1a5c4dd222108561bd83892381083e07e84c100b21b841c490b30aaa4d5c2c141bd8a7e46c207ecce301fa33ec059801281fb338c2138a9101f904ae842869681fb338c213820f068e0d3467d80fd02564ca40de84b5194605fc64141bd97be05fc5ed412b99c6083c0458ad701fa0d2c046879f085208543d1919b21061e9c3f881f700fe0d1c1a69329093a2f5c5ef8be517ea2ffc5ed848500ca49bc06883550f0a06f407b822926d604ac2fd8006893b12d46918cd91946320c9b580d106aa17ec8e6442988521d0423980590f0510a6239820f15ae03f4541834b011a1e9c2ef879f17ae2f7c5f28eb1057630346a684c91829109e10784258116030a1a5c03900862f92107c34b084e310425f834b084e31042778059070e0e141bd8389016e30648eb9167188a307405f8bd1184a07cc885820f084a1eb461187cd0b224742213c0bd19f50d2e00980b91859093602d882680b3016435a8ce280b3093402c82af1995093602c82b500b20aa41c3838506f60d2c1c48347084e18cc126826a884f01641548387070a0dec1a58389068e098c126c04f185d085610a82bb057a334210acc29057230ca0cdc19b1a99067647791948337177c55b40598d6a01620aec03909662ebc982406b807201ac047415ba32a41f4845409594f2338a02cc6b300b101c616e850f192101ae6a98ad880b333ec02c82870d4e1a6c1c3837b002618cc31b82a700e201ac0ad809522ca2f6a0adc00318fe066c36640958d3646a48b28c8327263072035cbed012a056c02b849d00d645e20adcd091a6a318c28082dd00b6324204ac03f18ce0572038c69b0d4e0164319863700e20e1c1bd82a7050e0e2404a804f283a174c0ce815b00dd0676027808504660d2c1a48347069a09344e689e51432025c87883dd01b1057625b8079272e1e64637886926f1028e25b9396812b174c366815d009242f48f18d4a80e30e1c02c837b0d361a9c31686330c6e0a9c119801303ee0a1c1a3848f2352015ca0e8071059e1b6c1e8815d0082461c3a0809502ee0874051415d97a230f401d93948147010494288d7230e1e9c377916b06360c7c2188a9d08ca4b0441d8835223a18141ab85ef176101c62d88c3080d70e1c1c4806e80131404323940721060b7447b90950146)) (q (ReplayFast.packedGroup 6 0x26d446c843f0ed90c0650d8a1d0e4228441808a1514321de41d586850e3a26d446c843f22721d7410c85b9026a2532180ca1b143a1c845088a190ef21b9c19c871911b2236c89c888917fe08644da894d278e086c093847f07a20c025b6ca1b143a1c845088287076a328450b805916da28643738ca3194a236489c8bff043226d4653894c994b4c2460c89cd121604bc0104ca394321b9c50785c11c2a1c845ff8c9d26ba26d44a6866f05e9328634d8778993b11042e793e29937190417c862305f932665148c959432124452a4c93868e1c043714c918d46403a647c3e7132927464f085c113a11f1e52e87c713d9320e3808b230f0131fe34889f098fb16a4984871b0dd6273a4fbc9f707aa26b263bc435085e27da639c8e50e3931c637f8b2298df27741208a5497a331bc5e88a6c98df19e433e8a5e98cf28f452289d30dd20d6a626c4b31899318e12f8b62805700ac4a04c5f84ea2122629c0031cc5313e34e8e6a989b12c46f34c4b8dda0d6a624ca6b13b60fac50247ef8fde262a575cb0715d5311652c89d707d6280261ecc3d0cba295487889d69883269c1f889da987b276c8788a689867264c87889a8805700cc00f8027006200ac32e893a96c712342448b629863123424583471d7d30be4cc83eb13252c1e53d8b06985b000c97a4c29a00a0b747654c2584b2185213ec48d04f90d6e1d0835a826b122c09a85769847123424587170dc615e43844c1d94e217045224c19875a1c6a60ac3ad074a281a379c6f30dce27725ffc67d25b50f06393842f07b20f025fcca6f26e629625fac60320592fc61d384691076237438d86e70dd229625f2c48b026a50b42bb4bdf94b2280452a945913ad2d765a989ab16ba269a5a9cb530cc2197c52c4bdb88fa1e0a5ebc48d09121b9437786e70c2a295251cc5c314712f4633b8a64979b19d44df4bbf8466185253dc3eb07b227224b4c42f07b2118a3f7c96907d625c2352c43f0d491a1e01d8a7a898f07dc2634047808e1fba229c4530d0d110e2248442977700fc9a64bb1834a4f4a04ec43d013903d637c80f48983084c260493d874624f241ac32b10690e7e1cf911a96ff16645bf43e5808a1252128c3e504a12ebe1f190cc8bef09fc2fb445189e2232a17ac32508a10a6e17a829a814300e40504b998d3a50da5cbc51d25112e1602091c297071354a114b818c8e454a263c09b098d1fbe15b87ee96ff13c4a244b7b8076494a5bcc043256100960fb8024829300f40a447dd82f21f725bacba5285105a6242816896e7000c0644243847a25ec4b4824312c52dae5b58a1e96e307047a74699844224ca221c4e509c60e3c221869896df28ac2488a58945b287452e84911459255e4de8491136d253e4ab8491129d2db650a862d12e52dae2488a3c96d329442488a2696cf2d9c08d8e6d030238ca5b3cf351dee060c7114b65854240025b1c7050c291e3e4ad891314d2289c4ed81210f1d2c4e019801f0dfa2c4a5b0c2a127cd2bde82d8af685db139426d844505d92d7e26291d696bb19744d14b5b89a6007c198809896af3eb47b881791e592cf6269801f16792d566668e5896a729443318a6a96a312247f58fed096a372a59ec22101312cd624490168d0b12343429068847b451411e823f13ad2ca682d89f28a8b3b1c2a2900096471c4c3988bc28ce70e6c3394b2192fe09044ed4b1f807212d48ca87a101412c6e2448fa295b3138c56c4b1989c6136c2ee41ff83fe254c104894a926324e42518930962f420c42781e6962b0194903427d84fa1892589c70104d12c4618b8313142e18d44bf4b0d93c6249c57383dd24b6272a584c70706dd2c1e4e583df13c52c1692789fa96072c0c1ea83d913552c0e4cc83e314112c06580899907b6272a580c3d507a6264a0ffc20103fe27f257ccaf71326277c1f189c895ef2bdc4ca83f113e92bde1ed83df13552bd6a33889e8bc30a2c149803f10ee124c24a80650a061a8c95e878d15fa49ec43288690e1e227c16c9083109e1e642f088ad237244da579c6a127fd2bb61d987f305292bae50489df07a627d2573c92713c60f945044ae58a32021c2d192d895bf0acc8024adb8316464a56cc03102de102c0ba4ad79df24a5499f4ad5a21e489a35ec6bd0eb9000634f82b500e20b7400090a495a74a440ed43018dce1c843a3412786fa0dfc0548359060216e4337935c81e703cc0934ad1a2062b0a567c445064e2b32556c3ad15592b361118f089597169428c8bbe95930484219881a90c7104c87c43238646218a1e7c16b079d21ae435877e889b05ac226840e958f107c92d4ac584aa4e3a196c3b5065a11fa561c43108c521f61d7841108fd1b0613a829683f704a42e181fb074e20ec46e887d0d812b0618393f695774c7404846c18ada1b0438d41c7a47602aa093c39f27e9027604e8127038d2ade387827907652ac60909388955b1bb40778b5e953b1c54140839695231a3c140869485330e5c14c90c104fe098a525c6ab0ece132485584df08da11e4273862329120e5a081c12d020526ee0ca8f52904f13c489247aba38a0b7428792588daf1eac97d454585ba406a295c52b219e0acc72a43c3878615122dac6472041166e38b858689574594712856120ed0cf62ce87330b6905fe0ee8224823705fc08d8da282bb180c93894350cd9) (q (ReplayFast.packedGroup 6 0x1234245870721be278c331899921da080601883d115ce24d408780971d822f942c3416b80b231c450489fd09c6136c4e583a30e76113c8f0832b07a20fcc408892702d6252c2ec82010af624221d1c9cb160e0cae30193ca86071cec82d93e1106a2b6206cc0d903ee1ad43598b7285ff2f942bd890481b3016405480d9148a0e9c17f8303143e1bac38d88e5107e0caa19bc6fd16450cae233846907a210bc82d89e8860729141d3848d091631c43818a4721be1b9c4f4871b220625a217fca45074e016451e84910dd2287c6388bf10e360dd4219843111b2254c4dc88a317ca1a1451782ff147d03663b880d907460e9c60a839b130a29bc48a89dd04a227cc39383d908ce20e4444907914524c5c12a825b1352198c52a42518e261234245873b21be30c43838c9881b31dc406c846720da11a41e88431085e09444e2894513620fbc39d83cb12410946054877101b2119c234842f04a21c74471889120da45b4195829723c225245f285f30b0d0a5e2dc85e9096212dc6f2425187a22ca206cc0a910761ef446e87f70e3a03640548a55091a12241288a610c5a41ac4c286b50d66270c49e8735096e2fd2128c29709664e1c12842978d8209464c283370d66000c18189c304f231349c140d99076237438e883d11221fdc3138a610c66261413a8297096e17aa054ca11015227e412884eb14320e9c1da8771143613044128033003e009c018896908ce41b44f283d107de253439d83cb01b1130650d89f914320e9c019801f004e00c4103820301b2253422a871d11ca20fc4b489e50e760f3a1dac9f9142228641d38033003e009c018877d076a081c101820901b2253448592c7089a273463e89e52206226a1daca1d086a284450c83a700b212342458469107623745c78a0d076a130438b874b0d6a3ffa260c837227220ec46e8a19141e170435e871a876b13041da44eb8152094417589f9142228641d38771143617e436f871d11ca20fc38684eb129a4b241e883eb126a2732275c0a913f2094417587710bf21b7c27184d30b6604b410b810909d51c36019801f004e00c40fb8207040603644a68109025a13ae9ac8973061a13aa36fca1913f20e9c5088a0d171e238c44886df040625345f285808dbf284424585e70d8b16e49a745f98b1227e43b88a1b091a122c2fc83eb07b227344f2870721bd17e65088a1913f21dc450d890b04124b0c494894d09d720d44da42eb80b227e45088a1d086a28643be83a709d617e4485820905d517e65088a1d09c61234019801f0916009c26d80310bf228342d4857b01b2175c50782070b8207ec808894d0e96085c66145f9874e10d4019801f004e00c45c786c511b2239406c883f2596080c4a6844d23ea2792275ca1d14320e9c02c84e30916136c1da84c1141a2e3c46c887926ca4b1c4e683d313ca11342ee894d11aa4ccc50744c187a200cc00f8027006216a449a80d907d227321dac48d0066007c24580270062162437f859b0dc61cdc4f283d70b520362128c0a90f020944054878284a3094405489f914323af426d84d30a5e12342458b230e961c044e684eb2612239441f83d31136403c26590f084a302a44fc8a1714321234244834706921b5410789cd13ca0c441e989b520d643c41199474815302a43b980a90eee094405484d30066007c01384db006214bc50c8419076a0d1c1bd8385139a2b3423f83a1121607dc10d8221129a036409086de876b02a450e8a171432139426d84c1076a26d434a8679061e0c2c4b9899b04fa2b1c50a89cd04f24c2446c88a32272187436185f8876b02a412884db09a614bc5088a17083220a43b683b50e191066269801f0836106423b8b6d8132032a3b6ca17105202a450884db09a614bc128848d09162db2260c0a9143a284450b84db09a614bc128848d09161304414876d16db0bc43a580030e1a11ec0644829891a19bc33a906914291db61da84e5091a122c26d870d0e964bfc68d470d888a2864567847f1216086c1d6871d129a23642e39139270913060548a1d142e136c269852f0e1a0944272848d091626d434a86791a3634643a580031dae1304143827d0c7217ec4158dea8983286450b848912e6154c6a2827307560dfc1c5823308fe2b344b6821b12161fcc1d9894c84a302a41828339064e0cd450b89b512e609cc12e89e5086e1dcc50e8679024f1cac96d90a905c902a650d80a91432049c19383350eda25cc41488dd22a9049e0938a1b01522864373877508921304566890b1832236488c825108fe0ed4556864084a3138c019801f004e00c410d8221129a03640b7825116862792556c48d09160e041bf85770ece1892260ca1b015228643ba8a17089211dc556890b098219844cd4aad824e134c271913e824f286c0548a190eea136c269852f091a049c50a906b0b0e088c180897322aa236488c8b730edb26d4198847513362ebc275d05b13c9049e054877509b6134c29781270602161a260c3d10066007c013803110fa105c4e68aad01b10c0619a822316e5049e30b80a90eea1902054ca1b1422138c00f84db143a1c845b689730602175c50785c10eda285450c87790dce0ce438c88d922722ffc64e93e3278226d44a6842d13ca086c09384c1015211fc1ff84ea8edb0c0450e8a11141e170450d872114321de41d586850e3a) (ReplayFast.packedGroup 6 0x148408388890f06043c0b5c4170411043e3bf866113290366119848d01b21792083c0710f06112426d84d30a5e027480783f307be2bdc1988acd020e07c44924107891a122c86f80d98e06162204ec0710152134c26d80d9021e1124297809d13b61bcc4e989dd0a421c6446d88e3111222440b5810706622b34483816d124607c611081cd812e032a0b6c2050bd505ae0b5841707fe248c0b889c882d7276c083c6611325027626d807109a6043c2978713003e30c43b18761013a0ebc38290d504b6041c2a986d9072200842c3412586fe0ec42a9410f80e21e0a07ac6e7074e2b4438d40d980e21c4c2468a6b14de277c61880d914121d841d380f507a2041c835827d138a262c1888ac32206206207ac0f5020f1c1424685e504b6190207ac71318621d84504873b13ea29ac246906b0c4a09f44e2837f062249b419d8b031ffd03663898c310e7627d4382807114d629bc24683af01b20f4486a926d0466096c4d5898b0c820f8418a906b128227149df8b0b145503660388a6b0152134c00f84db148e14bc290900f013b11d423b841108262db2038c77502d603d408383eb07b201c44ee825113e501c605480f502d6041c1f583d907de04941f680d908c2116422e83d10ee21a6c0878a7b132607c439d844f16860f2c18188d902b2251c4d788a30faa0c3404e87ef0c5a276413c807104ae18cc62240718cde01c40e6876e821f1b9c02c8713091a122c120871b11b221e40b68707021e24d4371836b0ec60a2a120c713091230c439d88c304be26520b6c6e70152122c5b5839f0e760f2c4a78241092205b44aa85b911aa28ca120c99d060626dc186897504aa418a092c713091a122c49189250e76437c61887070401041e19580f5020e1bcc0b580d9060a1c4c246848b024a0f2452289dd073609044f9873b21be113c3818a5506da0ee441d911d0c0619ca1b6c44f0e7605ac219836c87731194101836d879e2572120c42f080e295421890ed073623c4479911d107e19cc232836d046609040fb891507722612218c39b01d2042437b8915102620e41b6440780b21234244848b0e061b8c46182330ce61e4447990ec879303d408386f302d60e9c38d812501ea041c37980590e26123424588db11120f2438186e30e3e1d1a1e4c8db02d6049429f80f5020e036444488130de61dc434d874721da1c7c39183c117be19cc33189c91866102c18183cb135e251c4e9820312510f0693890af284d07c645889dc824b134c2718124820f03d4054805902d60364083832b03e22dac2038a29074e1b9c38d88d911ca446441f83c1073e1cec1e444078152325437583a70e36236446d88e52232222441f83c120f20e7c38f83c9880e0f2c4a783a384064b221cfc9e7092227b20f8c713091a122c38390df0dc61c7c3b2876103e21c1c1828033003e29144f98a55085e1bbc3a388f3107e0db448a915f262e107465e89a9232e0c244e1436d982a16c2195c7710413138c1304201925e124449b41078ee2138c26985b302d61c4c61887610e761d8c38f870501ea03641008209020e49441b6841d130a0c4c4d4420993e610bc52283050916245460a820908ca20e444490791452043c1b68587130a15dc1869265138508063898c310e3e07c61d386cc81eb02a40b5877101b21c4c5378a47074e1c7446c88e111b6239488c8859102620fc0f8862714c60cac07a89f5085e11940fb8207040608244a0895f122e11545f28a3709460e7c4ef8c310e3e1d8c100439f860a4f2c4c1823301d20ee44c58313051e26ac25d809714fd03d61d38771060a1c4c246848b0e76437c61886e50e06277c515898301ea0e7c0748941122e08742b2898b06260c344d5830313890cae3b883d1065627d4227892c86570f4c5818c6313bd07c605480590ee229bc52383a70e3a239441f88db1026236488c8713091a122c52c8491145607c44ef870721be1b8c4fa871f0ec61d9410083d107ae24d44a0810f06d60a2e1c08a86840310bc89e846502b207dc101820912be350448b41f1874e1dc4182905f135607c49e58983048203a44c5820108ca10c421789c5060627d2100c1f70412159448b41f1867e228c1d3802709b60f4423083e907a625044fa873b06060f2c4e2895f01560c344c5862d14c609e455b8257122e0b7410e8ea682d70164054816b141231c419b8b0482d727f40548a070e1603643a086e702d62804248908d13f6236c47188e51026222487281f113c60e8c331870721da26641e88ae70402457c087821312122b144a58c1502962ac4145897083e3280424889fb091a122c39d90df089e1c1c4e583c9065505ae37387410e261234245871911b6204c44481f10e76437c2278c310e06272c4fd83a1093a249c0b583c987a20f220b5c305279608cc15789990816418206cc05909c6134c246848b01b2281c0b5833714121b9c38c88db111207c486f82978e0616b20f8ca090dce278c0f890ed18c62c0a0f8c9cb0efe278a0b5c0d913fa02a45038059091a122c50084910dd227ec6388a090d4e423446d88e3111243940b5870709d6437c4f18663133243b41e88ae7126a084c087944f1212252c4b88073182a052a0b5c9fd00b212444fd8c71211a238c44888db102628244e583a302d60e840f891e113320ccc14b44eb80b231c45048a070dd2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x43c6318705013a0164038877d08860ff41d7847f167a3082100c09d0c66043a04ec201013a01c43c084d309b614bc0018c21167a0322100c305041e02740878071091a122c176820105161c145b182f10c8208cc371871f05ea1dec19d873720d219bc18b83ab18e620fc3fe884906320dd450589ad13ee21ca18cc3ab10920dd4863431794e2281c4d489f318ee0f543ad913b10e50bd6087820105161c14182820f091a122c03882ed05e21b8c38f8b630466190405484e5004e136c01883270d2a18941c8826f004243ec5338a711386245433c86a500e612c46ff420180e2043c1768305041e0274054848d091608044b18985131a25fc38282f10c821b8c17a83018cc2262a17ac71f12fe0c1439b896b05ea0c9c4bb89670a421a9217ac43b12c60c14246833b12e241a41d383d50cde4f7423142ed891a122419a877b0dfa0a8430a4201891200cc00f82631a8a0802145c09d00e21224019801f050e098c6a28778813b01c404e878084b30c3c18c89b2813b043c246809d0dfa122430a825905e201c427284d309b60cc429780030516154c34a82ed19350a2e246848b070e4ea20a5c14b14dd08064c589630cc225fa0b5c045241d043e08786b309b6043c269852e821f05ac03880a9091a122c10086ff021e1e0402c825ba51e4ea2117c6ff091a122c9d4410f80e2080427284db0eee190c0878335045d09465388a5d13c233b44c642418482292451c8960848309044a985c112a109062e385cf145d08be00191130d29080610080710ef21df419c8b72840301c40b6c4e309a6453c3be416b84023264054816d16de1b9c245816b0a3a2dac2c0871911aa238c2dc943e82d705ac102c6b516e505b60b582010d6a05b2100c07109164d3c27184db260617720b6cc99015205ac3bb8b05074e2dac3a0816d00b201c451684e30916136c10285890b0223542dc85dd0482081c10092c7089a31f4117839e848306c421a83a70066007c12d828b04a209041548309055e255c7ca82f504cd0a2e2348faf107a12c49ed42418d360acc120425b8ebe108447d42518d3609069ba88af210635c475386b300050816246848b0e9607c638b858082db081464c80a903e2288c375866f02d601c4516848b0eee05b45824205993207c451186eb1c2a01c40548a2d16de1c840f8866f0eb64b6c3ac8441137a16e44a785f30b1107c6337816b00e228b464c80a9092207c45b78721211a236445191390eb64b6c1ba89b704ae1a1451241f1815205ac0388a2d193207c43bb8b0483e31ba4337848b02db0e9c21a871b11b244e4362875e82d701c45168c990152139426d8b69013a05ac58283a7086a043c33792ff0d2a05b4248937311b2236c89c88130eb61c7c39581cd073e273c348905f133905b621a83a71446169c46c91390eb61f1c38f8691039a268c4eb831707ce4ab20b5c09d00e2136c269852f09ca043c34a832708322b3c2c4410f8c8609f431c409d8ef201c604e807102d6134c26d852f03e21e0c1808588813b1c4c0b58071040a123424581f1013a18e413e87610dc61b943c184db09a614bc18080a916ba09045288a55122228f460c852111c622440b6810f126d0906120809d00e205ac5ae8713040a123424581f10c7209f43b086e30e0e1e0c26d84d30a5e180c32e8c3d13b60fcc087893a84830274038816b16ba1c4c102848d091607c431c827d0ec21b8c38386e50f06136c269852f060229bc52c891713be180c1ad80ef021e25020f8c09d00e2190a0b5c16b013a01c438980a909a6123424584db0a5e07c41028c710e962da45b58521201e0f4c82d839e840b136c03884d30a5e02a424485d3040907c60b587130e62073404e8071015212344eb89db0922273c638820f062218e483589ae82d71c4c39881cd02d61dcc4e541cd891a122c649416b813a02a40b58c710ee62c120b5c0a900e2027426984db06921dcc29789fd13c62814582852103990276038809d048205ac3b98a0482d7027419b834900e209044f887130e6230c44ed816b07a607c2120c071013a0cdc10784d309b614bc3518205815234ec2598c0483e31bf42468489177e43c20e6c5a90ea6249c1ee900e82d7027419b820f00e229a437e848d09121dcc5038319062e261461289a8829729a433089a8820f0d3c1f88c2e81b33f4c40a409d813a01c405484e309a6136c2978783020e29ac52385210296090453786ed2612236c40983a107a20d5c3c184db09a614bc4d590f313160c0406c414ba01e2bdc104810f866207c2083c0710f06112426d84d30a5e02740548107148a290498488db1026052c0878331159a24340b583f312661a640e6416b855217ec80780f3096208241e380971cdd043e0878a408297082420b810f8cc2267a083c09d00e21e0c26d84d30a5e043c53483a10e3a236c444810708ea11dc0b584d3003e032c04c84010efe27c2083c071021e29a4054809d07421c7447190e50f060d3c08384b1096e052c6208dee829702a425b807108920cc456689130296256c10d847f065a19045568586821f01c426d84d30a5e02740548521021e081480783df165108163c184e309a611d423b82050483105c2d94205803e2e34065410f81521484038878309b6134c297801f020e11d423b810f07fe10045b6410f813a01c4054930911b6) (ReplayFast.packedGroup 6 0x23540978b19076e088c0108acf088e11fc19a8331053217d2084c10309a6122c26d8a0d142e0a5c0ba8a190dd614bc06c8bc30b02042446a8b230e6e16e450e824f13c905d63a781098216040e0818a1702121bfc3818a1b0cba284a084c103142e05d406c82ed02122f0a0c9c3ad0e3905d626984db0a5d04262ac87490206286c2718261091a122c50c87830ef2218c86f89cd10d62792081c557005a122417a84d309b644448238d2705da2f0c08481030b0e05d43b187490ef105d6244802d1f7e138c245802709b600c409a857720920e041c685e3121a254c0ff81bb036a3b7c7be80ab02ea0f14193847e8207122417a802d02123efc69382ed1786134c26d9111208e15ec0818319013a09f482590490bc6290451f86a10cee40ac19289b8821300b424482f51a4e0bb411782088207190c381864109a6136c297857b05da12345e1809d0632154c834839106fe0e2c8f382230af62f0c04e84e3091a122c01384db0062055c08483490156040c0c9817324720d5e86f8778869303245ad80c28633123424584db0ec20c641de874b159e1e0217ac4d309b614bc0168489202e12d417a432b805a12242e98d2a86331d841fa4209841208843c14317805a2cd217ac02d09123762178cbfd096a34b2176c297091200b469487130e2a1c5c2ac8ebd0ef2166c2d48c810ea6088c4988d21030e32ea168c26901523faa14bca17005a139424484db0e2a1c4c97f8a15143a19d469b40d9805a122451d8d2a805b00b406c421f861a2702109c03f043d083e1d3871b11ea4f0a0fac86527f900b6016852d04261ad40fa81a3041d0a2e0018eca83d700fc21540d981b207ac3c1425d92fe317c52f41eb81b2138c26985b303d60ce411081f483d7036410781eb040a2d720f5c1eb005a083c9df822104ba0cc404b826b89a6136c88880ca84bb1c0c2468033003e179431a8262841f138c06c8260840b0cc420b934883eb134c26d911116e507ae06c810b89c6134c2d640d981b21314016410794060f5c4f740d981b2041c3c0810b0426068c102410783d61ddc08341eb8216088419a8b72820f042c1108107024f0c145b94107821608845b9846d06620364107810b044200b4257848d091207d40839097024e07ac37e861527ce4cb43e441eb89ca136c193869506621234019801f0916099c2a78625072215dc4b282411ff237447fe8ff51062294a093d09709b6138c2ee85d70aea15e44ff81ea820f11e423684db01b20c9c198810b0836088401684e30066007c0138031020e17742eb93d90afa0a142bc862904ce4e340618117159606ba083c33103ea0c9c0858221004e136c0938135020d07d61198253271a090a093c1270662042c11080c3021607d42c292c716c239447fc88eb1ba1049e26d80d9064e11e4198810b0442009c09380ab026a07d42c2825d025a4b1c0ab8b6101d2094c1218c671896274212ecc1d146907d62d4810a824f042c11080c28217036401684af09ca138c26d803103ea0a2c3c0826b052e0c145ad8335064e11d434a921d04ba042c3a487bb0e9e002c5e18abf183630fc61391912402311a085c9431276248408589250cf210fc093429783ea2dca135c0d905161e040fa8385041e09ac1828418851707d4102426b86f6083c182847e84b717849ca41f584b6007c05c80ad00624d9447384e301b2136c01685790bae14fc257874903ea09ac14b84930516345c688926918b90a5e27184db0bae34fc6368d5509263234120428b892642b4434828b10ee4af4634428b98022f649348c1084d700fc0248bdc83eb138c26d85d70a7e12348878b7507120e141078a9503ea124c12090ad181a35446a188692579096e12d847d1841096e06c878104271ad461041a1940e0c4c4c241078156030a06cc771020e1c4c39881cd005a134c019801f01b218d413581a105160c140018c21019248f404c81f7031a08741098b3d081e16a43c7825b19210a2e0d0801f020e1c4c39881cd006600b406c863504d6134c14580031ffe3084064923d0132063459e840f04b50a2e269833520b6339c12dcb0113c6323c4e441a1820e1c4c246848b03420c14107874a8343134c00f8003184203240d0809881b3036408387130e6207349f38253048612342458ccb0e950366083848d0ee21c4c39881cd27ce094c31d906b04861dcc19d80d91fa1094e2468489224d041e3b88106821f108c9a441078e261cc4083810f012e3084182832f041e2f0c58982d0821f0aa43a7810e8403134c064830520b6339c0b689cb13c60f74493416d82da248c1eb89c882db0fa41e98924821f1dcc3898731039a00b4257874109c6134c246801f091600c486f8b2302e60e241c2820f0b5e0c1429f857f000604445b98a95044a124c0fa884b0ece177c36d86690d461a7c6ac41078e261cc40e6848d09161d2c3a88423041e0c140018305070e0dec1e884d3091a122406293ab0c2a0a9c08386a319f5041e53489db21e202a65908a50813b138c26d87630bad01c60388a09020e272a038c07113be0f9c4d5407187da30ba016c09d021e1ad4016848d0dfa1acc02c80a90916096a016c4d309b64444038810f005a05b4100801f0196138c269848d091200cc1298263052e1852129c097041100b60878071015200b4013803116c60a2c94782528517)) (q (ReplayFast.packedGroup 6 0x43c44ef40998d6a00b42448fd50066009c01086370c2e02641428071005a138c244801f09b600c41338269197a0d841ae82c708220d8c20281730d4e080c0d0867d0a8a02ac0eb87131a1a26341868a0a83af01640eb826a8133008431b807109c600cc00f803105aa02641338269197a0d84163841106c610140b981a10d4e080e010852d0d3612bc016848920963d0473b904f02364d6a0d0c0210d3612bc32381ff0a0206849bc41ff804214b402c802d09ca138c24484811a5a3cf47398f7f17862e1439f87632099068634d886d1182427c3ab877c81330084296869b0e1e12bc01684891fd6334c7f68fdf0d4e13f47f885250c32186c433886d10ca451c8b588c1109e35246a6831d2776427c3778721086a181444c913910361d74033856b094d01c60108033003e0aa4038809916a618dc09bc267026d052e15c890e826f00b4244820320160aa400f802d09122e348c4409980e2185c04c863b026e06842148021005a134c2468489091607fc8c480bd0406052c6734203805a122415c8fd4834304dc016848916c904de154802d0912007c15982af026e5074101900a826f00b42468489091633547f38cd70e95026603882a9004200cc00f80590c6e1dc43bb86b504ce02640ff81a1062604dc50041ff805a1234244848b1a1a3f7c3a582b91ffd04de01686e9047e04d61e685ef2686181204cc071005a25ec4c2898d12e21ba42f783a7086a1c6c47088e5112e20fc30282b9055e118a038c137050e0aa401684d30912007c08181fb00e24f9c09a81ff04061e0c20984750131080e016848d0912122c0a5ccf10e9504d609a82a9026e0a1c0fd81030c2e00b4272848d0912122c26d8a6902960cdc3478a710cea34dc3a5903e826b0aa408183d103fe052c154810307a207fc5348137050e07ec30b802d09ca122426d83370d1e04d453841ff855204dc143807127ce08cc13a83ab289a0aa40818021095e00b4244829515820c14588831525e227045028b3d088a45fa038c2a9020604dc244825311862d8c0ff83d100e22ad457c41ff8412080c0ff42098552052a101d0f30cc2277a0ffca6921e6276a0fdc48d0912007c36a84710c2904de08180210c6a04dc180897e8133026426c41378552185c010802d09ca122400f84db0c62094c31a847112fe0cdc347898d026b19d480d41038c62008204ec6b3062d008601086b3062e04d40fb80210a3a027435a80ca813b0274016848921b2376204ec13504820274010802d09c6134c2448103026e07ec2d981ad012e266c15986a7207d04de01684890d4e412c25a8df8813b1474010809d0d6a082204ec135004202741da8771026d0276010802d09120ce48178d0d013904de50881350982080a081c5010c8e008434d848102062404292886710da207c8b581fb143604dc50c41fb80421dc43bb82ea826f04d4010869b0e4a1b9c38c88d911b644e4444874708c21aec4fc82db0eea4f8c50e41038a3a04d40818261013b008402c84e509c6123426d809d03f609f42bd822f221e06b40ff873f026e1772130c02d091237dc25a9048849f06b49e942418bc62842107c30d140d080e50e8a1b143227e4373820e83ff00843ba87710baa16240ff82ff121a080c48441fb89a609849234135848207ec271813509b600b41279191004201642448027052e0b9c35a86a7018a08243e9909903ba1d8c3b882d517860bb415a82f11be6412c8ca85010f422e62178c2b5091200b427184db09fa12d46fc8b990f4248449428b510abe365a176c02d091239c425a90c485cf008414b824f026a07ec27184d30d6a03143e987750ee217e410e917c852f093c09a802109c6136c8c88059044509060fd84e3026a136c016824f2322008402c869b09121ad4353904f044600b42448df50c8e411c283902d09c6009c73980c522621f4c84c87a70eae4e6a0fdc6b3004104d61278021005a122409a81fb0d6641320fdc02100b200b424486b30d6a1a9c82781fb005a12246968223834609f20fdc02d091237d4323902d090200c473980c522621e7c87587df1efd04d609a8567049e07ec2c38217048107ee244802d2092159c27180310b0e37dc111821d042e054425a89f902de24ac79f894d143228447c0818103f504d6010869b005a122409a904909fa37dc25a8aa4826b093c09a802100b2007c01888e7052e063c975827d042e166a14bc297005a12243538f82853300b424486a720610a5e01684e309a62ec402c869b09121a9c825903f1e8234dc0c0827d034639dc4688df884fb138c26985b3045e4d9209ac51d026a008402c848b04821c5c2bb814f04fa08bc2c4427d891615dc0a783810e2e138c2698bb1003e00c4473866f0042016424685ad2842155c110836b0efa47842fc8aeb005a1224268424180420164269848d04821c4c3b88587043a508209ac217026a161a130c74904b31d3c5e1409d804201642468581013a443a127c02d1635087e8f08172841300b42448de3205a12d4815410984b2087c5024103805a12241788d288043040c27184d303e2136c2978109004216b2084c32b02110086081848b00422f0c37e85810b122354097876b09c6136c3c085dd076e111c1734021891612343a586cf0e6200820bacbd113822f445e689c68043040c244801f0916009c2c085890f02) (ReplayFast.packedGroup 6 0x320c3c1402b8912022c1a3802d1bc647dc57e885325ea21a401580c7019100ae01084af005a139424480ad116e3eb443e89eb099240ba013c4fd00120084257802d09120c143518a6914a2297c57e85250e1642343178bf710ca23644bf884f075616dc2548d8700d2019c056881b1b7610b422d887d1409002601080090c620024038802109c6134c2468489004e29a44d38c6313b64c2446d88130056094c30a8a6b0e06289c04c80f328a6244a04cca6b13b60f4462483f30662418449d402b8c2e00240138a6900e2269c631802b12fe09d44ed930911c21fe446c9139114617ec119860f21e2097404c87410cda22e4266809d140a04241e98c7e813b185c22b8773063a29b45e88bff0d86187204cc9db091a122c53583df06ae27c2015c6350041009e00480210c6a002430b802d09ca134c24484db0056009c04c84d309b603d419b40998d1e083a013c0090056009c1938321006307ec19b8780804f0c14004802b04a608cc37e8617005a139424484db0d26009c63183310582026401889670cee406a04cc4e50c2e136c349802d0912281c4ee89c30cee02ac81f8d3517860f4c39b89f2806309d442487f30ffa228c4729309065226bc35f86770c39009e01980270c2e0a14004802b04a608cc03889a912c607ec4c7833b075609d419b867712da11b423c89ad01561fcc1cb811d262900ae038802b060a00c428e8783064e0cc44d48963131e0eac13a873c806300ac038870f0c2e00b427284890066009c26d80d90ef21e0c3898475064e0cc43498285135226ac4b1898f216245541d582750cee416c08e88d91a66265421b881a80570024246848900561854381810a80570024010802d09ca122426d898701b24bd497f89808013185c04c809d00121a6c31d869b16ba0cbc165869b16ba0cbc010802d09ca122401384db0062095401580d925ea4bfc347910d0ec207a45e18c230e121e0c2bf832d043604e2015cb5d065e00b42718489003e00c43bc878308920814566832d022202ec10d816f16ce00aa004c02d001229a452886e90bde04d430288871dc904d6119809d00122d7404c861709c6134c31d90630b65002600481cd00421a9c0b6863700b2027404c807103ae05cc43387a12572031c0b88233005a12241698d6f051e258a063c02d091234341118e62801300b424480210a5a07340fb86a702da18dc04e809900e204d400487450e86075c0b980c710ce21948158299109e13f410141d7805a0084296805909c6134c2468489003e00c4696904f2842191c47385ad044608840c78557221e1df439d81fe818f0264010852d018e027431b813500e205b401686a7039a00243a18745091207dc0b9886710ca1e8442781d7040637e48988e768407451c038870f004212bc01684890902191c6a485ef0c0a226445088871146224446d871912062614522881f270e179c2c685bb0f2650345fb41d78132008431b809d02e1002601084af005a122468e8fff201e40fc6f6817321c621b44328e6d22d6230405680091db10736010852d02da18dc04e809902e2032a09ac02d14de29644c586e9026905c6038802d09c6134c019801f0b5a15642d98557012e26a44d1896304ce1ba419485ef06de238411e8a56813b05c404e816d80e2185c35a8209134d027604c8617005a139424484db013a05b468f903f0d4e080a0b6c987013a05c43a0809900e2185c01084af039a05b431b87710eee0a640eb80c7172e149422e845910ce21b48a3916b0cd219b418d864b113e228c45488d911fa4dcc3ad8a7082db01c40168a6914a2269c2f786e90e32236447088a3112e227c12b860512fe09e41198ac71382418c191869102d9073601684e50912136c696904f0d4e1a3c3b0877320b607341518a04813b05c43a08071047e02740cdc021095e066a11fc171013201c430b8a6914a2269c2f7863b0dd200b456389db2612238444b88f90c09083e88892f484130cbc31d41718c2e1a6c038802d091218ec4c3817125ea0cbc19289a91346263c8469465100905c634d861702e2139426d82038d1e06863a78b2282e3134c26d80f482db05b458640998ea6026207ad11101b102ae01684e50912136c97f8d3681330f440108099015618dc0d080f50d6a0a640eb817104061ad4010863704660e9c10488d911b6228c89c8889041e25ec4c5896704ae09bc1ba8453259a2632107c275113e187452c86bf0d861d1a0b8c099015603d4010863700e229544c28a6f1352180444f8c6f114a10742028889127e05c44f941d783ae083c4c241d783ae080e5008af512e1075e13c830d074e25ec9b9946504ad03d60d08021013202ac31b83d100e2075c16a8203135226644d5881501e9080e11984e309a6080c04b93d284070ccc16641d7804202ac296822f0c8e1a6c0eb875704061a0a117c02d09121404283904684070084257802d09122304101420997f22f5c38d41d78efa06860108099015618dc296869b00e200b424483390eea1a9c0eb900108ae00b42448209209e05cc436916b063e0a3c0d0420988ae0084257802d091219f418e916b040721b4529901683af0f444d6841104a1068601684891bf105ce01084af005a1224529852509fa412a055cb5d09c6134c3c182050b65026601684891faa02645ae83d10c2e18ec12a8c3d14de))) (q (q (ReplayFast.packedGroup 6 0x3e8a04bc0a90a3a025c06140a981b202a47d280fb0266495435584b51d4e05c47d1417580be166442091d50362159c04f911f25c505c68a1882f24d23ea2099c0af01b1040e38a93cc815303ec01e80d91f4a017c27e84b5090a025c09980a91dda1a74529914b24ba4e5457e886710ca21a411c828905221c3c841884f0f324b8c03b812302e2495475640a9860a12d46628cc71d6602a492a810282e70b145c641039d66331c662803d00be13f425a8fc52286180c995882b108649a408182890522420c291908724de179c1d9888c826712d415482b902e63c845298175171a01440998eac82eb49547db417385720aa47598fbd171a01447e284b52286180c4158843050e420c1714171810249ec9378169002a024c170853702be172c392859682db4b8c261855526f50596427879902734b8c03b84c31e1504de19085af0496467c98c87be826b06040b24133810200f402f84fd096a1214433886510d22114841884f01261e64843926f23ee4b8c03c8279087a04a4387829106f2208c44088ad026619ec3f585370b9615b2099cfc5113e1252096c5c325c5047640c86fa821f206442f410390ce21944229083109e12547e281e71d5903ee08180fb090e036204bc0d9012e3eaa07dc0fb01b20c147d28cad195e38e40878ea521ee2c7a087c0fb1c72040c06c8fa5012e3e74355805f096a130c9358eff0aaa0bbc2c48f9502760af42e440fb81f6040a083cafd04f212d49ca84e907522bb2081cfa3020603647d286cb1c75040e27c808501b20c147d280131f220b0c0278b2d25564edc05781771e9e020c0818cbb1e0e3ab401d80d10c223f0c083869b0d3a19647e2410780be12d424288cf15fa4e54274886704ea0ea400a82950be21edc3fa410381b23e44161804f276e3d3c27c8b2d02ee02bc95580851f4a017c25a8485007e040c34d869d020e3a9c087926925ce4882087c0131f5204262cc86590a2e4642083c03f010603641828fa500be13f425a84851e1e3acc06888310c224d0405585e70bf6223c995849510561fdc1d4884304e20a52081c03f0106013c081810681570a8405540d99f3e1a8c06c40f38b32475206ccfa514b63e9407980d9021238f471c40f3896a00e4079410ba556158c0d4927d22c904267d2925501b3036407a810881b312d428e80d901e638fc95e8003272a219470490831df21782084c4fd096a04240858cb9196e3e5c95e864727722bf443388651f6e18648a3884f0566199c971914b0dde1d0c30288991142221c3c9889111b615a429b87190bce290c0b4410b89fa12d466e41099f4612d428e803f00064e542f08ea6820f017c27e84b5090a233c9ca937110ce0a1c2fd929a8207034478040ff8d36185c80640fba1923e4207ac03d10c103ce15a928681b300e401f8e3e818f2c5c42140ab84ce17dc31d40a980b6140c01e880081333eec29240718b1201c42c340978a3a0d9c7d2409386860d143c240718e062e4a033c1a9255602142cf806680d340bc0018ed480cf002406e804d032205bc8ba81f306b204b4099920b06d2044201ad2a308124fca019c6470d3e1eaa002c0ff000a03ea018c275062a0a52016c80705c900ae30a80fd09ea46743df85510b5d009e004827f050600d2010c0410236024a00fc1ef038d002601080270c5600b42448027004214b434d800900562694199801f205640b457e8de2803f00245308031004e138c26980670b661dd45328a3f14c61b9c01589a50666008431b897d075600cc00f8097082e0b4c38d88d9227208644ac91a30c622622033c00914c200c453186e7004e00ac4d280210c6e25f4501830d137e1df418189ef07b2150a018c027001200ac4d2833314c2008431b897d075618c43b88777149a299451f83cd11ca20fc018810f127100c65018435040e4b2c2348107061a1a444df402b804218dc019801f0552040c09b402780120084013802b0c6a18bc52f89a50cbe2932015c0270012008401684e509a6122426d802b0c5207ec52f89a50cc2298c19b868f00ce00c4193820e8063009c0158009004218a44d28a5f0cc200c4531406789ca136c347802d091205d480d402b804e2d74013801f0066099c015938d00cd00ae013801f0066099c016848904863f52013c9870912008418b8027055200240168033003e01a4054802b0d46297c04c862f0c520274038402b885200aa054c021095e1a74117819b16f229a44ed8fc9157500ae1548009005a1224015809d1bc60cc43c081a10f0502768fb865b232900ae055802d0912136c815802b209501a62448021062e009c004802d09ca136c0348e71012e0264351869d2056412c190833101720b1405782010d290266010802d091200cc00f8a5f0c5e18a416840698912008418b8027001212bc0168033003e01a4432884f23ee16dc6b78d87015e378c3518a5f0c5e18a4038c2690152372a034c31709fa12240108027095e00b4272848d0066007c24584db14a6149405586a301b201a404b80712062026404e87790d1e18bc3a586292689027627184d30ee616ca04cc7830f0231c49b24071812e008419880b9058a02bc100878080d302ac016848909b639dc731802b86420cc41de82590f05009e18b8069004e032c0338477059d009e631802d091240540048027005601a61988067868e) (ReplayFast.packedGroup 6 0x146c04384fd1eb6148c09f8865183e213c3df92e303ae159c86d40098a36004c2cc91911cb213d42aa84c326d6002424d86071442006c56a40fb802609fc2f182990ade08bc12080fb047a385a07dc56f0b32145c07d91911c1e0a8e26480f3149611e42ba829c8483450c426879d1086213c25884fd048235d402f921f03f24b8c09d94871c51090628e800305e6166412091431086213c25884fd29010a666158e510ece147c35380f30a2e1d3c3a48571077e1b8a13fc4b10cde32c44338865108a213c8a1827f1c1601948da923715f639440d882978ace3f3213fccb110d21e64432884f10ce211428e80031ace09a6182820484870bcc52540518096025c028824304d2004c34e806517d20a5c72c426980a2090c34e82690026396413f85e3052f13d4323869d0aaa130c9b5849b03e217ec303860d00361efc2d687410cca177c43688cf1aea489c3a48a2084ff13d434e851d24624dac2fd91ef055e09fc1b38d6114e6381a13fce2114e635aa134ce4b09ea48c46b38a731c39090e27e8e7709ea155426192311aee38ac25a805f03f21e54427820fa8964b8a028c4b100a214cc1348e5280a312c428e805104aa3c847054051896213f472986032286210c4268d77109e1e7402f932b25c607e409d856722de38aa025c04b00a104de32281a92556158c8b28c1305524852025c20f0026025c0258137048609fa142c065096a46d479f8e4d1f010a0e6fb8ded1b52096c128427fa4aa025c6ec8065096a46d480c424389f202140f4864f0a2e16648c88651221e491c3a089ff2872191492a82850296400435186691eca43a4457420f812e012c09b82430026012c09b820f24aa376407a803d050602bc770827f1d1d0a0e796902f04ff04fc2f18f5a848749541218dd884b7178c9798f370a51090e95580f504860b148004243859602bc763420f89f202140f4864f0a2e16648c88651221e191492a820f050a166427c85af02ee0e746cb82510d4609fa107c0f5050a400209bc2430097012c13484b1009601948da80131fb612c427c8085041d012e2588013026e0a0c0258603045e456412d8ddf0962012c3019159228621343ce805f03f23ca212dc69b04b50a0e258866f052e3f6c2f189eb10ce21944348845109e1e641418305040a02bc6bf42838a3a0a0a14bc4f9010a004c28e8283050b1aac084428380063ad209bc4b10ab206a4955839d212e3ad402586030ade08bc8ac869b1daa4cb4997813684b713e40428108841f166428b92ef10ca4ff434d8108826f13e42d79301002604dc28e8b728133158c04c412781b2191c27e869d0962294c43688c1280e3c8401f878d020d01460939255012e014412d82430d3a083c6ec427d8ab20262121d2551fa9014604b825b048609f402892550a3a09441b38d8681334aac15481a90c8e1a7427c84fd090a4aca028c09704b6090c34e84fd055e0a0c02884f70aaa128425785fb01310a0e04b825b048609f46ec427f855e13e4a1c92471bda1d041aa8461106509f634e851d01ea233c539886704d60d9c13e92551d1d09f68a386470ab222d4a38858b02d209c60418e9484d709ac137d2551e5909ae34e88cf10ce451c3238559255622d4a3882a90b1649740b485fb010645947b842438a3a49541218fdf1b96191c34e84fd090a4af453988651e2a15641ce88b51fde50247ac4261a4aa40c2093c4fd012e12c4093808100ca46d4130869d0c8e03645298f2124f6219c436886505c20b7c8a3882d02d22304841884f280e2ea49cf8afb0a6e15b443f887b11061ffc41086c70e4a1cbc411866905520afc955845f1e220d440c383f684c30984134c56f047a08ba130c4b100ca46d47fe839d1e3a374c0a2c04900ca12c490b813f0f2e1e549959351108a163c9864127896214741308f21024e09546bf41278962294c434879910ca213c43388451e421a7427e851d00be00fc8fb92e3242e487c03c936f26e2186c0a285310bfe151c43a87f9024e0a52130c4b11fba012c301915904c237848a1884d0f3a12c402f92171e5509861ce90971ddd093e27c824e84bb4a545d4425ba4aa406a12cc279113a232430e425586ce000a129c4f9010a166428c81d684a349546f142439fe20d9c75d424197aa292a11fc6a3189d083e10788ce847b1a7403284fd0962450c8da88432106213c9379087273e16dc57d81b904f2419c95b8802845f13f42588f508233004408c422385e6040a10dc70f0e22129210cc51726024642107c4b500ca46d401e808109fa121443288692106213c0498799210e4e7c9c091f725c64bec38782790522208c45688830ada1b2429b82470c39082609f8b1c840f3be416e85d0840b12c402f803f1eb647dc03c8f8b0929041e0328a530d3a219493d9083020e49ba101c03f0d46096a100c1811e9d07fe28b808f23b61e7a004c00915c907ee004833c8263002409841f3801245da0f7c0090e6507a600492ba83cf002484941d7801213b20e6c6a3282106463508190834322ec8f640d98a0603620cdd42117061d2488785ae83230b7493d4171a2522dd2099cb8122e103ee25884fd2286180c025882f0d364dc206ccef9252a2bca04bc0971b6902a68e58494812f3e9406c80fb0152025c09986ab00be12d40b882bb013a40a48fe4171815238ea099ce3b0776)) (q (ReplayFast.packedGroup 6 0x214c432800915f6294c2b380ff165a05dc6c880d102c60d043e881b317521eb43e691d10b2616543d788530b6e1c3c841886514a621140248495239e17f413b80a881ff37ac079900681b7025c05c925501b2147413e8137012e036406d821701fe4b4c80341078d3a452a07fc03b00ca13f40e091ed15c21ebc841828710a621942db80ff119d036e032813701a2020c06c84fd0a3a121410b803b01b607d468592f51a0e40c42929395020e219c00a8235047249720fac0db042e0364093900881b7085c09b80d1012e068c06c842909f213f40fa93b91ffe05d40c080db0453345c0df41f5842e04dc04b81a301b210a427c808504524004337803b01a207d406f8fe3199e1d32114c66f026e085c01d80d101b213f47ff81750302036c8178fe301bf037c117421781b2375209bc097026e036402580b9041b02b47454137812e02e403280970346036427c804b090a364c09b8f33024e191c5298f2d2442219c2ed8f31228e0aa4952917c826f0364025826f01b2012c6c984fd03ea05d479840d9a4aa13f4351852510ca420c06c8097041a29cc10b86a301b2025c1068a73026d085e04b8305009614745d482c71e45083627e86a30a4a219484180d90d46025c02582cf012e2ea4182851d04d1072e042946f23c9036692a84fd0d461494434879903ee012c0e580d900be02b410b803b00f23d9474a805f0419085e17a8ef6841b06442f041cb83ee012c06c816905ea3c8a0b4c0f502d1036606c8dd8837f44a40cd41698076017c068808309fa121495e86a310ce21944348afd002a213c3cc92e300ee048c2f882770106121483287b910fe22b430e864702d243ac2c9856c834f1ee4456861c834303d46c340df80ca020c24291431086420c427878524de421c2db822b045206fc06f413780963bc2088d26f210e16dc57d843d04f204a40e592b70fad042e04184fd090a450c11788432106213c3f5926f210e16dc32481bf04f2037e83388070c3903763d6885110ce1e6c9fe40db80ca068204ccf1f0097022c04c84af01b6012ca238099095e12c425a808b01b6012c04b84fd09f2069c95582c322ce0e7414140db835213e40268c170ab2054447385830226036a04cd203013100d68d380dd0b3e06a427c804d042e04442d98035243902660d484f90116026412d810b026e037a085c13701320b1414b80970bc627ac43787e51ec213e40d38fff02fa06d410690010276042a04cc25f013204dc21480b9200233942554099826e02b405c8ec304be026409b84290172049c17f926903ea4dbc64b8f770a7e44a408a92d506ca1efa17fc099024e097c09b8429017213e408a8c170ab20d9468b903b25aa44a43df41f5807e017c2429269266a488424a90830caa07d212fc0ad03ab4aac27c811522c6107c17840df873a401a04cc1d5002604dc95581a909f2013404282c505fe158c8b28301015e2fcc6d28083013237ac28d81fb052e097c06f8612860306a427c808b0a3a096c06442ff835213e4045825b1bc50b160d484f9011614745b9825b965a00220eac0b91baa04de90192ab055206a409b86a3257a219c8a381d50ac645942fd841483ab13e404582ff0012069c28e8305012e13f418081d51eca0b1412d839d20310bfe09b92bd10ce451c35180f50602075495582a9015a0c0c17f8ec6862703cc77043039d7645942fd866d0e82458a180c13700be075418284fd0a3a026c06486a3257a49ec4329083109e49bc97181b10ace337c17f809b1eca151499a8fcd20310bfe0a8810a84a719140f4413783aa13e427e82ff06021a8c2928303034e219c8a38097060a13f428e80c91bae37646d1825b026e094c6ef430385fe0a5c180c0ad1b010bfe0ea808509fa0194351927b0a4a0b744338865228e420c17f8097236a2ea47b28f6b1eda04dc5c842ff89fa1a8c2928865109e2bec2b3908324de06c4032927b05ba075417f8da323da377a17fcba71f9a37e20eac0e903aa0c1428e8b7303ee0bd601f805f09fa1a8c95e939508564dc4432886905261bd4427879925c623b49934297811600220eac56f060a06a427c851d16e637140d380d90b3e03740ea91a681b3123c182851d04d2368c03280d90d4637849fe88652106213c93791ed15f606c414b8dde85e3305c66f915b00190bb63b3901885d720bc9348de885cf39ec93b42e59b06000c6f1427f8a3a09f680080031d8509ae6c3856f1afd09a66c080031bb109767688f211d6d02ae92a804f012e09a416192ab276e02ac12e827f20350976258826b1bc21a74529825d059d09ae09381451e5502ae16192ab015e02ac7718d8717723a3a055c0af009e0b0c9558d8100be3a24539813f26561a6c0554269812e1474128c0c904d214740018c2d04a20984539826a84d3147400186a304d24ee4a23827d01063d9213ec4fd073a09f481f905104b63e0a171c6af20e90b6e2588e5885a314740018e58859f3bc45398da2858f000c74442c5a016000c76242c18b4a475215fc69d024e29cc71142999c66049c6b2427f8d3a09a66ec8a731e45078e7968a731bc502ae2fd80aa81f7147413480028013025c025805101f6002402581e284831b4c2ab934e847b489c8f24009812e004c0048e5909ea130c918936b0c0e18346b484f50aaa126c01b801b047a178c72f423d896a) (q (ReplayFast.packedGroup 6 0x4c04b85b90a4e178c34d810f098613d42aa849b00324dac303860d24d607c417785890b021efc00b813b11aa15cc108815708ae0a943c0900d0d1604ce34492d6821f010c04787a323361e9c2ef80971a92367c17785891be204ec02380112281035e0158097098e010c04787a110ce1e8c3cc879f109e00ac0098097006e13f406b941113d61a6c087805f24fe4d9c97180770c2e159c09d813306260bcc17684de826714740ba836722de3d02087c043011e1e8443389eb16f2361c5fe8df7048637e2015c02b021e00da08ec35503160012087c4c3021d00ae01b802b023a0c14025813323120194021807f09fa12140479411161e47f43cf8b1705220a24841884f0126421c93785b7087a048438793c48267010c27e82bb25722de48ab94110f3e37e434d9083109e07fc9378afb0b8637da08ec4af01ae043e18284290265035e25a8dd88057052c015409d80be13f49b585550986183430381f10f7e1f8c0bb91730f3e05943d1402b806e043c0b7817100be1a6c021830509fa11f45ed933d1d7a4cbc3a0874900563194630909d1db205d495c8b79013a47f426487a70f3e1e8c423861704ea0a1c77085df109e1e64a0d92e300ee17ec30a85670ad204ec33585ed0b0a192c30e853f0ab222944518e8f111623641aa811c80574dac2aa84c30c0e00ac06b858882eb2de477141718d36010c6c3855524d628c426192b91af235ec3d1811b01a2466c99e85891b0a04ec86b416f80864a2a087c4b5006e043c0a5c0b3006d043e25783050852361c5ec84f526d6155407fc60701fe066a01bc037021e052c0258e490962012c28e8003045e426c707869b047e49a44178e688297052c01b810f0a3a000c75b91af17dd052e01b84b11199043e0b7814b021d05be2b7803682c7012c706414389fa050a0a5c4fd006e050e258804500a104de2dd87ea818b28c408d40838096396201bc0370106031413f8137028505160a888aa828703d46e5413791de376201bc083006e012c28e80cb19c6130c099c55526d6181c30681f10f7e1f8c07fc21d0b1100de26184f50aaa126c01b936b0c0e18342fd9363056a1a8c07a80fe8133077426490cb1f9a026423d846f0aea2a7207ac4fd096a00e40284083809603d40418d6e81eb002493580ab1462012c07a8d68821f012c72340c58a3a012c04d80c481ff1e9c0f885df0cda1d045f6936081eb03d40258d671c3a38b425a816881331a9c04c40ab80963952054c2af1116208c1a98601051a001a04cc8c709ce2ae2041c04b1c9603d47314069809635a2028c2b50399012e0258051009e0b0c9db8bcf01050146054804b979e050c03480510096147404c80ad000630b40f180968133014428e809902860b940558083032e013c4b782a900d213e42cf8ed7253e041a055c06900a2026409b8097015a097476b40698286014404c851d05ca01a45b9900080d3147404c805100be19bc0418ba5032e167c27c804b09fa02b41068c5d18b2316c768803b0b5e16cc29f86ff0a961d0498681e71096210c4268069109e1e745d88b7526ce4b8c03c8fff0bda44a42b482751d6e18740a583550c060fec45188a90c962364087885a80a3050c0a2851d00a202ac1288096815713e40418197028602642cf84fd03ee02b409980fe80a3050c0a2808b015602b40284145810613e40a1859f010a14740a2851b0006075c3278163028a02b404b851d0006050c3518a731bb1058e041804b19022dd20a2c143013214740648083032e07dc07f84f90b3e13f4099c5af0a7e1a8c9858ec681ff012c74782f51af102ae04c8083032e167c27c91a50d4613f4055826b03d63aea04cc09b0a3a058c064804f028603fc0998dd503ee020c0cb804f12de0aa427c859f028a16bc2d9853f0e82041c818930d24d202620a2c4fd02ea40040418ba5032e167c27c82290b5e49a47d9413380ca020c0cb859f09fa1a8c93d852505ae219c4329147108a420c427809f0b6e06c4387816f019a05146ec8beb0092124c24a853f0a8204ca07fc09b0a3a020c0b180c903ee050c0258f2301fe068463d81708343012c17a8d908133020c0ac809904c1058e04181970b3e13e42d9875305964e8c90e40998132210c986414589fa0194351852510ca420c04f884f15f604a42db88690f32219c93d82d705b2121407a80da8287020c0cb91a081ff019478f81911e55036e38780810076486c0498015028617c483840d982960acc6e440ab8ade068204cd083109e0442041c04b010a13e406c80830156036c04b8013013202bc7428c511af600ec09f8a731eb61a6c34e85e31d46196475040db817202b474b40ab81b6026405c80ab013202e404b80ff0106012c3378ef1028a495427e8175050903fe0418da281b70264054c08b0172002204cc0d91ec2020e06d80a9013204dc11980ff0106012c0578e8881ff036c054805f009613f45d48e4d236a420c4328a531e5605d479440998152036c06c813704660264041c05f010612140688a7303f200ec34e87970f2a005442791f704ee17c40d340a981fe02a40578d8081ff058c06d80ff03ee02aa07fc16301b2036c07f87cf015207dc009851d17e637a417285610395058e06d813783ee0a5a07fc0d90096364a054c0db03ee036427c804b011601945d481b3236a1eb43d790830f9a) (ReplayFast.packedGroup 6 0x40641608f64802b00540258013006e00b48ca807909b100560048013006e00b48b99195096a017c01c807702760af41548177012e05ec00a80531b7a518c7bc407981663b1a034c013232a00e402f84b500fe002411984fd090a21944349083109e024c3cc821b25c900b600980370072017c25a807f001208cc27e848501ea01a40938bef005a197c1f28843108a043a034c03700261b2c47580f51d850146132863e806f376400984fd0962011401b86cb00f201a434e80511bd501a600986cb00ca12c4034802c80f3004c01b86cb096219bc5f7802d0d3601e432f82eb07c901e60a18012805b004c02284b109fa4ff49e788652106213c843926f0b6e10f413c825700a200b2034c1911ba900de00984b109fa002c022851d00a20b92013c0270c49005624b80968027002471e80370026005402582db14a62194841926f175206c414c91a7057e01a2011c7490b59004e03c81630156020c009801503ee0024119804b0a3a12c412a80031d06008c2f1809d13d502ae2dc8013002a012c27e80db1c223864258869d14a6219c4328869108a213c3cc80dd0096004c70c869d015503766b0803f26de4b8c90f93710dea4ad206dc083002a07dc28e8255006f012c730801380f2012c16d8013006e012c00a8065236a397a01bc04b1cb2004c01b869b002a012c6b4883113d6397a04ec86710ca21a4422884f0f3203ea01bc09d002613f429286ab106200da06ad1a7153e492a01bc305002a012c6ba85e309fa1494432884f10d21e6443388450cde00540048233009608146b4401380960b6c01b809d02c6005400480d503ee004c34d829b04322104821847924990356179804b1ad22bf430b82e28157012c00a8a731ac1027602582d11c19008e1b38d76802b005401180d5012e012c9408e5e802b01a402f84b50012025c119804b09fa121404e8081002a49a400b881f01b621944349083109e1e64843926f23da16dc13c81b10386071471791a701564baa06dc069096a002402588cf0caa38f45db8e58813b012c04e8e0c8157033406d8e1e813b008c0598096802f005c99b88652106213c93785cb15f5005e2df85bb002d008e05580d50cde008c04e80690962080a011c079009614740118c531c1d008e03484b509fa4af4432884f25c6159c434879910ce211403c804b01ba01e404b80d50012012c28e8003053630ec61b80df1c4605440298115033e1564473835f05ce008c17b40df8a3a000c06a851b00d24af4434879910da45ac351805f096a01e404b804b007605a403b8e330276074c3ef818f044a008c22b91fb09b2203206ac04b1cc2025c004804b0a3a035405980df095e12d474f90c481bf294c434879910ca219c4228009009638f403480df024e396206fc84f09fa4b8c2b3804b01bb037c70840d58096035411f807900960b6c06e80ed1c1e049c73140ed809613f429280dd10ce2194434805f108a213c3cc8191094e38442b380dfa6de487c29f935481bb012c6b08ad71ad5035628e8003013b012c72c80799c7a002201bc84101e606c42b38017997e49ba00ac4fd0f5a214443392628013012c00480171c8d002600a8037002e002404e80dd03ee0c140a580790096035206ec0dd002a005c004803700964a0473040dd8272005404e8037002e0024041803d00be12d406e84c300ee04ec2cd86b508fa1e043b1810681bb12d43ca8799162e458206ac0b32502386200ac017001207dc04e813901fe005406a4079802a00f425a909b1086420c427926f0222042c0af80de802b020401e805f096a13f42429269092a0054841884f012604b4843926f26ce4b8c65881c503861c3c13c85cb10ce21a440f87990cf601e412b829123bd005625a803d24d212549b786f50102017c242879510ca487c03c8cb1052208e406e8015023e03b429a87c2820f130c182842900ee01e409d82870b12490c8ff40ff802e012c0838e75006e012c00b8305001210a427a8c4726d6155426180fe82cb08740cd4107820e04e401b86b5002e002404e803d006e11f499e8bdb265e1d040b2805f096a012c27e93510a4604ec4329083109e05b40b74165813a00f402f84b509fa04b43ca8077027605942aa8b2a82cb027425a803d00be13f4096879500f20a2403b813b006e005c004847d009630e461a8e6d057205bc3d7885302ca0d3c1aa81151c4505be93791ed036244d47194165850e04b4457936725c6185c2b385690b86153c2c2926f0bf6185429f87ad0cd617b4325861d114a228c44588d910322172096d083109e04b49374107802e002409c809d007a12d401b86b508fa2f6c3a0869d020e0aa4346414b896a3c8209cc037002e002402580b31c1903560258e5e813b01a400bc0370d96005c06a8037060a10a404e8dc4821f213c04993670e1e0282084c60701af06943aa409d896a00e404e40d5802e3f52015c7110959005e15d802b006e012c28e80d7002e026c0614017898613d42aa849b0032006c9b586070c1a17ec9358043011e1e8443387a70bbe004c04b84fd002e27ac0f887bf0b5a1d04084810f047a362428d80d50cd504263d187990f3e213c02f8138802f130c2aa936b0bf649ac25a8017021e1aac26184f50aaa126c00c80130212377a087c6b5021d005e26185550086023c9b585fb24d61e8443387a505d2))))) (q (q (q (ReplayFast.packedGroup 6 0x21948419027266a3db203bc05d060a1474610406f80ba027c037887726de14fc873816280df016c281803f096e01bc03b409f80ba1474182809e824b0c1428e869b0019029e0048ddb014e147402e830516e612dc01f85010d4210ac29f851d060a000c55492d50b16167c241827125c1029e0048ddb0a02147402e8aa9060a1a8400480031c260ad4053410d84f6071a037c03f096e140c086931100de2194183864c821b0c2c18a86d72245025e257812480bb057c02e80af03fd01760e2810d03fe01c404b81e90586002402e8fd683d3016c25b91b500124aac0f4804f276e07e47268f8683f3016c25b91b500123d120f4c05b096e46d401f81e919b639343cb8845092614fc4ff805d1ebd07a602d84b7236a017478d409783fe02e404b410d838a10a403881ff0b3204341ce81e90a2e464415141e9801202e427c84b7012e3d1c02e8e4d1fee07e47c441a189f2068c8be90e70dfe1664042851703d246440d0410d8c8e1a7428084b714a621b4460940710ca420c790805b00de084c3c6927b226e04841d482e105be422202ec503096e180c84d810d108642b4841886900b907fe03884b70016058a038c07102bd07ee0d288ca83f3065c596407180e2043a01bc2bd006d01c60388131a4aa042a081c03d00763c52038c10b085204c40b180710aaa13d4179851b010e0024355936b1c7a040c2fd86070c1a1efc96b864521ba46543d385df0ce107d62aa84f5248a4a64510407182161474098842900e2030a0f9c17b22e504c608581f5026238f4004936b0bf643740f941f59cc210a428084f50c8e1a742aa936b098617ec303860d03e21efc2d687410cca22bc4278e5b096a083a0f9c7a9232907ae0258696829f158c643413d8986467424c413180124082038c6af08fa3af426187810ed21d84098860700e2053c950905d0c464032098c6af08fa1e043b0876909863af409e8639029e188409841e7a37e45246b841e38d4e05d20e9c69f040d04de09b8e668003000405441cd8216405a0e5c355031603da0e2c0091d91070e15a808f00031e9c000879e837f2a448bd41a78e824dd20d0d46d0fc106460b68a7482eb0034018415f8012400a083c107200904de0048e64800345ac4609083000102a615a9284801b02a40068174825b3ab476c817d1d35049e2c881c1024d02a60af800d202d028e9a9879f25b901be01f80a2801b0034037809f8012000c764406f984201840068b73034602a4027896f09f2021427f80030552002404086a3090601bc04f85b5256614fc09b810e81532dcc0068c2100064cf409681a300121a8c054819109963f5a0c8c4af096e09041b78dcd1bde36645788daa8153068c00484f90d464abc29f80a91b9a04de43b936e81530abc30180a8825b13e4a2182f0801b00345b940ab8c8e0f02054c4f90b3e27fc2d9853f0e82517c938400d851630840d1800300c200346ee84f9009e0214054809f00df0e241c3806f03e502a602d82fd204a1a7c323812305ba4e742de8ba0813f02ac0df400d8e5230840d184f902be01846048c0503361b742f686d11b9e300c603933d201e0acc28684831bf6019400684af2136212c42185df0fe2420c42791bf211e027c57d85b705ae0b640e185cb0ad2187437888a5115a192c054400d9b9e180c99e900f026e17d40068287054e366c1c883550aee001c096858082eb057c08540798b1201e42c341238906048c8e2417182f248320b7c48302464a0a0b6c78308921de203cc53900f105a601c8dd8801f05a4007415fa4aa057a0b4c8f70b9a35c20b1c0091cb5057e06584c309ea15549b5858903e21604303821d11aa1b840cd414b827e1f720a1c17d0fd904e60c38a76826f0e040aa8a86826315342c44083805e020a030d0230012407a000c2b50d3e191c16e850f1236000484a88f71df235c49dd868104ea4e1c030844123bd04b63f8853f109649c2095c53f093d049e6b881238f6a037208fc045056a50ec9b141138a1e495a088c18322e5043e0048dda8217002480a4107801240aa07fc12b232903ee2418214806300c480140f58ae214648b440838036020a011c59d004503ce3578d3c801f020400740ed8e1e2e0206fc3a515910376040834c81b70ea49fd40ab87260e3c17c8102813b025c7e340838a7601e6098857680ef46548fe94110f3e0c3c126406983764ef2025c1bb16e100de0208eea80630024802402d895e4a3200bc041030a47a4914401588462a6a009c19f02a2015c27a85630226460c6ca919f03f62e1a004c0091c7a004c0258037005a01e48ca8b55006e12d400980f500f2465415e801500d213f4292869b007245cc291878b012e020c0048473002e1e54841908705aa0a84a224017806e12d400980f500f2465415e801500d213f4292869b007245cc291878b012e020c32b82a900be01fc0048233090a463c03b828707520cec16a90870f5a1ebc40f8853002e4d9c01885e711221fea041d33d1ffd01e6009803701ea00e402f84b500fe002411984fd090a1e7c3d187a1109e1e6443392e326ce463c03b8a530a460ea413a8123052a1fcc45188790c3a1b2432481370ad900560098037005a12d403f804b09fa12148b99195002a1e5c3ca8799109e21a4971852514a6148c2b38657103e16ec26c808300f2025a041c17b2036) (ReplayFast.packedGroup 6 0x47425f84f1034a0104074809b0002191c05f811d14623a7c2aa811b1b4a072c48f82bb0bf6234c46b8de90d362d7a0ecc0211bc106960d280bf046506966ea81d9091e019c02080e9013600040d241d9891e019c6f041a583d209520a9c291004a0b02010c0671506019c0ec81a5174e054c27a855503f60b1415e825900421e9c2ef84f50aaa491c3a084c326d6126c2fd801904a619aa010c021232a097a0d2c1e300ce1554261936b0c0e18340a981d903e2096418280fd0f7e1f8c0d282c50482028c030425980ce28c40ec424b83321f8a0ecc0671506076210cc17b23a5076604d842502a7019c92a8076829b22948c387eb0e4a222a033c6a700cd03c6850814d1231024e0a68153245e0a748dd4067862e024c0ec80670432067c08a8559068e092c078406782ea019c17381d884a3490400541d980ce06f604d842482d7067c2ac845080cf019c0b580bb1cb2024c033816b0a2602ec35484c50a5e135c6b4803f02a2396c2598f17108606f4249416b83b205ac03b41d983c6019c05c807680cf0c5c03341b78ab22dfa033c1cd00ce06dc0b5c39d0125019e0db806702d602f41144067836e0c6404981d902d602f4030809b017a0b140338143a2161eb405e804d007e15640d492ab05520b0c0988603028609020ecc09303b205ae0b581e283b301340b941bf8966142401f913724f22b843d785fb050e214c149863c836f0c5c03b41a1a5d2336a049c093062e0732049c3170125028600584b31e49024e13483170632068404981b703a2145c050822a81e3145c42087670d4e13240ec81be814312cc03588cd04fa09e405085990f42211497792df26da1e540788bba836f0c640d081b70456462c0358250836f438400541a1862e024c18c81b700ee096415f81a084b312cc28b803f0b32439c97790be836f08ac2dc866f045212cc284803f027e336c94e87970f2a06dc4229083109e125424990871342109c2fe82588527185c213421b89e644420b5c4c5061d024e18b80928253144c358800b095e4da2049c26906320c6c183832080d700fc9b187a30f321e7c4279083056a016c040850902d649bc4d082d905ae04a401f84830126213c15a84b323e601ac90493050436321414991c886430c7c19081d104090c86108805b15a6027218fc4b3001600c218dc31706360c1e18281e281db12cc284803f0906016c04089ff00de14fc3a084931096210c42685df2106213c049879d211e109c4d092fb05ae0c1c2b4866901da19b218dc31704560c5c134831900ee00c403084b3007e082405c8228863308cc18bc5130d590c565699018862703440bc933a8403061c100430f89e644aa185d08720950c0e26c919486034d4c8f542ff89064882044c0890b3e075a17cc4f11a710bc616293b9038906e67a682f11ff9053e167919480c71a7c32382dd0a1e118415981d30d764ef44058809037606e48a39083110a19a48459095029e23dc2fe806327c622cc30f42f7852a01140f4400f910a003a17acbd31ef10bc6021901085df452484742ed85ba401a08ec11d0082365a0b0c60324e20ae40b0400d8d3600320a7c6472551003e287800e801b0c14006410389ea053a07ac03f0205020e2d080f4805300a404142eba19e4652172c78108d61e0a165d1c5046507a60fc81e90596070a08ecde317ee2fec0e141198362469c0254001a6c61e9c3cf88c12106143c47b800f1ae21d5c172800080870adc56d87a70f461fc48cd811d123a0464021400595b6484c00242e783a207320e5cdc717ce2f8c0e140438086072a09cc197058a04e427c836f0e021c1ca1942e583624eca171c6b722990b866dd88ff1f2d02ae34f80aa85b70b7472a4009801230a2168c00915bd0b3e00493e88597002460142c780123012162c009201d0b060048e80857f002469d429980123f3a14bc00919f50a560048d7285230024721428d801238da145c0091ab90a2600485e8850b002425c4283801212f213fc009207109f60048d1484f300246894277801239fa13ac0091be909c6004904684df00247e0426b80123cf2134c0091e4d09960048f4884c300247a5425f8012366a12ec0091c4d096e004904e84ab0024701425180123ec2126c00919fd090e0048f7e848300247b4423f80123e3211ec0091eb908e60048dac846b00247ba423380123772117c00919f108ae004901c845300247d3422580123b2a10bc009204908560048cfc8427002482a42118012414a107c0091e8508360048ff2840f002473c4205801240ca101c0091a7d07fe0048dbe83f300246f341e98012301a0e2c0091fd9058e0048ff882bf00246e7413180123f62092c0091e31043e0048e4e821700247fd40f7801239ca053c0091885029601f91c50f5a2114091858b24c1027e28787ad117a029484f81b10eae46b203bc0091cb9011e0d99222800b0d54022800501ee1244008804680df13e42cf806e80e309e43f3406f832e16ca02ec55728d50026004810e8003303c6c48c0b00023672007d083001d002603780091cb60174098406f80ba01c400482b50072023c03787a70bbe130c02e80710d464dac2fd86070c1a19b43a084f50aaa07c42d68cf50f7d01be085805d821e147402e830516e6017404f887726de14fc28e8305014e01bc092807713fe078c28184b70a4a)) (q (ReplayFast.packedGroup 6 0x4cd43d687cd0b22070401c81830602059c1f183db07aa2af45559101155d033e05f80468153033c00d801701521e7c8418113266a011c05f8fa8819f006c00b80a90f3e420c99a91c5200d02a602380a9017e32d406780071e01033e0f9801a8187002c25789d48153027c02380a9149e194c00d803900b6005c003864711d23cc417f8f2c8153006c045899080a7001c78f404780c2006c02393350f5a1e84029814e808f011c1204053800e09a402382410ab2018400d808b01364cd43d687a125ba0b1445f80c2808f018400d809b0152011c2ac811901e21a5c02987ad0f42053a054c00704d2023e0c7859f249604548b191750812224a023c00704d1006e1198ddb0036011c6458df7002e191c0328485137648846d44047802e191c00d8065090a001c6ce8d97008e36340038a312442362a023c065000e48a43d687a12572293c6c7401b800e364400d8db5008a48944dd8da28037005c02280bf00ca23a46ea40178042006c80d8021042e008481381d90042005c4dd8047011e03fc0e08f6c811f0ad48044047937602fc7b692351f5500b605f8118805708c403c401b83b20084935801b000e09847a69335149e1eb478e87a12571006e003809b003600ac1308f4d09de28c452785550b3e3c3c78e85af221606643d68f390f420adc97c402b8aba015482080f0803708fc6458efc802f001c795401580423f2a003c021000e005c7d5801b01520054527802b002e001c016922b1f4900b600b80071f45006e015804100b623a400b80071f3e005c0038fa5002a1adc0158017000e0104040922b098a45340168f971f3642cc00d855520fe0af48cf8f4f03323e52016c02b2456005404082bb002e001c0208fa3003713bc2aa936b0bf6006a015c017000e36d200dc647011e1e9c3cf85df048e41643354017819e005c0328dda802f033c016802b002a006c527801715a6404415b8dd0802f005c6ef401b8056006c2cf824a8037006c2878047019e00b45698dae819f00b400d80a9060a00ac07e801509de016c25f8555123e07c435b860d0c0e4da43df919f0b5a1d0406781990a1e011c5698f6a819f005425f891f0bf6191c0ed8ad30f4e4044062c5df0cfd00b600a802b09de02a425f8aee803700ac00a801b003314442cc9191097e006200dc02b030a008400d90571bfe14340dd91d28037008400a84ef030a0104074850900ca489425f8555149e356c00d8ad324463e3c70281b1027e42ec0cc81b8805700ac6ec80c5015200ac0328315002a1adc016813f00ca14240c280410a22475c26a81db23a61e7c3d181b1109e1e642ec80750ace0a1c8d940c580564052054c007013f022c033c09b018100ae033802b2006019c015806515a6401c00a806b8a2234ba033c06700ca462c569801509e2002c2578aef1bbd019e0ed879f2106019c6ed910b203d019e00584af05c60052015c0c505b20b5c2478067013e340c0ed87a3215a1e7c42790830906061400a804101020ad4054850900ca2c54937939f0362033c2498c9f252e12bc2fe85ff00d61c3c015406b856a213c0c2804100d6034c8138511229a16642ec869b0ace12b412b80d70299033e05482b5162a123c033809f204e02a4067801481af19243258eda819f14fc9878cc90e8212bc248914d0d36047a062c1db0f3e420c84380a9891e019c810809f83b61e7c8418ef9008233dc67981c280d7466c3c480f9045a05043f44047830a01040234015837a001e054809f0c8e01040d2805b11d210a403587a70bbe001c15e84c309ea4dac2aa85fb0c0e18340f88fe10cd5001e003809f034a010402d88e9015200540188487059d0056054809f034a0314020805b11d207dc00a8467107620dc42b809f034a143c054806b0f3e420c89182df226e1e8c8cd87990082016c474848f000e07dc0408031045e085406f80d7090e486c03a80cf02620a142428236802b001c162809f0a1e0694054806b0f3e420c89b81b10f46466c3cc87a70bbe191c020805b11d2130c0748081006211f47c287410cd617ec8ff8287054a01d409d8487220e162400a8131171214fc4cb80eb0475035e85b9313236d02a605481a5000e074404f805b008223a418f82048153001c0e6409f800e072a035c041018a0232021c48301b90076143801c800f008426281a500b6022c04d80bf00d6001c288914d0b32464434d801906061e7c3d090830a8a027c1854019a29a016427885110aaa356c923801903de07d2003c0bf015213c401084c5034a09645188555149e4cc408d81f10bf6010c81d8d5f1ffa0ab41478bab0f4e1fc4003835502124042021c4c504b215540f89331149e02fc05484f103f610a47f1860701ae4044021813b2361096603580bf0152008481781fb20a101ae262806b0a224632129c4b3199101ae05f80a9200e02a401081a503f601ac82b418b8042409a054c0a904a628c40c580bf2001062e0c580a984a607ec054418b89e2094c957853f031e167c0d280bf04b212cc46f818b04f34f4c7ff4259817e400a129c253034a41fc53c425383f6094a054c4f1031e4b142dc8021034a02a415a879f21061a5c0d8840325d647840148ab3165e062c206901284a7069483f80211ed907ee0d2805b008223a20f4c0211be106960d282328397008410b41a5804237840d280e9017e) (q (ReplayFast.packedGroup 6 0x180c2418081256614fc33390af24e1053e9ba90af0925037609f80dd041105360dd813f0f96442a0a4c461029d00260a682330042085c00481490451059e5e382c482c33d3c100855a82bb27fc037853f0e8205820a4c64700b601a40a480490906019c2868081027e082488584af0f5a1ebc3d8881f0f320ba42c58075050e05bc0dd80690292123c03385b9030e082c22b84f900421ad402e85f505ca0b0c19d414d801214f20a4c067021749540e6400da4aa09ba004c067001a002405c814080130034119805b00120084241810b04fe32cc11a410b8172019a006c5b9001a002403384f90346042c92a823311fe053411e82432772048c162858b253e05220a6c8ff00ce01a42c8813502460bc2085c5b900420034004806700d2095411f805b266a1eb43d78135228e21143cc82c52772042c15790b502ba12bc27b825a8283495408340098b72019c0a0818d0a1a008404d80b909f2167c03793d30e820b140a481f904fe016c168800905de4dd20a4c0210566085c007d375001e22ba0a0c69b017205d208fc64705fd022e24184ce80cf005c08d80670116000472a800105b6143498d908f0f6623048b588f70eae1a7c067845708ee14ac63540678236019a08ec0d102e1046e2dc802101a71ae427884c5017e444406980912362161c2a5935681a70e341c880d28123055c9ac809080d305ac0348269023602f45278141023a3cb208dc26900d205247898d6d1e5a180c08f406980d2115c2dc8021029a046c130800d02ce191c8e2800727721eb43ab82c5228e0acc0c1c1a70ef9046e010811b030602ec7874183829a016c03484570c8e0b7434f939d0eae033a08dc14d00d2442c23087ad0f662114460811b00423ce46b693b9035a1d4c7a0925f1e3905360108d9f029a097a0b7c24f0589053605d8d8d00d24a0c3d988c1023723dc3ab8457019f1acc3c0406982d601a413440a9809e4eda034c02100d202f405d93b9149e046c0548f0f0376008426286b3019e367a08dc11b1e5902a605e80a9028204760dd84c50d66364c0df8f2e815301a405d816e80d335b478880bd00d200840a68f33055e02a408e8d9e829b180c0a6811f81763c0c6c981bb023d0536157814c80d3143401081831e8202f479682af05ba1a7c03480a8823714340108f411e6a3c1c159811a830735b478a416f809e4ee40a6802105520acc9db8f391e0a3bd42c8816e82d7000470f41678042098409288ff04bd053e159814d8d3e31ac0078808828302f405d8f02823706ec08d40a9828200840a68d6d0152367a0a6c14109f2143404086470d3e23fc6b68d8d1b2e068c2418dfd0155052605e826882830084000825d1c3638ac6b188ff017e388208fd2791e5d0476010850d0376046c8488f4682370b745f041158352209a088c3950706055c2cd40ff82221eb403e80fe8223143c084c23324ae090207fc23302920902071c0e318f103f60d488c481f312cc0d040f183521acc46240eb809212cc10440df827e00ec66d80dd80ea12bc14380d78d661902067c1bf1e8d031627980a28187168c39c81d681533d1c8488f408147144488840a18a1e0204170881d024636ca04fd2211e9d02461bf8552811700040108e6080a7000472f402d837e39f200cc8af21060b2a00bc00100ed001e02d82dd273900060008007002e16644078741104e05dc0db8019005a0af4029808d25be00e46f640538002001c00b8599104e05dc4078741005a0af40db90cf0a221e7c4ea8017003212bc0058c75207900b600b8511005a191c04887a70bbe19a434d90b2800308cc0168001002e191c0038039039a15642cc84f522ca1f8c92385fb02ee06ac3a0808d058a03143d3400180020c7c1154007800e09a400080071e3e005c00c80071e4614440614001805a143c00b800701360c1416e82b5033a014c12f80190002011408e4053805a143c16e82b5033a246c2fd8305002e1664045916500a60bdc13a4053856a209c40781770e82024483e8f3a805b008401680170396011e28886b7216500b601681f7013d00b600b81cb000e00b46cf816b1b8500b601680071e56072c645901a805b001c79581cb002e094c0b5801480370ac401840178142026c04580c10142005c32380530146011c00d850f137602a4241922b1f0e26ec040802d03d6474c3d68177103e162c41340a98146014c02389bb019d028602380bf0152028c7b080d7008d014e0508047017e014a050c0a90146011c00d80170a1e001c0508ef31e623c0c0dd91d302ee0624278859f04f1028606e80470036001c7888a4f01423c8a06ec0071e52006c0238053017e016c003872d0f3e420c9148f0081af26ec029c0a900a5034e8f383350aa5033e6458f648153005c00d805b007223a2051c01b0072005c05480cf2022028c8e29085166d028e05480cf2022060c05180470036005c28780071e62322c81792df0f3e420c1769122819f028c054801b266a1eb43d082ea8147006c00b80d3266a16443da80430036034c0e08047019e322c05480170a1e02fc05182191f6d034e02380bf0036005c05480d30f3e420c0898fa881a7044480840cf81520564023801b002e143c003809b019e07b406990111e1a060c0d991d281a7056404581af000e4cd43d687a101a63c149a38f35097e15548cf89d481a7) (ReplayFast.packedGroup 6 0x1a7c16e91c50f6645ac35d8015001a001c00a92d30399005600380c50026001c27c800f002a068c873917d0a7e1d04055801905520acc4b782c5009e005c0af84b301490066007869f0c8e006433440178026003c003801521ce14fc05593b9041900560098007001e005c04e8015058a4ee4a1c853f0156083200bc00f0026005c01f91c509661eb43d788450f32214c2498bbb1f72268200bc013002e0b1400a8228802f003c0098007277250e429f80ab02bd004e010821700d6001e0048021204e001c27c800f0012143c323869f002635b400b9011035a4ee46e88df7055e020200bc0131ada001c0048df7000e002400a8dc10176004a00ac063001d004e0048060800f003c004801320220acc00a86470d3e0b748e280070f5a1ecc3ab914722d60c7422b8182802b00240c540138012008481393b9001e002447f8fda801f00240079007001e005400480bd00c1003e00b80310d6a005492a84f90b320174127802900ca0e74009850f0042007400781ff04ea097c024802d009e0b0c15093b70472473c94982270f5a098c133884506d617ec04b8494805b00541ce825f04ea166412782c50026191c0af815d01fd007605c8014801f08a435a801524aa1664127839d001e0b0c1348015009e4edc16280290026143c00e813f04862eec3ca90830211003e00a92550b32093c1628029073a004c016800f003a090c11e84b30b89003e13581250572003a016c01524aa0b141ce80130c8e00b4135815d024900b600a89ff0a7e065c1ce925501ea00a4010813f1a02071409c857f2882024200ec18101a204fc089801d0f5a01f43e68b7b07a60c4a014d003002a02f4115401d83661f2c08940178a22086c00ac0011caa005c023800900a5004e0108001002639ac000802100123a0c02382c080270024010801304fe40ec6b6839d0b32144405d90311e6637ac7da80f9206d004e05e81ca801f00f43238603096612540638f548013003c00480f100260c142dc8009001e026c02685590192054447380290b09003e0098305002a308401080011cc200240098305002a003c04d81230b16209c0cf80c0802b003c00980090002007434f82dd238a1ecc8b58015191632d473686bb098a051471f4015801200040174013801200040098015005a00be93580f6805b002400980150002322c72c401d804200041608c8b1ced005600e8013001e00240108001002a0b0405f81190d6e131401640158906003c02d864724420054017801d0026003c00480011376046435b84c5037e38d2017c013002d0056009800900020054017808f051900be05f801d8026003c02d80090042000409b8e6b191626ec3238e6305fe38c2009c00901e2004a00ac64701f6003a009c00f00b600240108559116a004c0a0827f023e08d2009c021042e00240268173058a191c00992730399004e00480b90ab222d4007805b0906050c04f400f8466004c00780090042322c05e89bb1bd636946f1864709064bf49104013801200546458021000226ec6b78d771aca120c323931b2441003e0048001060a003c64582951916026c06482c7002600d40ea400f80120084000800f003a26ec6b78d771aca120c093401d801e00560008294801f08cc078800980ce002402180bd05f2003c00a8d6d003a378c6f6802b9be6074c05d8dba803b019c0048043017a0be46b6801d1ffe003c4ff853f0b3e065c03485b9004202ec7d6910b030e1eb40a6807d08ae1a1c06780cd043d007600a91c50f5e1e64019861700d200ec02d800f0012010c03380bb01ba0be465d82e11f6e2dd415988170c12007200ac00f0012010c17c8067017a01a40108d6d206237e481f804b01763f12007c00900ce02f40348021001e00546f5903701d602ec7da401580ce002405e800f200600540338043001202f417c800f1ffe191c0ae80691b8e03ac05d8f92802b0024033804305f201bc2cf8197010a16e4010804f0176487401780e1002a1a6c262809100f100560338043009e4edc1548009017602f400792fd00d20124037874113fe14fc0a79375096622bc9168db6801f0024033804300de1d0417c80bd002a1a7c01580ed001e0aa405480d880570024033804313fe14fc055869f00de1d0417c800f05520acc9db804f1fd10056004806700860be40348021017600ac6ff9045002a012e2308187029900ae0338043001202ec262811116ea27fc29f82f9010a01a42dc802100ca012c0f48dc3037648a423081870f5a1ec442282e924e2082c6e9813b009e00aa025c067001202ec034802101d63eaa021c067001202ec0218067001235b4010804b1e9e022c03a8da91b62079c0a48da12772369a03ac067001235b4034802100b600ec885813f0f661ebc8b5879900ea0a3c0508f591f064ee416e82f4814301a401d805b027e442c3d7879900ea0a1c10484af001203ac01080d70c2e00cc7c4408b8086019c0048d6d023601a47b88da501d63dca021c067001235b408d80690a1a008402180bb014237ac6f18db70c8e022a050c50d00d2019c0048591008602ec0e08d6d026a191c16e811d1b76028424193b902c236e209ac1d9008701a406885910382019c0048d6d02361a5c30881350f6a05e40b580bb00862d5c0b7cfb727720b820b5c0bb09e600847de834b049d046e08d80088103)))) (q (q (ReplayFast.packedGroup 6 0x224441f8289168e2a240258003050601cc592923d0c662d2c027817f168201441d88b3920be2cc416983d1081600fa028c10d072d012e8c2802d0af6077400785b903ee14640108e01005e02d42ba80b30af2006c01d871d11c622441448a89168e238442c8003050601cc592923d0096013e23d8323038d012e025817e807f11942178b3e807716e428c81dd0042380401780b5230a15d4059802d0af615e400780ad03ee2d345468289111e447442b804f22f605fc5a2803b054e0ec459d803f009716a43c1403f8c662d3c82f82cd166500ee5a48b2700e6000c141401b815a07dc1cc801b0512223c46e885700762a3402783a9074a45ec1538b7680770eac984908d0e320eb41d38a8b0dce29f45408a85222a2a3a00dca89075a2d32007c1dd1c0214648c2802d0af602b42ba8579016602d4017802103ee16e4007839906e20dcc05c87d70fb6237442b8895051200ec23b917b058a481402782c900364c245c5403b80762ef41d68aa080770e941d38aa6801f4614016857b015a02cc05a802f03ee16e401d871d11b2238c47287d521ca224441f8289009601445508433259211a41e8803f01b2003a028c5b9024202e4063842d088210e42198159178244145d9404b815a07dc23d847704420b14902801b05922e2c54b8add01de04840a3403b807607747008519230a00b42bd80ad0af202cc05a802f004207dc2dc804b174601445de8477058a006c1648b9a80a32a9c090843301721f5c3ec87c510ae20f40a3804f259203a41e88b09175a0f4c2258bb4809707747008519230a00b42bd80ad0aea15e405980b5005e00840fb85b90512223c42b804f22f6012a027c37f0716071c8cb800307860b345ca8a9916b201cc141404b8b7207dc144888d0faa00ec0598021009602e4216843305f62e7a025d185005a15ec2dc81f70512225441f80ad016600bc1bb812115460e8c23483d10566013a01dc1dd1c024614016857b015a15d42bc80b3005e07dc2dc82d5087a4264036917b00760dcc090804b0e3a2a9c5518289112a20fc1d1846907a20c24027c2d31531012e21e88e311ca224441f828915424b2423483d1061200fe1698a96807710f401d87d70fb61f6446e87f7112a20f4144804b007e20641398aa7177a2f1418680da8097237491e8b9d054e0e6438e8bad177a0cfc025846917920c443168bca80971c3c038403f96fa064c549403b887a02e2016c0b5016600b404181dd1c02146404384c30b1200ec09e85a301861f4a01dc1550986020c0ee8e010a32135407381df0ec64a840e3919d04f60a0431f402f816a00bc01d81fd085100ee8c2802f0ace077470080210a3202b40598c211bb2096c08380f704e2141c03f82b52262017c3d3879f0bbe213c123908b281a12b42c585fb0c2e12bc4bc81df00a100be2aa849f016600b2010c021013100b600181cc8043005414b401d8a2a444200ac059002a14548594007817a13cc3238d6d000e065c0d181a9003a010c0488063014a120c77480a30065007600381a3007a00842418007035206b40cb84f30c8e007404f80a101463ba4808401d8032001c0cb809708c206a401d814b018a00ba003c0071ada007405e807500864ee405d869f009601840168187019e26ec02d4007803202f401f80070d361a7c07e90b3014a467c01480bb0a7e017c25980eb00c5001e05e8007009e019605d803c809f0074037802d277202040c3817d0076511c04b402d8cde02f427982fd009e4ee40fb84c5010a00b404a80810192118403286b3033603f48eb8231114e01e2032c6b315fd00b63598ae8803b0074010cd6d00f9007605e801d017601940319091004100762418647043613ec26e8511022a007401680290066029425984cf0b8a024417c8ffe805b120c323869f0156515ca13853f096622bc4ff803521d6022a00ec4830c8e02a4016801d0156133c29f89ff011d03ae8ee921681c313c488891b1043a467a06fc2b5000d006e00d807681bb49ac0e640d987a21e1c1558136800b04fc2e284b3000a081a000c001225d035e0009398819f000409640c98002315a063c001039102e600081ce815300046c140a580023a2a050c0011d19027e0008e988137000474d409780023a52048c0011d2d023e0008d7a8117000474e408180023b1203ec0011d8d01d60008eba80df000475a406980023ae2033c0011d0d01960008d7c80c70004754406180023ab202ec0011c19016e0008e8e80a7000476b404d80023b3a025c0011db101260008eaa808f0004771404380023b4201ec0011d4d00ee0008e88806b0004773403380023b52017c0011d9900b60008d8880570004770402980023b4a010c0011d5d00760008d78803300046c0401780023a9200ac00118a9004e12e81950519003e158810e801b000411240098002191c12387eb09063b7a003cec30003001c000807700d600240008e5f000f003c0098015001a005c6b680bb02de001c00b8013001e00640198617238a1ebc3cc805b1ada003400a839d003a037c79a401d802e004c007801911fe35b400a93b91fa9006600b8d6d002a376200bc00d002a001c2cc82c5035a1f8c0e6400d802a001c006801700324b4c13a4019802e00540099255001e09bc0e98270802f003400a8013001e35b4015400d800e13e4051800f0026) (ReplayFast.packedGroup 5 0x11e41528c890f02403428d8132800b003400d8001004a00340a981e504ee1abc05380050e9e1d243a98305085200640098021040e0a7c257805f0a0a159c97188550f3a035490b825c804b003400286b5002e009401084af001500960008025004e084a010c0010e9e1d243a9859f060a10a428d82f30042004c07280290c4642c43c08689011216ac90e402981e650aa009c0010dc61f84310912c800b1ad4006859f00260734002801b8522009c04e40138aaa13d42d6400580020fe4006801700520c142148019002600ac8c58005041a0094109829b0a360bcc0b6801a8057009c10740298ab23bea002c019030a00140b34013800200340ac801902a6081c25980130052043c2e281668053000418284290a360bcc0109181053642c2009c01304da0972013d22b003100860008381071a07840e3401b80023a440e340178002080c1b3822305150056000821706ce08aa006c0b7000100260438000800f0ad40ad40018012001c006855909e2322c18b84c5005a01340108647196a463401186b3236213848cf81910b02040408281770e82000446a808d0dba1e9c01385df15c50026003800d0ab213c402e81a9233e4442003c02f009a0024003800d09e200545278d6d0aaa12fc088805d266217ec30686070f7e16b43a080171a8e019a00bc555001a13c42d68741097e4cc42fd8d6d00ba293c00b8d4700d2191c06b807b006d005e006855509e21d4c2d64009801a001c2aa80e0800f0024003800d017e00f2004c01700b6001c016802b00360174030802f0086011c285869f0c8e0ad4020807f001a13c400c9131230e1e7c3a092c501361644004401b801a02ec0304017800e003400d8063002e02ec02e40178036005c0178052802f006c052800d000e018c0168033002e120c2788647170a0244957853f00324c1425980288037001c00b803b005e00f4006804500fe00b42788019009a44c434f879f007e00d425982470b16006a01fc00d09e2011434f8647230e1d0496291310f3e01fc241850b21d61fac2c5801b0966022a01dc05d000e01940064017801a00ec01f805d01760acc15780492772005a01fc2b50077003403180bb01be0172003c0070076003401f8129017a017201fc007001a00b40694007801a0c5c0fb804d0182001c006403b805a07dc0068317008e001c06980c0805f0c5c006402d80d6003200dc6470035006600c823309e20072007c06b001d00860228168801f003c006401b856a44848c3400f801e02d414b400fa30a02d401781dd1c02008428c81f70b7215d4059802d0af615e4056800f003600ec38e88e111b6238c47288591026)) (q (ReplayFast.packedGroup 4 0x2004c00109de0072002c001016600140068228800b003400480050481002600a800d00120084098801f02f6006401c808d0f3e420400994030a92004406681b521a61e9c3f8800d0576002c0e6800100aa157428d8019003e0034182842900721aac9189165002e135c2fd8249069e045c00d80928043007c0bd8019007202343cf9081002a002400990d3001a09a2009c019003e05ec01c808d004200340b1801304ca04fc06882110f46466c3cc879f003e01fc00c848500be0092009c00d0042009c06e4009802a00840068009004e07349538012804f007c01382108027006400f817b007202343d1919b04ca04ac76e40098032007c0bd8039011a1e7c840800d21a609a400a80010032007c01c8549019a003401481cd0aba390402b802105e6146c1828429000a0934357800909ea45942b08b870036182c3df80e3002500a60068251003d002e00f800b003200e404687a505d21e9c3f883050576180c438824920f61be403987c10415009611b8244802b003400a40218d560c140068429002e0a8a00fc001016e00040578076803700047cc88b68027007c00040098002146c3b086510d290016000800901660012004c0af000100162cf800d000a073408180010012155418284290d6a130c00b85810b1204bc0ab837f06fa) (q (ReplayFast.packedGroup 2 0x1c14c40038002155427a84c3001216240f8936b0c0e003c001805902c90006000800b09e20732005c00b0399004e00a81f7001a004a000c01500010036006800102150046008801589e2002e0059110800b00140f14003800a05d2000c001000a000a009c005019500460028030801b02c4000400b8a2a) (ReplayFast.packedGroup 1 0x4c00080090aaa13d401184c303e2000c002800f198207d2001c00126d617ec00680090032004c00880030522)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33814 : (runProg 6 (evenMask 217) (s33814,get4 s33814 0) p33814).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3934 := (m.poolC true [35] [4, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [4, 32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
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
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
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
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [12] [24, 58] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [58] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6183 := (m.poolC false [9, 20] [58] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 33] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6255 := (m.poolC false [12, 33] [58] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 20] [58] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 20] [58] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6407 := (m.poolC false [20, 29] [58] 0 0 (by decide))
  have Z6408 := (m.poolC false [20, 29] [58] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6413 := (m.poolC false [20, 34] [24] 0 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6415 := (m.poolC false [20, 34] [58] 0 0 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 46] [58] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h8 h21 h38 h46 h52 h54 h68 h72 h85 h99 h108 h110 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u112 := (R u128 (R u110 (R u108 Z2473 108) 110) 128)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have good : Claims4 f s33814 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3538,(R (R Z7568 u21 21) u85 85),(R u1 Z3 1)⟩,⟨Z784,Z4532,Z784,Z784⟩,⟨Z1529,(R (R Z5996 u68 68) u99 99),Z1529,Z1529⟩,⟨(R u54 Z2559 54),(R Z6858 u68 68),(R u54 Z2559 54),(R u54 Z2559 54)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3722,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u91 Z980 91),Z4924,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1659,Z6196,Z1659,Z1659⟩,⟨Z2829,Z7014,Z2829,Z2829⟩⟩,⟨⟨Z486,Z3934,Z486,Z486⟩,⟨Z1199,(R Z5158 u112 112),Z1199,Z1199⟩,⟨(R u37 Z1961 37),(R (R Z6430 u21 21) u85 85),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u121 Z2979 121),(R (R Z7189 u21 21) u85 85),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z677,(R Z4301 u124 124),Z677,Z677⟩,⟨(R u91 Z1381 91),(R Z5415 u124 124),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R (R u108 Z2270 108) u112 112) u124 124),(R (R (R Z6735 u21 21) u68 68) u85 85),(R (R (R u108 Z2270 108) u112 112) u124 124),(R (R (R u108 Z2270 108) u112 112) u124 124)⟩,⟨(R u128 (R (R Z3315 u112 112) u124 124) 128),Z7357,(R u128 (R (R Z3315 u112 112) u124 124) 128),(R u128 (R (R Z3315 u112 112) u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3578,(R (R (R Z7603 u21 21) u85 85) u99 99),(R u65 Z24 65)⟩,⟨(R u72 Z817 72),Z4598,(R u72 Z817 72),(R u72 Z817 72)⟩,⟨Z1545,Z6038,Z1545,Z1545⟩,⟨(R u116 Z2621 116),Z6905,(R u116 Z2621 116),(R u116 Z2621 116)⟩⟩,⟨⟨(R Z323 u8 8),Z3782,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u116 Z1028 116),(R Z5005 u112 112),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1763,Z6255,Z1763,Z1763⟩,⟨Z2869,Z7063,Z2869,Z2869⟩⟩,⟨⟨(R u27 Z518 27),Z4136,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u72 Z1230 72),(R Z5190 u124 124),(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨Z2028,Z6496,Z2028,Z2028⟩,⟨(R u57 Z3106 57),(R (R Z7216 u21 21) u85 85),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z711,Z4346,Z711,Z711⟩,⟨(R u27 Z1398 27),(R Z5568 u112 112),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2313 101),(R Z6765 u68 68),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3373,(R (R Z7412 u21 21) u85 85),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3620,(R Z7697 u99 99),(R u1 Z40 1)⟩,⟨Z898,(R Z4660 u112 112),Z898,Z898⟩,⟨(R u27 Z1572 27),Z6070,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R (R u116 Z2698 116) u124 124),(R Z6937 u99 99),(R (R u116 Z2698 116) u124 124),(R (R u116 Z2698 116) u124 124)⟩⟩,⟨⟨(R u72 (R Z400 u68 68) 72),Z3824,(R u72 (R Z400 u68 68) 72),(R u72 (R Z400 u68 68) 72)⟩,⟨Z1132,Z5073,Z1132,Z1132⟩,⟨(R u116 Z1856 116),Z6318,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u57 Z2917 57),Z7093,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z577,Z4184,Z577,Z577⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5261 u112 112),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2126,(R Z6581 u99 99),Z2126,Z2126⟩,⟨Z3158,Z7255,Z3158,Z3158⟩⟩,⟨⟨Z739,Z4408,Z739,Z739⟩,⟨(R Z1469 u21 21),(R Z5737 u112 112),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2388,(R Z6788 u68 68),Z2388,Z2388⟩,⟨Z3432,Z7445,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3668,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z929,(R Z4700 u124 124),Z929,Z929⟩,⟨Z1620,Z6129,Z1620,Z1620⟩,⟨(R u54 Z2768 54),(R (R Z6969 u21 21) u85 85),(R u54 Z2768 54),(R u54 Z2768 54)⟩⟩,⟨⟨(R u65 Z443 65),Z3862,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1168,Z5100,Z1168,Z1168⟩,⟨(R u101 Z1897 101),Z6394,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u121 Z2944 121),Z7132,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z634,Z4252,Z634,Z634⟩,⟨Z1350,Z5329,Z1350,Z1350⟩,⟨(R u110 Z2160 110),(R Z6713 u68 68),(R u110 Z2160 110),(R u110 Z2160 110)⟩,⟨(R u128 Z3239 128),(R (R Z7320 u21 21) u85 85),(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩,⟨⟨Z761,Z4468,Z761,Z761⟩,⟨Z1508,(R Z5970 u68 68),Z1508,Z1508⟩,⟨Z2434,(R (R (R Z6816 u21 21) u68 68) u85 85),Z2434,Z2434⟩,⟨Z3471,(R Z7503 u99 99),Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3545,(R (R Z7576 u21 21) u85 85),(R u1 Z8 1)⟩,⟨Z796,Z4548,Z796,Z796⟩,⟨Z1533,(R Z6000 u68 68),Z1533,Z1533⟩,⟨(R u116 Z2571 116),Z6886,(R u116 Z2571 116),(R u116 Z2571 116)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3750,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z992,(R Z4930 u112 112),Z992,Z992⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6202,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2843,(R (R Z7040 u21 21) u85 85),Z2843,Z2843⟩⟩,⟨⟨Z498,Z4080,Z498,Z498⟩,⟨Z1203,Z5164,Z1203,Z1203⟩,⟨(R u37 Z1971 37),Z6454,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R Z2998 u124 124),(R Z7193 u99 99),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z685,Z4307,Z685,Z685⟩,⟨(R u91 Z1385 91),Z5432,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R (R (R u108 Z2275 108) u112 112) u124 124),(R Z6743 u68 68),(R (R (R u108 Z2275 108) u112 112) u124 124),(R (R (R u108 Z2275 108) u112 112) u124 124)⟩,⟨Z3321,(R Z7368 u99 99),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3593,(R Z7634 u99 99),(R u65 Z28 65)⟩,⟨(R u1 Z833 1),(R Z4612 u124 124),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1549,Z6046,Z1549,Z1549⟩,⟨(R u116 Z2676 116),Z6912,(R u116 Z2676 116),(R u116 Z2676 116)⟩⟩,⟨⟨(R u72 Z334 72),Z3789,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1095,Z5058,Z1095,Z1095⟩,⟨Z1788,Z6286,Z1788,Z1788⟩,⟨(R u116 Z2891 116),Z7070,(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨(R u27 Z531 27),Z4150,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1236,Z5206,Z1236,Z1236⟩,⟨(R (R Z2037 u8 8) u38 38),(R Z6536 u99 99),(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨(R u57 Z3117 57),(R (R Z7222 u21 21) u85 85),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R u110 Z715 110),(R Z4360 u124 124),(R u110 Z715 110),(R u110 Z715 110)⟩,⟨(R u27 Z1402 27),(R Z5601 u112 112),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u110 Z2374 110),(R Z6769 u68 68),(R u110 Z2374 110),(R u110 Z2374 110)⟩,⟨Z3380,(R (R Z7418 u21 21) u85 85),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3637,(R Z7736 u99 99),(R u1 Z44 1)⟩,⟨Z908,(R Z4672 u112 112),Z908,Z908⟩,⟨(R u91 Z1586 91),Z6094,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u54 (R u37 Z2706 37) 54),Z6947,(R u54 (R u37 Z2706 37) 54),(R u54 (R u37 Z2706 37) 54)⟩⟩,⟨⟨(R u72 (R Z404 u68 68) 72),Z3833,(R u72 (R Z404 u68 68) 72),(R u72 (R Z404 u68 68) 72)⟩,⟨(R Z1142 u85 85),Z5079,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u37 Z1879 37),(R (R Z6349 u21 21) u85 85),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u57 Z2926 57),(R (R (R Z7098 u21 21) u85 85) u99 99),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z589 u44 44),Z4208,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5274 u124 124),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R (R Z2143 u44 44) u46 46),(R Z6593 u99 99),(R (R Z2143 u44 44) u46 46),(R (R Z2143 u44 44) u46 46)⟩,⟨(R u128 (R u110 Z3187 110) 128),Z7267,(R u128 (R u110 Z3187 110) 128),(R u128 (R u110 Z3187 110) 128)⟩⟩,⟨⟨Z746,Z4424,Z746,Z746⟩,⟨(R Z1495 u85 85),(R (R Z5844 u112 112) u124 124),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2394,(R Z6795 u68 68),Z2394,Z2394⟩,⟨Z3437,(R Z7456 u99 99),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3691,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z933,(R Z4712 u124 124),Z933,Z933⟩,⟨(R Z1631 u64 64),(R Z6136 u99 99),(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u54 (R Z2777 u38 38) 54),Z6977,(R u54 (R Z2777 u38 38) 54),(R u54 (R Z2777 u38 38) 54)⟩⟩,⟨⟨Z459,Z3868,Z459,Z459⟩,⟨(R Z1174 u21 21),Z5111,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u101 Z1902 101),(R (R Z6406 u21 21) u85 85),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u57 Z2948 57),(R Z7143 u99 99),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z643,Z4264,Z643,Z643⟩,⟨Z1355,(R Z5349 u124 124),Z1355,Z1355⟩,⟨Z2181,(R (R (R Z6718 u21 21) u68 68) u85 85),Z2181,Z2181⟩,⟨(R u128 Z3246 128),(R (R Z7324 u21 21) u85 85),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨Z770,(R Z4488 u112 112),Z770,Z770⟩,⟨Z1512,(R Z5976 u68 68),Z1512,Z1512⟩,⟨(R (R Z2460 u44 44) u64 64),(R Z6824 u68 68),(R (R Z2460 u44 44) u64 64),(R (R Z2460 u44 44) u64 64)⟩,⟨Z3483,(R Z7513 u99 99),Z3483,Z3483⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3551,(R (R Z7583 u21 21) u85 85),(R u1 Z15 1)⟩,⟨(R Z803 u8 8),(R Z4564 u112 112),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1537,(R Z6012 u68 68),Z1537,Z1537⟩,⟨(R u116 Z2583 116),Z6891,(R u116 Z2583 116),(R u116 Z2583 116)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3762,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1003,Z4940,Z1003,Z1003⟩,⟨Z1726,(R (R Z6242 u21 21) u85 85),Z1726,Z1726⟩,⟨Z2854,(R Z7044 u99 99),Z2854,Z2854⟩⟩,⟨⟨Z506,Z4100,Z506,Z506⟩,⟨Z1210,(R Z5174 u112 112),Z1210,Z1210⟩,⟨(R u101 Z1986 101),(R Z6460 u99 99),(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7202 u21 21) u85 85),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z702,Z4318,Z702,Z702⟩,⟨(R u91 Z1390 91),(R Z5457 u112 112),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u37 Z2291 37),(R (R (R Z6751 u21 21) u68 68) u85 85),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3339,(R (R Z7398 u21 21) u85 85),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3603,Z7650,(R u65 Z32 65)⟩,⟨(R u65 Z866 65),Z4626,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1558 27),Z6054,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u116 Z2685 116),Z6920,(R u116 Z2685 116),(R u116 Z2685 116)⟩⟩,⟨⟨(R u72 Z383 72),Z3811,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1109,Z5064,Z1109,Z1109⟩,⟨Z1819,(R (R Z6297 u21 21) u85 85),Z1819,Z1819⟩,⟨Z2895,Z7074,Z2895,Z2895⟩⟩,⟨⟨(R u91 Z554 91),Z4160,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u72 Z1241 72),(R Z5215 u112 112),(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u57 Z2067 57),Z6552,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z3132 121),Z7233,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z724,Z4376,Z724,Z724⟩,⟨(R u91 Z1422 91),(R Z5644 u124 124),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R u110 Z2378 110) u112 112),(R Z6777 u68 68),(R (R u110 Z2378 110) u112 112),(R (R u110 Z2378 110) u112 112)⟩,⟨Z3386,Z7426,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3644,Z7761,(R u65 Z68 65)⟩,⟨Z914,Z4680,Z914,Z914⟩,⟨(R u91 Z1596 91),Z6108,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u101 Z2740 101),Z6954,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u1 Z411 1),Z3843,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R Z1146 u85 85) u118 118),Z5087,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨(R u101 Z1889 101),Z6358,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u121 Z2932 121),Z7108,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u108 Z604 108),Z4224,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1319,Z5313,Z1319,Z1319⟩,⟨(R u110 Z2148 110),Z6610,(R u110 Z2148 110),(R u110 Z2148 110)⟩,⟨(R u128 Z3197 128),Z7295,(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨Z751,Z4440,Z751,Z751⟩,⟨Z1500,(R Z5954 u68 68),Z1500,Z1500⟩,⟨Z2404,(R Z6801 u68 68),Z2404,Z2404⟩,⟨Z3447,(R (R Z7489 u21 21) u85 85),Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z151,Z3707,Z151,Z151⟩,⟨(R u27 Z938 27),(R Z4728 u124 124),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1644,Z6170,Z1644,Z1644⟩,⟨Z2807,(R Z6992 u99 99),Z2807,Z2807⟩⟩,⟨⟨Z472,Z3876,Z472,Z472⟩,⟨Z1183,Z5123,Z1183,Z1183⟩,⟨(R u110 (R u101 Z1933 101) 110),(R (R Z6412 u21 21) u85 85),(R u110 (R u101 Z1933 101) 110),(R u110 (R u101 Z1933 101) 110)⟩,⟨(R u57 Z2952 57),(R (R Z7175 u21 21) u85 85),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z668,Z4272,Z668,Z668⟩,⟨(R u27 Z1363 27),(R Z5360 u124 124),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2197 108),(R (R Z6722 u68 68) u99 99),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u128 Z3292 128),Z7333,(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩,⟨⟨Z774,Z4500,Z774,Z774⟩,⟨Z1518,(R Z5982 u68 68),Z1518,Z1518⟩,⟨(R u57 Z2503 57),(R Z6837 u68 68),(R u57 Z2503 57),(R u57 Z2503 57)⟩,⟨Z3495,Z7529,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3570,(R (R Z7592 u21 21) u85 85),(R u65 Z20 65)⟩,⟨Z809,(R Z4580 u124 124),Z809,Z809⟩,⟨Z1541,Z6030,Z1541,Z1541⟩,⟨Z2606,Z6899,Z2606,Z2606⟩⟩,⟨⟨Z298,Z3775,Z298,Z298⟩,⟨Z1016,(R Z4963 u124 124),Z1016,Z1016⟩,⟨Z1759,Z6250,Z1759,Z1759⟩,⟨Z2858,Z7057,Z2858,Z2858⟩⟩,⟨⟨Z510,Z4126,Z510,Z510⟩,⟨Z1219,(R Z5184 u124 124),Z1219,Z1219⟩,⟨(R u101 Z1999 101),Z6485,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R (R (R Z3073 u44 44) u52 52) u64 64),Z7207,(R (R (R Z3073 u44 44) u52 52) u64 64),(R (R (R Z3073 u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u110 Z707 110),Z4328,(R u110 Z707 110),(R u110 Z707 110)⟩,⟨Z1394,Z5487,Z1394,Z1394⟩,⟨(R u110 (R u101 Z2304 101) 110),(R (R Z6755 u68 68) u99 99),(R u110 (R u101 Z2304 101) 110),(R u110 (R u101 Z2304 101) 110)⟩,⟨Z3353,Z7403,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3615,Z7665,(R u1 Z36 1)⟩,⟨Z887,Z4648,Z887,Z887⟩,⟨(R u27 Z1565 27),Z6063,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R (R u116 Z2694 116) u124 124),Z6932,(R (R u116 Z2694 116) u124 124),(R (R u116 Z2694 116) u124 124)⟩⟩,⟨⟨(R u72 Z393 72),Z3817,(R u72 Z393 72),(R u72 Z393 72)⟩,⟨(R u54 Z1113 54),Z5069,(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨(R (R Z1839 u44 44) u52 52),Z6311,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u128 Z2905 128),Z7084,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨Z560,Z4172,Z560,Z560⟩,⟨(R u72 Z1247 72),(R Z5240 u112 112),(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R u121 Z2093 121),(R Z6569 u99 99),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z3142 121),Z7246,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z732,(R Z4396 u112 112),Z732,Z732⟩,⟨(R u91 Z1428 91),Z5713,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2382,(R Z6782 u68 68),Z2382,Z2382⟩,⟨Z3408,(R Z7435 u99 99),Z3408,Z3408⟩⟩⟩,⟨⟨⟨Z88,Z3656,Z7810,Z88⟩,⟨Z922,Z4688,Z922,Z922⟩,⟨Z1608,Z6121,Z1608,Z1608⟩,⟨(R u54 Z2758 54),(R (R Z6961 u21 21) u85 85),(R u54 Z2758 54),(R u54 Z2758 54)⟩⟩,⟨⟨Z429,Z3858,Z429,Z429⟩,⟨Z1156,Z5091,Z1156,Z1156⟩,⟨(R u101 Z1893 101),(R Z6366 u99 99),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u121 Z2940 121),Z7118,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z618,Z4236,Z618,Z618⟩,⟨Z1330,(R Z5324 u124 124),Z1330,Z1330⟩,⟨(R u110 (R u108 Z2156 108) 110),Z6622,(R u110 (R u108 Z2156 108) 110),(R u110 (R u108 Z2156 108) 110)⟩,⟨(R Z3232 u64 64),Z7310,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z757,Z4452,Z757,Z757⟩,⟨Z1504,(R Z5960 u68 68),Z1504,Z1504⟩,⟨(R Z2430 u112 112),(R (R (R Z6808 u21 21) u68 68) u85 85),(R Z2430 u112 112),(R Z2430 u112 112)⟩,⟨Z3465,(R (R Z7493 u21 21) u85 85),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3716,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u27 Z954 27),Z4910,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u128 Z1650 128),(R (R Z6183 u21 21) u85 85),(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨Z2815,(R Z7001 u99 99),Z2815,Z2815⟩⟩,⟨⟨Z481,Z3882,Z481,Z481⟩,⟨(R Z1195 u85 85),Z5137,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u110 (R u101 Z1940 101) 110),(R (R Z6417 u21 21) u85 85),(R u110 (R u101 Z1940 101) 110),(R u110 (R u101 Z1940 101) 110)⟩,⟨(R u57 Z2956 57),(R Z7179 u99 99),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z672,Z4290,Z672,Z672⟩,⟨(R u27 Z1377 27),Z5371,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2251 108),(R Z6731 u68 68),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u128 (R (R Z3311 u112 112) u124 124) 128),Z7343,(R u128 (R (R Z3311 u112 112) u124 124) 128),(R u128 (R (R Z3311 u112 112) u124 124) 128)⟩⟩,⟨⟨Z778,Z4516,Z778,Z778⟩,⟨Z1524,(R Z5990 u68 68),Z1524,Z1524⟩,⟨Z2537,(R Z6846 u68 68),Z2537,Z2537⟩,⟨Z3512,Z7541,Z3512,Z3512⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3539,(R (R (R Z7569 u21 21) u85 85) u99 99),(R u1 Z4 1)⟩,⟨Z787,Z4536,Z787,Z787⟩,⟨Z1530,(R Z5997 u68 68),Z1530,Z1530⟩,⟨(R u54 Z2560 54),(R Z6861 u68 68),(R u54 Z2560 54),(R u54 Z2560 54)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3724,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u91 Z982 91),Z4925,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z6198 u99 99),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2830,Z7029,Z2830,Z2830⟩⟩,⟨⟨Z488,(R Z3962 u124 124),Z488,Z488⟩,⟨(R Z1200 u85 85),Z5159,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u37 Z1962 37),(R (R Z6441 u21 21) u85 85),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u121 Z2980 121),Z7190,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z679,(R Z4303 u124 124),Z679,Z679⟩,⟨(R u91 Z1382 91),(R Z5416 u124 124),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R (R u108 Z2271 108) u112 112),(R Z6736 u68 68),(R (R u108 Z2271 108) u112 112),(R (R u108 Z2271 108) u112 112)⟩,⟨(R u128 (R (R Z3316 u112 112) u124 124) 128),Z7360,(R u128 (R (R Z3316 u112 112) u124 124) 128),(R u128 (R (R Z3316 u112 112) u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3579,(R (R Z7607 u21 21) u85 85),(R u65 Z25 65)⟩,⟨(R u72 Z820 72),Z4600,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨Z1546,Z6040,Z1546,Z1546⟩,⟨(R u116 Z2627 116),Z6907,(R u116 Z2627 116),(R u116 Z2627 116)⟩⟩,⟨⟨(R Z324 u8 8),Z3784,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u116 Z1030 116),(R Z5009 u124 124),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1773,(R Z6258 u99 99),Z1773,Z1773⟩,⟨(R u54 Z2875 54),Z7066,(R u54 Z2875 54),(R u54 Z2875 54)⟩⟩,⟨⟨(R u27 Z522 27),Z4140,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1232,(R Z5191 u124 124),Z1232,Z1232⟩,⟨(R (R Z2033 u8 8) u38 38),(R Z6498 u99 99),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u57 Z3110 57),(R (R Z7217 u21 21) u85 85),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u110 Z712 110),Z4348,(R u110 Z712 110),(R u110 Z712 110)⟩,⟨(R u27 Z1399 27),(R (R Z5569 u112 112) u124 124),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2316 101),(R (R (R Z6766 u21 21) u68 68) u85 85),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3375,(R (R Z7413 u21 21) u85 85),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3632,(R Z7700 u99 99),(R u1 Z41 1)⟩,⟨Z901,(R (R Z4661 u112 112) u124 124),Z901,Z901⟩,⟨(R u91 Z1580 91),Z6072,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R u116 Z2699 116) u124 124),Z6938,(R (R u116 Z2699 116) u124 124),(R (R u116 Z2699 116) u124 124)⟩⟩,⟨⟨(R u72 (R Z401 u68 68) 72),Z3828,(R u72 (R Z401 u68 68) 72),(R u72 (R Z401 u68 68) 72)⟩,⟨Z1133,Z5075,Z1133,Z1133⟩,⟨(R u116 (R u108 Z1858 108) 116),Z6332,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u57 Z2923 57),(R (R Z7095 u21 21) u85 85),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z579,Z4188,Z579,Z579⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5264,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2137,(R Z6582 u99 99),Z2137,Z2137⟩,⟨(R u54 Z3167 54),(R Z7257 u99 99),(R u54 Z3167 54),(R u54 Z3167 54)⟩⟩,⟨⟨Z742,(R Z4412 u124 124),Z742,Z742⟩,⟨Z1470,Z5748,Z1470,Z1470⟩,⟨Z2389,(R Z6791 u68 68),Z2389,Z2389⟩,⟨Z3433,Z7448,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3670,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z930,Z4704,Z930,Z930⟩,⟨(R Z1628 u64 64),Z6130,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u54 Z2771 54),Z6972,(R u54 Z2771 54),(R u54 Z2771 54)⟩⟩,⟨⟨(R u65 Z447 65),Z3863,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1169 u21 21),Z5102,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u101 Z1898 101),(R (R Z6402 u21 21) u85 85),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2945 121),Z7135,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z639,Z4256,Z639,Z639⟩,⟨Z1351,Z5338,Z1351,Z1351⟩,⟨(R u110 Z2161 110),(R Z6714 u68 68),(R u110 Z2161 110),(R u110 Z2161 110)⟩,⟨(R u128 Z3240 128),(R (R Z7321 u21 21) u85 85),(R u128 Z3240 128),(R u128 Z3240 128)⟩⟩,⟨⟨Z764,Z4472,Z764,Z764⟩,⟨Z1509,(R Z5973 u68 68),Z1509,Z1509⟩,⟨Z2444,(R Z6819 u68 68),Z2444,Z2444⟩,⟨Z3472,Z7507,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3546,(R (R Z7578 u21 21) u85 85),(R u1 Z9 1)⟩,⟨(R Z798 u8 8),Z4552,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1534,(R Z6009 u68 68),Z1534,Z1534⟩,⟨Z2577,Z6887,Z2577,Z2577⟩⟩,⟨⟨Z247,Z3756,Z247,Z247⟩,⟨Z995,Z4931,Z995,Z995⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6204,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2849,Z7041,Z2849,Z2849⟩⟩,⟨⟨Z499,Z4084,Z499,Z499⟩,⟨Z1205,(R Z5165 u112 112),Z1205,Z1205⟩,⟨(R u37 Z1972 37),Z6455,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7194,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z688,Z4308,Z688,Z688⟩,⟨(R u91 Z1387 91),(R Z5436 u112 112),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2276,(R Z6748 u68 68),Z2276,Z2276⟩,⟨Z3322,Z7372,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3596,(R Z7643 u99 99),(R u65 Z29 65)⟩,⟨(R u1 Z840 1),Z4616,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1550,Z6048,Z1550,Z1550⟩,⟨(R u116 Z2679 116),Z6915,(R u116 Z2679 116),(R u116 Z2679 116)⟩⟩,⟨⟨Z352,Z3791,Z352,Z352⟩,⟨Z1106,Z5060,Z1106,Z1106⟩,⟨Z1789,Z6288,Z1789,Z1789⟩,⟨(R u116 Z2892 116),Z7071,(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨(R u91 Z541 91),Z4152,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u72 Z1237 72),Z5209,(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R u72 Z2050 72),Z6538,(R u72 Z2050 72),(R u72 Z2050 72)⟩,⟨(R u57 Z3118 57),(R (R Z7225 u21 21) u85 85),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u110 Z716 110),Z4364,(R u110 Z716 110),(R u110 Z716 110)⟩,⟨(R u27 Z1403 27),Z5613,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u110 Z2375 110),(R (R Z6770 u68 68) u99 99),(R u110 Z2375 110),(R u110 Z2375 110)⟩,⟨Z3382,(R (R Z7421 u21 21) u85 85),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3639,(R Z7739 u99 99),(R u1 Z45 1)⟩,⟨Z909,Z4674,Z909,Z909⟩,⟨(R u91 Z1590 91),Z6096,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u54 (R u37 Z2708 37) 54),Z6949,(R u54 (R u37 Z2708 37) 54),(R u54 (R u37 Z2708 37) 54)⟩⟩,⟨⟨(R u72 (R Z405 u68 68) 72),Z3835,(R u72 (R Z405 u68 68) 72),(R u72 (R Z405 u68 68) 72)⟩,⟨(R (R Z1143 u85 85) u118 118),(R Z5081 u112 112),(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨(R u37 Z1880 37),(R (R Z6350 u21 21) u85 85),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u57 Z2929 57),(R (R Z7099 u21 21) u85 85),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z590 u44 44),Z4212,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5292 u112 112),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u110 (R u108 Z2144 108) 110),(R Z6594 u99 99),(R u110 (R u108 Z2144 108) 110),(R u110 (R u108 Z2144 108) 110)⟩,⟨(R u128 Z3188 128),Z7270,(R u128 Z3188 128),(R u128 Z3188 128)⟩⟩,⟨⟨Z747,Z4428,Z747,Z747⟩,⟨Z1496,(R (R Z5847 u112 112) u124 124),Z1496,Z1496⟩,⟨Z2395,(R Z6796 u68 68),Z2395,Z2395⟩,⟨Z3441,(R Z7459 u99 99),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3692,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z934,Z4716,Z934,Z934⟩,⟨(R Z1632 u64 64),Z6138,(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R u54 (R Z2778 u38 38) 54),Z6980,(R u54 (R Z2778 u38 38) 54),(R u54 (R Z2778 u38 38) 54)⟩⟩,⟨⟨Z462,Z3873,Z462,Z462⟩,⟨Z1180,(R Z5112 u124 124),Z1180,Z1180⟩,⟨(R u101 Z1903 101),(R (R Z6407 u21 21) u85 85),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u57 Z2949 57),Z7147,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z647,Z4268,Z647,Z647⟩,⟨Z1356,Z5350,Z1356,Z1356⟩,⟨Z2188,(R Z6719 u68 68),Z2188,Z2188⟩,⟨(R u128 Z3247 128),(R (R Z7327 u21 21) u85 85),(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨Z771,Z4490,Z771,Z771⟩,⟨Z1513,(R (R (R Z5977 u21 21) u68 68) u85 85),Z1513,Z1513⟩,⟨(R (R (R Z2461 u44 44) u46 46) u64 64),(R Z6827 u68 68),(R (R (R Z2461 u44 44) u46 46) u64 64),(R (R (R Z2461 u44 44) u46 46) u64 64)⟩,⟨Z3486,(R Z7522 u99 99),Z3486,Z3486⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3564,(R (R Z7586 u21 21) u85 85),(R u1 Z16 1)⟩,⟨(R u72 Z805 72),Z4568,(R u72 Z805 72),(R u72 Z805 72)⟩,⟨Z1538,(R Z6021 u68 68),Z1538,Z1538⟩,⟨Z2587,(R Z6892 u99 99),Z2587,Z2587⟩⟩,⟨⟨(R Z272 u38 38),Z3763,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1006,(R Z4945 u112 112),Z1006,Z1006⟩,⟨(R Z1734 u38 38),Z6245,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2855,Z7045,Z2855,Z2855⟩⟩,⟨⟨Z507,Z4108,Z507,Z507⟩,⟨Z1212,(R (R Z5175 u112 112) u124 124),Z1212,Z1212⟩,⟨(R u101 Z1987 101),Z6461,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7203,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z703,Z4320,Z703,Z703⟩,⟨(R u91 Z1391 91),Z5460,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u37 Z2294 37),(R Z6752 u68 68),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z3341,Z7399,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3604,(R Z7652 u99 99),(R u65 Z33 65)⟩,⟨Z883,Z4628,Z883,Z883⟩,⟨(R u27 Z1559 27),Z6058,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u116 Z2686 116),Z6922,(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨(R u72 Z387 72),Z3813,(R u72 Z387 72),(R u72 Z387 72)⟩,⟨(R u54 Z1110 54),Z5065,(R u54 Z1110 54),(R u54 Z1110 54)⟩,⟨Z1822,(R (R Z6298 u21 21) u85 85),Z1822,Z1822⟩,⟨(R u128 (R u116 Z2902 116) 128),Z7080,(R u128 (R u116 Z2902 116) 128),(R u128 (R u116 Z2902 116) 128)⟩⟩,⟨⟨(R u91 Z555 91),(R Z4164 u112 112),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u72 Z1243 72),(R Z5219 u124 124),(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R u57 Z2070 57),Z6561,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u121 Z3136 121),Z7236,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z726,Z4380,Z726,Z726⟩,⟨(R u91 Z1423 91),(R Z5656 u112 112),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R u110 Z2379 110) u112 112),(R Z6779 u68 68),(R (R u110 Z2379 110) u112 112),(R (R u110 Z2379 110) u112 112)⟩,⟨Z3388,Z7429,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3645,(R Z7771 u99 99),(R u65 Z69 65)⟩,⟨Z918,(R Z4682 u124 124),Z918,Z918⟩,⟨(R u91 Z1597 91),Z6114,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R Z2748 u85 85) u118 118),Z6957,(R (R Z2748 u85 85) u118 118),(R (R Z2748 u85 85) u118 118)⟩⟩,⟨⟨(R u1 Z415 1),Z3848,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1147 u118 118),Z5088,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u101 Z1890 101),Z6361,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u121 Z2933 121),(R Z7109 u99 99),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u108 Z607 108),(R Z4228 u112 112),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1322,Z5314,Z1322,Z1322⟩,⟨(R u110 Z2150 110),Z6611,(R u110 Z2150 110),(R u110 Z2150 110)⟩,⟨(R u128 (R u110 Z3200 110) 128),(R Z7298 u99 99),(R u128 (R u110 Z3200 110) 128),(R u128 (R u110 Z3200 110) 128)⟩⟩,⟨⟨Z752,(R Z4444 u112 112),Z752,Z752⟩,⟨Z1501,(R Z5955 u68 68),Z1501,Z1501⟩,⟨Z2406,(R Z6804 u68 68),Z2406,Z2406⟩,⟨Z3449,(R (R Z7490 u21 21) u85 85),Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z161,Z3708,Z161,Z161⟩,⟨(R u27 Z941 27),Z4904,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1646,Z6178,Z1646,Z1646⟩,⟨Z2808,Z6993,Z2808,Z2808⟩⟩,⟨⟨Z475,Z3879,Z475,Z475⟩,⟨Z1184,(R Z5131 u112 112),Z1184,Z1184⟩,⟨(R u101 Z1935 101),(R (R (R Z6413 u21 21) u85 85) u99 99),(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R u57 Z2953 57),Z7176,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z669,Z4276,Z669,Z669⟩,⟨(R u27 Z1365 27),Z5361,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2200 108),(R Z6723 u68 68),(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R u128 Z3294 128),(R Z7334 u99 99),(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩,⟨⟨Z775,(R Z4504 u124 124),Z775,Z775⟩,⟨Z1519,(R Z5984 u68 68),Z1519,Z1519⟩,⟨Z2511,(R (R Z6839 u68 68) u99 99),Z2511,Z2511⟩,⟨Z3508,(R Z7531 u99 99),Z3508,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3572,(R (R Z7595 u21 21) u85 85),(R u65 Z21 65)⟩,⟨(R u72 Z811 72),Z4584,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z1542,Z6032,Z1542,Z1542⟩,⟨Z2613,Z6902,Z2613,Z2613⟩⟩,⟨⟨Z300,Z3776,Z300,Z300⟩,⟨(R u116 Z1019 116),Z4980,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1760,Z6252,Z1760,Z1760⟩,⟨Z2859,Z7058,Z2859,Z2859⟩⟩,⟨⟨Z511,Z4128,Z511,Z511⟩,⟨(R Z1224 u8 8),(R Z5187 u124 124),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u101 Z2000 101),Z6488,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R (R Z3076 u44 44) u52 52),Z7210,(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨Z708,Z4332,Z708,Z708⟩,⟨(R u27 Z1395 27),(R (R Z5491 u112 112) u124 124),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u110 (R u101 Z2307 101) 110),(R Z6756 u68 68),(R u110 (R u101 Z2307 101) 110),(R u110 (R u101 Z2307 101) 110)⟩,⟨Z3355,Z7406,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3616,Z7680,(R u1 Z37 1)⟩,⟨Z892,(R Z4650 u112 112),Z892,Z892⟩,⟨(R u27 Z1566 27),Z6064,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R (R u116 Z2695 116) u124 124),(R (R Z6933 u21 21) u85 85),(R (R u116 Z2695 116) u124 124),(R (R u116 Z2695 116) u124 124)⟩⟩,⟨⟨(R u72 Z394 72),Z3818,(R u72 Z394 72),(R u72 Z394 72)⟩,⟨(R u54 Z1114 54),(R Z5070 u124 124),(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨(R (R Z1843 u44 44) u52 52),Z6312,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u57 Z2914 57),Z7085,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z565,Z4176,Z565,Z565⟩,⟨Z1249,(R Z5244 u124 124),Z1249,Z1249⟩,⟨(R u121 Z2106 121),(R Z6570 u99 99),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z3144 121),(R Z7248 u99 99),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z733,Z4398,Z733,Z733⟩,⟨Z1447,(R Z5734 u112 112),Z1447,Z1447⟩,⟨Z2383,(R Z6783 u68 68),Z2383,Z2383⟩,⟨Z3413,Z7439,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3661,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z924,Z4690,Z924,Z924⟩,⟨Z1614,Z6123,Z1614,Z1614⟩,⟨(R u54 Z2760 54),(R (R (R Z6962 u21 21) u85 85) u99 99),(R u54 Z2760 54),(R u54 Z2760 54)⟩⟩,⟨⟨(R u65 Z434 65),Z3859,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1157,Z5093,Z1157,Z1157⟩,⟨(R u101 Z1894 101),(R Z6368 u99 99),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u121 Z2941 121),(R Z7119 u99 99),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z621,Z4240,Z621,Z621⟩,⟨Z1331,Z5326,Z1331,Z1331⟩,⟨(R u108 Z2157 108),Z6623,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R Z3233 u64 64),(R Z7311 u99 99),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z758,Z4456,Z758,Z758⟩,⟨Z1505,(R Z5962 u68 68),Z1505,Z1505⟩,⟨(R Z2431 u112 112),(R (R (R (R Z6809 u21 21) u68 68) u85 85) u99 99),(R Z2431 u112 112),(R Z2431 u112 112)⟩,⟨Z3467,(R (R Z7496 u21 21) u85 85),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3718,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u91 Z967 91),Z4911,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u128 Z1651 128),Z6188,(R u128 Z1651 128),(R u128 Z1651 128)⟩,⟨Z2819,(R Z7004 u99 99),Z2819,Z2819⟩⟩,⟨⟨Z482,Z3883,Z482,Z482⟩,⟨(R Z1196 u85 85),Z5139,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z1958,(R (R Z6418 u21 21) u85 85),Z1958,Z1958⟩,⟨Z2972,Z7180,Z2972,Z2972⟩⟩,⟨⟨Z673,Z4292,Z673,Z673⟩,⟨(R u91 Z1378 91),Z5372,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2253 108),(R Z6732 u68 68),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u128 (R Z3312 u124 124) 128),(R Z7344 u99 99),(R u128 (R Z3312 u124 124) 128),(R u128 (R Z3312 u124 124) 128)⟩⟩,⟨⟨Z780,Z4520,Z780,Z780⟩,⟨Z1526,(R Z5991 u68 68),Z1526,Z1526⟩,⟨Z2541,(R (R Z6848 u68 68) u99 99),Z2541,Z2541⟩,⟨Z3514,Z7544,Z3514,Z3514⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3540,(R (R Z7570 u21 21) u85 85),(R u1 Z5 1)⟩,⟨Z790,Z4540,Z790,Z790⟩,⟨Z1531,(R Z5998 u68 68),Z1531,Z1531⟩,⟨(R Z2565 u52 52),(R Z6876 u68 68),(R Z2565 u52 52),(R Z2565 u52 52)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3735,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z985,Z4926,Z985,Z985⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6200 u99 99),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2839,Z7037,Z2839,Z2839⟩⟩,⟨⟨Z496,Z4056,Z496,Z496⟩,⟨Z1201,Z5161,Z1201,Z1201⟩,⟨(R u37 Z1969 37),(R (R Z6442 u21 21) u85 85),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2981 121),Z7191,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z682,(R Z4304 u124 124),Z682,Z682⟩,⟨(R u91 Z1383 91),Z5417,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R (R (R u108 Z2272 108) u112 112) u124 124),(R Z6737 u68 68),(R (R (R u108 Z2272 108) u112 112) u124 124),(R (R (R u108 Z2272 108) u112 112) u124 124)⟩,⟨Z3317,(R Z7362 u99 99),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3589,(R (R Z7610 u21 21) u85 85),(R u65 Z26 65)⟩,⟨(R Z826 u112 112),Z4604,(R Z826 u112 112),(R Z826 u112 112)⟩,⟨Z1547,Z6042,Z1547,Z1547⟩,⟨(R Z2646 u99 99),(R Z6908 u99 99),(R Z2646 u99 99),(R Z2646 u99 99)⟩⟩,⟨⟨Z326,Z3786,Z326,Z326⟩,⟨(R u116 Z1033 116),(R Z5014 u112 112),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨Z1786,(R Z6260 u99 99),Z1786,Z1786⟩,⟨(R (R Z2884 u52 52) u64 64),Z7068,(R (R Z2884 u52 52) u64 64),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨(R u27 Z524 27),Z4144,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u72 Z1233 72),(R Z5201 u112 112),(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R (R Z2034 u8 8) u38 38),Z6526,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨(R u57 Z3111 57),(R (R (R Z7218 u21 21) u85 85) u99 99),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u110 Z713 110),Z4352,(R u110 Z713 110),(R u110 Z713 110)⟩,⟨(R u27 Z1400 27),(R Z5591 u112 112),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2317 101),(R Z6767 u68 68),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3376,(R (R (R Z7414 u21 21) u85 85) u99 99),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3633,(R Z7703 u99 99),(R u1 Z42 1)⟩,⟨Z905,(R (R Z4664 u112 112) u124 124),Z905,Z905⟩,⟨(R u91 Z1584 91),Z6082,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2700,Z6941,Z2700,Z2700⟩⟩,⟨⟨(R u72 (R Z402 u68 68) 72),Z3829,(R u72 (R Z402 u68 68) 72),(R u72 (R Z402 u68 68) 72)⟩,⟨Z1135,Z5076,Z1135,Z1135⟩,⟨(R u116 (R u108 Z1861 108) 116),Z6341,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨(R u57 Z2924 57),(R (R Z7096 u21 21) u85 85),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z582,Z4200,Z582,Z582⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5265 u124 124),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R (R Z2139 u44 44) u46 46),(R Z6583 u99 99),(R (R Z2139 u44 44) u46 46),(R (R Z2139 u44 44) u46 46)⟩,⟨(R u54 Z3176 54),(R Z7260 u99 99),(R u54 Z3176 54),(R u54 Z3176 54)⟩⟩,⟨⟨Z744,Z4416,Z744,Z744⟩,⟨Z1483,(R (R Z5771 u112 112) u124 124),Z1483,Z1483⟩,⟨Z2391,(R (R (R Z6793 u21 21) u68 68) u85 85),Z2391,Z2391⟩,⟨Z3434,Z7451,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3689,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z931,Z4708,Z931,Z931⟩,⟨(R Z1629 u64 64),Z6131,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u54 (R Z2774 u38 38) 54),(R Z6973 u99 99),(R u54 (R Z2774 u38 38) 54),(R u54 (R Z2774 u38 38) 54)⟩⟩,⟨⟨(R u65 Z450 65),Z3864,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1170 u21 21),Z5106,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 Z1899 101),(R (R Z6404 u21 21) u85 85),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2946,(R Z7137 u99 99),Z2946,Z2946⟩⟩,⟨⟨Z640,Z4258,Z640,Z640⟩,⟨Z1353,Z5340,Z1353,Z1353⟩,⟨(R u110 Z2162 110),(R Z6715 u68 68),(R u110 Z2162 110),(R u110 Z2162 110)⟩,⟨(R u128 Z3241 128),(R (R Z7322 u21 21) u85 85),(R u128 Z3241 128),(R u128 Z3241 128)⟩⟩,⟨⟨Z765,Z4476,Z765,Z765⟩,⟨Z1510,(R Z5974 u68 68),Z1510,Z1510⟩,⟨(R (R (R Z2456 u44 44) u46 46) u64 64),(R (R Z6820 u68 68) u99 99),(R (R (R Z2456 u44 44) u46 46) u64 64),(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,⟨Z3475,Z7510,Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3547,(R (R (R Z7579 u21 21) u85 85) u99 99),(R u1 Z10 1)⟩,⟨(R Z799 u8 8),Z4556,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1535,(R Z6010 u68 68),Z1535,Z1535⟩,⟨(R u116 Z2581 116),(R (R Z6888 u21 21) u85 85),(R u116 Z2581 116),(R u116 Z2581 116)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3758,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1000,(R Z4934 u124 124),Z1000,Z1000⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6214,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2850,Z7042,Z2850,Z2850⟩⟩,⟨⟨Z501,(R Z4096 u112 112),Z501,Z501⟩,⟨Z1206,(R Z5169 u124 124),Z1206,Z1206⟩,⟨(R u37 Z1973 37),Z6456,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7197,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z699,Z4312,Z699,Z699⟩,⟨(R u91 Z1388 91),Z5441,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u37 Z2287 37),(R Z6749 u68 68),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨Z3327,Z7375,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3599,Z7644,(R u65 Z30 65)⟩,⟨(R Z852 u21 21),Z4620,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1553,(R (R Z6050 u21 21) u85 85),Z1553,Z1553⟩,⟨(R u116 Z2680 116),Z6918,(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨(R u72 Z381 72),Z3792,(R u72 Z381 72),(R u72 Z381 72)⟩,⟨Z1107,Z5061,Z1107,Z1107⟩,⟨Z1791,Z6293,Z1791,Z1791⟩,⟨(R u128 Z2893 128),Z7072,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u91 Z544 91),Z4154,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1238,Z5211,Z1238,Z1238⟩,⟨(R u72 Z2056 72),Z6540,(R u72 Z2056 72),(R u72 Z2056 72)⟩,⟨(R u57 Z3123 57),Z7228,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R u110 Z717 110),Z4368,(R u110 Z717 110),(R u110 Z717 110)⟩,⟨(R u27 Z1404 27),(R (R Z5635 u112 112) u124 124),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R (R u110 Z2376 110) u112 112),(R Z6771 u68 68),(R (R u110 Z2376 110) u112 112),(R (R u110 Z2376 110) u112 112)⟩,⟨Z3384,Z7424,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3641,Z7743,(R u65 Z66 65)⟩,⟨Z910,Z4676,Z910,Z910⟩,⟨(R u91 Z1591 91),Z6102,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u37 Z2714 37),(R Z6950 u99 99),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z406,Z3839,Z406,Z406⟩,⟨(R (R Z1144 u85 85) u118 118),(R Z5085 u124 124),(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨(R u37 Z1881 37),(R (R Z6351 u21 21) u85 85),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u121 Z2930 121),(R (R Z7102 u21 21) u85 85),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u108 Z595 108),Z4216,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z5295 u112 112) u124 124),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2145 108),(R Z6595 u99 99),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u110 Z3194 110),Z7285,(R u110 Z3194 110),(R u110 Z3194 110)⟩⟩,⟨⟨Z748,Z4432,Z748,Z748⟩,⟨(R Z1498 u85 85),Z5891,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2398,(R (R Z6797 u68 68) u99 99),Z2398,Z2398⟩,⟨Z3443,Z7463,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3694,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z935,Z4720,Z935,Z935⟩,⟨(R u128 Z1641 128),Z6140,(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨(R u54 (R Z2779 u38 38) 54),Z6982,(R u54 (R Z2779 u38 38) 54),(R u54 (R Z2779 u38 38) 54)⟩⟩,⟨⟨Z463,Z3874,Z463,Z463⟩,⟨Z1181,Z5114,Z1181,Z1181⟩,⟨(R u101 Z1904 101),(R (R Z6408 u21 21) u85 85),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u57 Z2950 57),Z7150,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z665,Z4269,Z665,Z665⟩,⟨Z1357,Z5351,Z1357,Z1357⟩,⟨(R Z2193 u44 44),(R Z6720 u68 68),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨Z3257,(R (R Z7330 u21 21) u85 85),Z3257,Z3257⟩⟩,⟨⟨Z772,Z4492,Z772,Z772⟩,⟨Z1515,(R (R (R Z5978 u21 21) u68 68) u85 85),Z1515,Z1515⟩,⟨Z2488,(R Z6829 u68 68),Z2488,Z2488⟩,⟨Z3489,Z7523,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3566,(R (R (R Z7588 u21 21) u85 85) u99 99),(R u1 Z18 1)⟩,⟨Z806,Z4572,Z806,Z806⟩,⟨Z1539,(R Z6022 u68 68),Z1539,Z1539⟩,⟨(R Z2592 u118 118),Z6893,(R Z2592 u118 118),(R Z2592 u118 118)⟩⟩,⟨⟨(R u72 Z285 72),Z3764,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R Z1011 u52 52),Z4955,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R Z1735 u38 38),Z6247,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2856,(R (R Z7055 u21 21) u85 85),Z2856,Z2856⟩⟩,⟨⟨Z508,(R Z4112 u124 124),Z508,Z508⟩,⟨Z1214,(R Z5177 u112 112),Z1214,Z1214⟩,⟨(R u101 Z1988 101),Z6463,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7205,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u110 Z704 110),Z4324,(R u110 Z704 110),(R u110 Z704 110)⟩,⟨(R u91 Z1392 91),(R Z5470 u124 124),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u37 Z2296 37),(R Z6753 u68 68),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z3351,Z7400,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3613,(R Z7655 u99 99),(R u65 Z34 65)⟩,⟨Z884,(R Z4640 u124 124),Z884,Z884⟩,⟨(R u27 Z1560 27),Z6061,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u116 Z2689 116),(R Z6923 u99 99),(R u116 Z2689 116),(R u116 Z2689 116)⟩⟩,⟨⟨(R u72 Z388 72),Z3814,(R u72 Z388 72),(R u72 Z388 72)⟩,⟨(R u54 Z1111 54),(R Z5066 u112 112),(R u54 Z1111 54),(R u54 Z1111 54)⟩,⟨Z1825,(R (R Z6299 u21 21) u85 85),Z1825,Z1825⟩,⟨(R u128 (R u116 Z2903 116) 128),(R (R Z7082 u21 21) u85 85),(R u128 (R u116 Z2903 116) 128),(R u128 (R u116 Z2903 116) 128)⟩⟩,⟨⟨(R u91 Z557 91),Z4166,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u72 Z1244 72),Z5221,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u57 Z2074 57),Z6562,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u121 Z3137 121),Z7238,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z728,Z4384,Z728,Z728⟩,⟨(R u91 Z1425 91),(R (R Z5690 u112 112) u124 124),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u110 Z2380 110),(R (R (R Z6780 u21 21) u68 68) u85 85),(R u110 Z2380 110),(R u110 Z2380 110)⟩,⟨Z3390,Z7432,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3651,(R Z7774 u99 99),(R u65 Z70 65)⟩,⟨Z920,(R Z4684 u124 124),Z920,Z920⟩,⟨(R u91 Z1598 91),(R (R Z6118 u21 21) u85 85),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u54 Z2754 54),(R (R Z6959 u21 21) u85 85),(R u54 Z2754 54),(R u54 Z2754 54)⟩⟩,⟨⟨(R u1 Z417 1),Z3849,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1148,Z5089,Z1148,Z1148⟩,⟨(R u101 Z1891 101),Z6362,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u121 Z2934 121),Z7113,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u108 Z610 108),Z4230,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1324,Z5315,Z1324,Z1324⟩,⟨(R u110 (R u108 Z2154 108) 110),Z6612,(R u110 (R u108 Z2154 108) 110),(R u110 (R u108 Z2154 108) 110)⟩,⟨(R u110 Z3203 110),Z7299,(R u110 Z3203 110),(R u110 Z3203 110)⟩⟩,⟨⟨Z753,Z4446,Z753,Z753⟩,⟨Z1502,(R Z5956 u68 68),Z1502,Z1502⟩,⟨Z2427,(R (R (R Z6806 u21 21) u68 68) u85 85),Z2427,Z2427⟩,⟨Z3460,(R (R Z7491 u21 21) u85 85),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3712,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u27 Z945 27),Z4905,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u128 Z1647 128),(R (R Z6181 u21 21) u85 85),(R u128 Z1647 128),(R u128 Z1647 128)⟩,⟨Z2811,Z6996,Z2811,Z2811⟩⟩,⟨⟨Z478,Z3880,Z478,Z478⟩,⟨Z1193,Z5132,Z1193,Z1193⟩,⟨(R u110 (R u101 Z1936 101) 110),(R (R (R Z6414 u21 21) u85 85) u99 99),(R u110 (R u101 Z1936 101) 110),(R u110 (R u101 Z1936 101) 110)⟩,⟨(R u57 Z2954 57),Z7177,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z670,Z4280,Z670,Z670⟩,⟨(R u27 Z1371 27),Z5362,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u108 Z2203 108),(R Z6726 u68 68),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u128 Z3299 128),Z7335,(R u128 Z3299 128),(R u128 Z3299 128)⟩⟩,⟨⟨Z776,Z4508,Z776,Z776⟩,⟨Z1522,(R Z5986 u68 68),Z1522,Z1522⟩,⟨(R u121 Z2516 121),(R Z6840 u68 68),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3509,(R Z7534 u99 99),Z3509,Z3509⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3575,(R (R (R Z7597 u21 21) u85 85) u99 99),(R u65 Z22 65)⟩,⟨(R u72 Z814 72),Z4588,(R u72 Z814 72),(R u72 Z814 72)⟩,⟨Z1543,Z6034,Z1543,Z1543⟩,⟨(R Z2616 u52 52),Z6903,(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨Z317,Z3778,Z317,Z317⟩,⟨(R u116 Z1022 116),(R Z4988 u124 124),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1761,Z6253,Z1761,Z1761⟩,⟨(R u54 Z2862 54),(R Z7059 u99 99),(R u54 Z2862 54),(R u54 Z2862 54)⟩⟩,⟨⟨Z512,Z4132,Z512,Z512⟩,⟨(R Z1225 u8 8),Z5188,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2011,Z6493,Z2011,Z2011⟩,⟨(R (R (R Z3077 u44 44) u52 52) u64 64),Z7213,(R (R (R Z3077 u44 44) u52 52) u64 64),(R (R (R Z3077 u44 44) u52 52) u64 64)⟩⟩,⟨⟨Z709,Z4336,Z709,Z709⟩,⟨(R u27 Z1396 27),(R Z5493 u112 112),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u110 (R u101 Z2310 101) 110),(R Z6759 u68 68),(R u110 (R u101 Z2310 101) 110),(R u110 (R u101 Z2310 101) 110)⟩,⟨Z3359,Z7409,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3618,(R Z7688 u99 99),(R u1 Z38 1)⟩,⟨Z894,(R Z4652 u112 112),Z894,Z894⟩,⟨(R u27 Z1570 27),(R Z6066 u99 99),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u116 Z2696 116),Z6935,(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨(R u72 Z395 72),Z3820,(R u72 Z395 72),(R u72 Z395 72)⟩,⟨(R u54 Z1115 54),Z5071,(R u54 Z1115 54),(R u54 Z1115 54)⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z6314 u99 99),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u57 Z2915 57),(R Z7086 u99 99),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z570,(R Z4178 u124 124),Z570,Z570⟩,⟨Z1254,Z5247,Z1254,Z1254⟩,⟨Z2112,(R Z6571 u99 99),Z2112,Z2112⟩,⟨(R u121 Z3149 121),Z7249,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z735,Z4400,Z735,Z735⟩,⟨Z1450,(R (R Z5735 u112 112) u124 124),Z1450,Z1450⟩,⟨Z2385,(R (R Z6784 u68 68) u99 99),Z2385,Z2385⟩,⟨Z3415,Z7442,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3663,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z926,Z4692,Z926,Z926⟩,⟨Z1617,Z6124,Z1617,Z1617⟩,⟨(R u54 Z2764 54),(R (R Z6963 u21 21) u85 85),(R u54 Z2764 54),(R u54 Z2764 54)⟩⟩,⟨⟨(R u65 Z437 65),Z3860,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1158,(R Z5095 u112 112),Z1158,Z1158⟩,⟨(R u101 Z1895 101),Z6369,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u121 Z2942 121),Z7123,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z628,(R Z4244 u124 124),Z628,Z628⟩,⟨Z1344,Z5327,Z1344,Z1344⟩,⟨(R u108 Z2158 108),Z6624,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R Z3234 u64 64),Z7312,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z759,(R Z4460 u124 124),Z759,Z759⟩,⟨Z1506,(R Z5964 u68 68),Z1506,Z1506⟩,⟨(R Z2432 u112 112),(R (R (R Z6810 u21 21) u68 68) u85 85),(R Z2432 u112 112),(R Z2432 u112 112)⟩,⟨Z3469,(R (R Z7499 u21 21) u85 85),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3719,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u91 Z971 91),Z4921,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u128 Z1652 128),Z6190,(R u128 Z1652 128),(R u128 Z1652 128)⟩,⟨Z2824,(R Z7007 u99 99),Z2824,Z2824⟩⟩,⟨⟨Z484,Z3884,Z484,Z484⟩,⟨(R Z1197 u85 85),(R Z5141 u112 112),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u37 Z1959 37),(R (R Z6419 u21 21) u85 85),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u121 Z2977 121),Z7186,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z674,Z4296,Z674,Z674⟩,⟨(R u91 Z1379 91),(R (R Z5400 u112 112) u124 124),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2258 108),(R Z6733 u68 68),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u128 (R (R Z3313 u112 112) u124 124) 128),(R Z7353 u99 99),(R u128 (R (R Z3313 u112 112) u124 124) 128),(R u128 (R (R Z3313 u112 112) u124 124) 128)⟩⟩,⟨⟨Z781,(R Z4528 u112 112),Z781,Z781⟩,⟨Z1527,(R Z5992 u68 68),Z1527,Z1527⟩,⟨(R u54 Z2547 54),(R (R Z6851 u68 68) u99 99),(R u54 Z2547 54),(R u54 Z2547 54)⟩,⟨Z3515,Z7559,Z3515,Z3515⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3543,(R (R Z7573 u21 21) u85 85),(R u1 Z6 1)⟩,⟨Z793,(R Z4544 u124 124),Z793,Z793⟩,⟨Z1532,(R Z5999 u68 68),Z1532,Z1532⟩,⟨(R u116 Z2570 116),Z6884,(R u116 Z2570 116),(R u116 Z2570 116)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3741,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z989,Z4927,Z989,Z989⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6201,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2841,Z7039,Z2841,Z2841⟩⟩,⟨⟨Z497,Z4072,Z497,Z497⟩,⟨Z1202,(R Z5162 u124 124),Z1202,Z1202⟩,⟨(R u37 Z1970 37),Z6453,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2982 121),Z7192,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z683,Z4305,Z683,Z683⟩,⟨(R u91 Z1384 91),Z5431,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R (R u108 Z2274 108) u112 112) u124 124),(R Z6738 u68 68),(R (R (R u108 Z2274 108) u112 112) u124 124),(R (R (R u108 Z2274 108) u112 112) u124 124)⟩,⟨Z3319,(R Z7365 u99 99),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3591,(R (R Z7625 u21 21) u85 85),(R u65 Z27 65)⟩,⟨Z830,Z4608,Z830,Z830⟩,⟨Z1548,Z6044,Z1548,Z1548⟩,⟨(R u116 Z2674 116),Z6909,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨(R u72 Z331 72),Z3787,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R Z1036 u68 68),(R (R Z5039 u112 112) u124 124),(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨Z1787,Z6262,Z1787,Z1787⟩,⟨(R u128 (R u116 Z2890 116) 128),(R (R Z7069 u21 21) u85 85),(R u128 (R u116 Z2890 116) 128),(R u128 (R u116 Z2890 116) 128)⟩⟩,⟨⟨(R u27 Z529 27),Z4148,(R u27 Z529 27),(R u27 Z529 27)⟩,⟨(R u72 Z1235 72),(R Z5205 u124 124),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R (R Z2035 u8 8) u38 38),(R Z6534 u99 99),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u57 Z3112 57),(R (R Z7219 u21 21) u85 85),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z714,Z4356,Z714,Z714⟩,⟨(R u27 Z1401 27),Z5599,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2322 101),(R Z6768 u68 68),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3378,(R (R Z7415 u21 21) u85 85),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3635,(R Z7733 u99 99),(R u1 Z43 1)⟩,⟨Z906,(R Z4668 u112 112),Z906,Z906⟩,⟨(R u91 Z1585 91),Z6084,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u54 (R u37 Z2703 37) 54),(R (R Z6946 u21 21) u85 85),(R u54 (R u37 Z2703 37) 54),(R u54 (R u37 Z2703 37) 54)⟩⟩,⟨⟨(R u72 Z403 72),Z3830,(R u72 Z403 72),(R u72 Z403 72)⟩,⟨Z1138,Z5077,Z1138,Z1138⟩,⟨(R u37 Z1878 37),Z6343,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u57 Z2925 57),(R (R Z7097 u21 21) u85 85),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R Z588 u44 44),Z4204,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5270 u112 112),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R (R Z2140 u44 44) u46 46),(R Z6584 u99 99),(R (R Z2140 u44 44) u46 46),(R (R Z2140 u44 44) u46 46)⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7263 u99 99),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z745,Z4420,Z745,Z745⟩,⟨(R Z1494 u85 85),(R Z5783 u124 124),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2392,(R Z6794 u68 68),Z2392,Z2392⟩,⟨Z3436,(R Z7453 u99 99),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3690,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z932,(R Z4710 u124 124),Z932,Z932⟩,⟨(R Z1630 u64 64),(R Z6134 u99 99),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u54 (R Z2776 u38 38) 54),Z6974,(R u54 (R Z2776 u38 38) 54),(R u54 (R Z2776 u38 38) 54)⟩⟩,⟨⟨Z455,Z3866,Z455,Z455⟩,⟨Z1173,(R Z5108 u112 112),Z1173,Z1173⟩,⟨(R u101 Z1901 101),(R (R Z6405 u21 21) u85 85),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u57 Z2947 57),(R Z7140 u99 99),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z642,Z4260,Z642,Z642⟩,⟨Z1354,Z5341,Z1354,Z1354⟩,⟨Z2170,(R Z6717 u68 68),Z2170,Z2170⟩,⟨(R u128 Z3245 128),(R (R (R Z7323 u21 21) u85 85) u99 99),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨Z768,Z4480,Z768,Z768⟩,⟨Z1511,(R Z5975 u68 68),Z1511,Z1511⟩,⟨(R (R (R Z2458 u44 44) u46 46) u64 64),(R Z6821 u68 68),(R (R (R Z2458 u44 44) u46 46) u64 64),(R (R (R Z2458 u44 44) u46 46) u64 64)⟩,⟨Z3479,Z7512,Z3479,Z3479⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3550,(R (R Z7580 u21 21) u85 85),(R u1 Z11 1)⟩,⟨(R Z801 u8 8),Z4560,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1536,(R Z6011 u68 68),Z1536,Z1536⟩,⟨(R u116 Z2582 116),Z6889,(R u116 Z2582 116),(R u116 Z2582 116)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3760,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1001,Z4935,Z1001,Z1001⟩,⟨Z1712,Z6226,Z1712,Z1712⟩,⟨Z2853,Z7043,Z2853,Z2853⟩⟩,⟨⟨Z504,Z4098,Z504,Z504⟩,⟨Z1208,Z5171,Z1208,Z1208⟩,⟨(R u37 Z1974 37),(R Z6458 u99 99),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7200,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u110 Z701 110),Z4316,(R u110 Z701 110),(R u110 Z701 110)⟩,⟨(R u91 Z1389 91),Z5452,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u37 Z2290 37),(R Z6750 u68 68),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3337,Z7390,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3602,Z7647,(R u65 Z31 65)⟩,⟨(R u65 Z859 65),(R Z4624 u112 112),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1554 27),(R (R Z6052 u21 21) u85 85),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u116 Z2683 116),(R (R Z6919 u21 21) u85 85),(R u116 Z2683 116),(R u116 Z2683 116)⟩⟩,⟨⟨(R u72 Z382 72),Z3810,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R u54 Z1108 54),Z5062,(R u54 Z1108 54),(R u54 Z1108 54)⟩,⟨Z1818,Z6295,Z1818,Z1818⟩,⟨(R u128 Z2894 128),(R Z7073 u99 99),(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u91 Z548 91),Z4156,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u72 Z1239 72),Z5214,(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R Z2058 u112 112),Z6550,(R Z2058 u112 112),(R Z2058 u112 112)⟩,⟨(R u57 Z3124 57),(R Z7229 u99 99),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z718,Z4372,Z718,Z718⟩,⟨(R u91 Z1421 91),(R Z5636 u112 112),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R (R u110 Z2377 110) u112 112),(R Z6774 u68 68),(R (R u110 Z2377 110) u112 112),(R (R u110 Z2377 110) u112 112)⟩,⟨Z3385,(R Z7425 u99 99),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3642,Z7746,(R u65 Z67 65)⟩,⟨Z911,Z4678,Z911,Z911⟩,⟨(R u91 Z1592 91),Z6106,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u101 Z2738 101),Z6951,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u1 Z408 1),Z3840,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1145 u85 85) u118 118),Z5086,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R (R u37 Z1888 37) u38 38),Z6356,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u121 Z2931 121),(R (R Z7105 u21 21) u85 85),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u108 Z598 108),Z4220,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1307,(R Z5300 u124 124),Z1307,Z1307⟩,⟨(R u108 Z2147 108),Z6609,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u128 (R u110 Z3196 110) 128),(R (R Z7294 u21 21) u85 85),(R u128 (R u110 Z3196 110) 128),(R u128 (R u110 Z3196 110) 128)⟩⟩,⟨⟨Z749,Z4436,Z749,Z749⟩,⟨(R Z1499 u85 85),(R Z5953 u68 68),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2401,(R Z6798 u68 68),Z2401,Z2401⟩,⟨Z3446,Z7466,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u99 99),Z3696,(R (R Z139 u68 68) u99 99),(R (R Z139 u68 68) u99 99)⟩,⟨Z936,(R Z4724 u124 124),Z936,Z936⟩,⟨(R u128 Z1642 128),Z6162,(R u128 Z1642 128),(R u128 Z1642 128)⟩,⟨Z2806,(R Z6983 u99 99),Z2806,Z2806⟩⟩,⟨⟨Z471,Z3875,Z471,Z471⟩,⟨Z1182,Z5116,Z1182,Z1182⟩,⟨(R u101 Z1932 101),(R (R Z6410 u21 21) u85 85),(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R u57 Z2951 57),Z7165,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z666,Z4271,Z666,Z666⟩,⟨Z1358,Z5352,Z1358,Z1358⟩,⟨(R Z2194 u44 44),(R Z6721 u68 68),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨Z3263,Z7332,Z3263,Z3263⟩⟩,⟨⟨Z773,Z4496,Z773,Z773⟩,⟨Z1516,(R (R (R Z5980 u21 21) u68 68) u85 85),Z1516,Z1516⟩,⟨(R u57 Z2490 57),(R (R Z6830 u68 68) u99 99),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3491,Z7526,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3569,(R (R Z7589 u21 21) u85 85),(R u65 Z19 65)⟩,⟨(R u72 Z808 72),Z4576,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨Z1540,(R Z6023 u68 68),Z1540,Z1540⟩,⟨Z2594,Z6896,Z2594,Z2594⟩⟩,⟨⟨(R u72 Z287 72),Z3774,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R Z1014 u52 52),(R Z4959 u112 112),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R Z1737 u38 38),Z6248,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2857,Z7056,Z2857,Z2857⟩⟩,⟨⟨Z509,Z4116,Z509,Z509⟩,⟨Z1216,(R Z5180 u124 124),Z1216,Z1216⟩,⟨(R u101 Z1998 101),Z6476,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7206 u99 99),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u110 Z706 110),Z4327,(R u110 Z706 110),(R u110 Z706 110)⟩,⟨(R u91 Z1393 91),(R Z5481 u112 112),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2299 u46 46),(R Z6754 u68 68),(R Z2299 u46 46),(R Z2299 u46 46)⟩,⟨Z3352,Z7401,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z35,Z3614,(R Z7658 u99 99),Z35⟩,⟨Z885,Z4644,Z885,Z885⟩,⟨(R u27 Z1564 27),Z6062,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u116 Z2692 116),Z6924,(R u116 Z2692 116),(R u116 Z2692 116)⟩⟩,⟨⟨(R u72 Z389 72),Z3816,(R u72 Z389 72),(R u72 Z389 72)⟩,⟨Z1112,Z5067,Z1112,Z1112⟩,⟨Z1831,Z6309,Z1831,Z1831⟩,⟨(R u116 Z2904 116),Z7083,(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨(R u91 Z558 91),Z4168,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u72 Z1246 72),Z5236,(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨(R u57 Z2076 57),Z6564,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u121 Z3138 121),(R Z7239 u99 99),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z729,Z4388,Z729,Z729⟩,⟨(R u91 Z1426 91),(R Z5691 u112 112),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R (R u110 Z2381 110) u112 112),(R Z6781 u68 68),(R (R u110 Z2381 110) u112 112),(R (R u110 Z2381 110) u112 112)⟩,⟨Z3401,Z7434,Z3401,Z3401⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3654,(R Z7789 u99 99),(R u65 Z71 65)⟩,⟨Z921,Z4686,Z921,Z921⟩,⟨Z1606,(R (R Z6120 u21 21) u85 85),Z1606,Z1606⟩,⟨(R u54 Z2757 54),(R (R Z6960 u21 21) u85 85),(R u54 Z2757 54),(R u54 Z2757 54)⟩⟩,⟨⟨(R u1 Z424 1),Z3854,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1154,Z5090,Z1154,Z1154⟩,⟨(R u101 Z1892 101),Z6364,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u121 Z2939 121),Z7116,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z612 u68 68),Z4232,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨Z1329,Z5316,Z1329,Z1329⟩,⟨(R u110 (R u108 Z2155 108) 110),Z6621,(R u110 (R u108 Z2155 108) 110),(R u110 (R u108 Z2155 108) 110)⟩,⟨Z3211,(R (R Z7307 u21 21) u85 85),Z3211,Z3211⟩⟩,⟨⟨Z755,Z4448,Z755,Z755⟩,⟨Z1503,(R Z5958 u68 68),Z1503,Z1503⟩,⟨(R Z2429 u112 112),(R (R (R Z6807 u21 21) u68 68) u85 85),(R Z2429 u112 112),(R Z2429 u112 112)⟩,⟨Z3463,(R (R (R Z7492 u21 21) u85 85) u99 99),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3713,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u27 Z951 27),Z4908,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R u128 Z1648 128),(R (R Z6182 u21 21) u85 85),(R u128 Z1648 128),(R u128 Z1648 128)⟩,⟨Z2813,Z6999,Z2813,Z2813⟩⟩,⟨⟨Z480,Z3881,Z480,Z480⟩,⟨Z1194,(R Z5135 u124 124),Z1194,Z1194⟩,⟨(R u101 Z1938 101),(R (R (R Z6415 u21 21) u85 85) u99 99),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u57 Z2955 57),Z7178,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z671,(R Z4288 u112 112),Z671,Z671⟩,⟨(R u27 Z1372 27),(R Z5370 u124 124),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R Z2222 u99 99),(R Z6729 u68 68),(R Z2222 u99 99),(R Z2222 u99 99)⟩,⟨(R u128 Z3305 128),Z7341,(R u128 Z3305 128),(R u128 Z3305 128)⟩⟩,⟨⟨Z777,Z4512,Z777,Z777⟩,⟨Z1523,(R Z5989 u68 68),Z1523,Z1523⟩,⟨(R u121 Z2529 121),(R Z6843 u68 68),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3510,(R Z7537 u99 99),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3577,(R (R (R Z7600 u21 21) u85 85) u99 99),(R u65 Z23 65)⟩,⟨Z815,(R Z4596 u112 112),Z815,Z815⟩,⟨Z1544,Z6036,Z1544,Z1544⟩,⟨(R Z2618 u52 52),(R (R Z6904 u21 21) u85 85),(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨(R Z322 u8 8),Z3780,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1026,Z5003,Z1026,Z1026⟩,⟨Z1762,Z6254,Z1762,Z1762⟩,⟨(R u54 Z2863 54),Z7060,(R u54 Z2863 54),(R u54 Z2863 54)⟩⟩,⟨⟨(R u27 Z515 27),Z4134,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R Z1227 u8 8),Z5189,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2016,Z6494,Z2016,Z2016⟩,⟨Z3105,(R (R Z7215 u21 21) u85 85),Z3105,Z3105⟩⟩,⟨⟨(R u110 Z710 110),(R Z4344 u112 112),(R u110 Z710 110),(R u110 Z710 110)⟩,⟨(R u27 Z1397 27),(R Z5539 u124 124),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u110 (R u101 Z2311 101) 110),(R Z6762 u68 68),(R u110 (R u101 Z2311 101) 110),(R u110 (R u101 Z2311 101) 110)⟩,⟨Z3372,(R (R Z7411 u21 21) u85 85),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3619,Z7695,(R u1 Z39 1)⟩,⟨Z896,(R Z4656 u112 112),Z896,Z896⟩,⟨(R u27 Z1571 27),(R Z6068 u99 99),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R (R u116 Z2697 116) u124 124),Z6936,(R (R u116 Z2697 116) u124 124),(R (R u116 Z2697 116) u124 124)⟩⟩,⟨⟨(R u72 Z399 72),Z3823,(R u72 Z399 72),(R u72 Z399 72)⟩,⟨(R Z1116 u21 21),Z5072,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R u108 Z1855 108),(R Z6316 u99 99),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u57 Z2916 57),Z7087,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z576,(R Z4180 u124 124),Z576,Z576⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5251 u112 112),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2117,(R Z6572 u99 99),Z2117,Z2117⟩,⟨Z3155,Z7252,Z3155,Z3155⟩⟩,⟨⟨Z738,Z4404,Z738,Z738⟩,⟨Z1457,(R Z5736 u112 112),Z1457,Z1457⟩,⟨Z2386,(R Z6785 u68 68),Z2386,Z2386⟩,⟨Z3417,(R Z7444 u99 99),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3666,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z927,Z4696,Z927,Z927⟩,⟨Z1618,Z6126,Z1618,Z1618⟩,⟨(R u54 Z2766 54),(R (R Z6966 u21 21) u85 85),(R u54 Z2766 54),(R u54 Z2766 54)⟩⟩,⟨⟨(R u65 Z441 65),Z3861,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1167,(R Z5099 u124 124),Z1167,Z1167⟩,⟨(R u101 Z1896 101),Z6371,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u121 Z2943 121),(R Z7128 u99 99),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z631,Z4248,Z631,Z631⟩,⟨Z1347,Z5328,Z1347,Z1347⟩,⟨(R u108 Z2159 108),Z6682,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R Z3236 u64 64),Z7315,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z760,Z4464,Z760,Z760⟩,⟨Z1507,(R Z5966 u68 68),Z1507,Z1507⟩,⟨(R Z2433 u112 112),(R (R (R Z6813 u21 21) u68 68) u85 85),(R Z2433 u112 112),(R Z2433 u112 112)⟩,⟨Z3470,Z7502,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3721,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u91 Z977 91),Z4922,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1653,Z6194,Z1653,Z1653⟩,⟨Z2827,Z7011,Z2827,Z2827⟩⟩,⟨⟨Z485,Z3885,Z485,Z485⟩,⟨(R Z1198 u85 85),Z5144,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u37 Z1960 37),(R (R Z6420 u21 21) u85 85),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u121 Z2978 121),Z7188,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z676,Z4300,Z676,Z676⟩,⟨(R u91 Z1380 91),(R Z5401 u112 112),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2264 108),(R Z6734 u68 68),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u128 (R Z3314 u112 112) 128),Z7354,(R u128 (R Z3314 u112 112) 128),(R u128 (R Z3314 u112 112) 128)⟩⟩,⟨⟨Z783,Z4530,Z783,Z783⟩,⟨Z1528,(R (R Z5994 u68 68) u99 99),Z1528,Z1528⟩,⟨(R u54 Z2558 54),(R (R Z6854 u68 68) u99 99),(R u54 Z2558 54),(R u54 Z2558 54)⟩,⟨Z3531,(R (R Z7567 u21 21) u85 85),Z3531,Z3531⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33814 ok33814)
