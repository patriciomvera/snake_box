import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s38662 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3252619) (lf 84671790792716) (lf 57349)) (node (lf 8191210140627843104918) (lf 1144006673658003496) (lf 8781650068370359042084) (lf 8191210140627843104918)) (node (lf 16979959965) (lf 9150666008041444212760) (lf 16979959965) (lf 16979959965)) (node (lf 7584145509) (lf 720654009127665678) (lf 7584145509) (lf 7584145509))) (node (node (lf 92919001325703) (lf 3522871) (lf 84671925010446) (lf 92919001325703)) (node (lf 6912532515) (lf 116561655455828) (lf 6912532515) (lf 6912532515)) (node (lf 12027736550504854511622) (lf 8412526037910170271784) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 110621361578709332567834670) (lf 12013797408) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 99516071190675) (lf 3482023) (lf 8707583860102396117012) (lf 99516071190675)) (node (lf 105015240155279) (lf 131951596797976) (lf 105015240155279) (lf 105015240155279)) (node (lf 121510330785941) (lf 810743596881182766) (lf 121510330785941) (lf 121510330785941)) (node (lf 8389566549) (lf 129754385449030) (lf 8389566549) (lf 8389566549))) (node (node (lf 6862900449933387776138) (lf 878287699444989976) (lf 1071941381092065306) (lf 6862900449933387776138)) (node (lf 516119) (lf 126455917625396) (lf 516119) (lf 516119)) (node (lf 1135028616763637916) (lf 135798813253640) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 17249050845) (lf 8117261021547782684680) (lf 17249050845) (lf 17249050845)))) (node (node (node (lf 1597575) (lf 3244301) (lf 90169349013516) (lf 1597575)) (node (lf 87046201075363972919820312) (lf 1144021519279570988) (lf 122060555403356) (lf 87046201075363972919820312)) (node (lf 8523341855) (lf 9150368772665060474908) (lf 8523341855) (lf 8523341855)) (node (lf 7315742819) (lf 1062947927880466446) (lf 7315742819) (lf 7315742819))) (node (node (lf 1171595) (lf 3162439) (lf 90169483231246) (lf 1171595)) (node (lf 26940786647049) (lf 1080980471888609364) (lf 26940786647049) (lf 26940786647049)) (node (lf 1794243) (lf 1080956277062631464) (lf 1794243) (lf 1794243)) (node (lf 9372022478413690945710) (lf 12013830180) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 5838725143) (lf 3219847) (lf 130851816718356) (lf 5838725143)) (node (lf 62126769446959) (lf 136349911810076) (lf 62126769446959) (lf 62126769446959)) (node (lf 14430052505) (lf 1026919677798645812) (lf 14430052505) (lf 14430052505)) (node (lf 1040503) (lf 1071978765091717214) (lf 1040503) (lf 1040503))) (node (node (lf 88521223397525) (lf 1035911486507892760) (lf 8707601881097975398432) (lf 88521223397525)) (node (lf 9076653869361316282518) (lf 1638496) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 140202699579551) (lf 9127223304) (lf 140202699579551) (lf 140202699579551)) (node (lf 9445881521099734106334) (lf 8191093033839028895752) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 2483200005) (lf 3490073) (lf 8117360102938608271372) (lf 2483200005)) (node (lf 15235063971) (lf 107214464090164) (lf 8781641067768174051376) (lf 15235063971)) (node (lf 11806208975238511067168) (lf 8855473069064303984668) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 68727060930605) (lf 81371846983700) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9961593097067773902854) (lf 3424599) (lf 8117360104038119899150) (lf 9961593097067773902854)) (node (lf 828759099802173604) (lf 126453166162016) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 7449862223) (lf 6641611587432091074604) (lf 7449862223) (lf 7449862223)) (node (lf 141303419363505) (lf 11811577904) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10330428900450345598996) (lf 10470121500) (lf 8707863083279293595668) (lf 10330428900450345598996)) (node (lf 132503030833321) (lf 98967321215016) (lf 132503030833321) (lf 132503030833321)) (node (lf 6241869851) (lf 125357748158560) (lf 6241869851) (lf 6241869851)) (node (lf 8389615675) (lf 630578719320277000) (lf 8389615675) (lf 8389615675))) (node (node (lf 10537312397) (lf 109961632899100) (lf 999887084515278880) (lf 10537312397)) (node (lf 12953526441) (lf 16643981408) (lf 12953526441) (lf 12953526441)) (node (lf 7181475939) (lf 1153019920025387016) (lf 7181475939) (lf 7181475939)) (node (lf 70926889590897) (lf 990866690986786824) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 4764852231) (lf 3457321) (lf 9445732841830971326476) (lf 4764852231)) (node (lf 125905692598437) (lf 1135009370007896122) (lf 8781713149551467921500) (lf 125905692598437)) (node (lf 141300197695665) (lf 6420241649148895789096) (lf 141300197695665) (lf 141300197695665)) (node (lf 9298240007368016167116) (lf 84667093377050) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 14161191059) (lf 3490145) (lf 9445795893325266255886) (lf 14161191059)) (node (lf 11611185293) (lf 1135033559263707238) (lf 11611185293) (lf 11611185293)) (node (lf 5839167571) (lf 954857685445673004) (lf 5839167571) (lf 5839167571)) (node (lf 2056439) (lf 17180917811) (lf 2056439) (lf 2056439))) (node (node (lf 10805780617) (lf 1638539) (lf 8781388854094412939290) (lf 10805780617)) (node (lf 1466531) (lf 117659287601196) (lf 1466531) (lf 1466531)) (node (lf 51133398294557) (lf 1144040757645852768) (lf 51133398294557) (lf 51133398294557)) (node (lf 70926889558109) (lf 8781289765007005958152) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 88521357615247) (lf 864777999202385950) (lf 129753378816036) (lf 88521357615247)) (node (lf 12953542813) (lf 6198808653873847435288) (lf 12953542813) (lf 12953542813)) (node (lf 130307497681061) (lf 990890333708189708) (lf 130307497681061) (lf 130307497681061)) (node (lf 141304359002305) (lf 6493893502061884063756) (lf 141304359002305) (lf 141304359002305))))) (node (node (node (node (lf 286727) (lf 3416479) (lf 8191048000041778364428) (lf 286727)) (node (lf 1318945) (lf 109964250415148) (lf 9445804912619148918820) (lf 1318945)) (node (lf 1135012671697289372) (lf 6420223628153316507676) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 7584145449) (lf 806234502782550030) (lf 7584145449) (lf 7584145449))) (node (node (lf 110511187370117) (lf 3522875) (lf 8191048001141289992206) (lf 110511187370117)) (node (lf 11342766215) (lf 125357748478052) (lf 11342766215) (lf 11342766215)) (node (lf 647179) (lf 9150449844055423057960) (lf 647179) (lf 647179)) (node (lf 140203907735787) (lf 87965628260384) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 117108525703317) (lf 3473779) (lf 6493992585651732906004) (lf 117108525703317)) (node (lf 131404458745999) (lf 92369446043676) (lf 131404458745999) (lf 131404458745999)) (node (lf 134705007206549) (lf 1026930677881012270) (lf 134705007206549) (lf 134705007206549)) (node (lf 7852433461) (lf 140749501890630) (lf 7852433461) (lf 7852433461))) (node (node (lf 8043618172539877081226) (lf 878297595049787416) (lf 8781641055673546145818) (lf 8043618172539877081226)) (node (lf 1515687) (lf 116560715481146) (lf 1515687) (lf 1515687)) (node (lf 53332690034775) (lf 16576462899) (lf 53332690034775) (lf 53332690034775)) (node (lf 16980484317) (lf 9445426594857286320136) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 1335443) (lf 3162383) (lf 8191093036038052151308) (lf 1335443)) (node (lf 88521357631641) (lf 963865987097739310) (lf 129757271130206) (lf 88521357631641)) (node (lf 17114341567) (lf 109961632546844) (lf 17114341567) (lf 17114341567)) (node (lf 13355992209000642732130) (lf 1153057303823384590) (lf 13355992209000642732130) (lf 13355992209000642732130))) (node (node (lf 1206988890263601156) (lf 3342663) (lf 8191093037137563779086) (lf 1206988890263601156)) (node (lf 3825606697) (lf 1144030866671910996) (lf 3825606697) (lf 3825606697)) (node (lf 1925259) (lf 8486529186987256873000) (lf 1925259) (lf 1925259)) (node (lf 62129856946225) (lf 90164651515940) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 14429659287) (lf 3441021) (lf 8191147083631627206676) (lf 14429659287)) (node (lf 62126769446953) (lf 94568603549726) (lf 62126769446953) (lf 62126769446953)) (node (lf 16711852185) (lf 9371972909123995729972) (lf 16711852185) (lf 16711852185)) (node (lf 2089207) (lf 1153051255569743923) (lf 2089207) (lf 2089207))) (node (node (lf 86322065875085) (lf 1134990678310223896) (lf 10737991712) (lf 86322065875085)) (node (lf 3825639449) (lf 16913072252) (lf 3825639449) (lf 3825639449)) (node (lf 1144036915530023070) (lf 806241099449761800) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 9408965512754617893054) (lf 96766150443016) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 10000343173) (lf 3244315) (lf 9445525676248111906828) (lf 10000343173)) (node (lf 55528357437477) (lf 1080971125033140276) (lf 999920069864292422) (lf 55528357437477)) (node (lf 12953575601) (lf 9372062967922403770396) (lf 12953575601) (lf 12953575601)) (node (lf 13429788193594314407980) (lf 1112518860265586708) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 96217938911367) (lf 3244381) (lf 990869989521670158) (lf 96217938911367)) (node (lf 828759099802157192) (lf 136348770959456) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 1958095) (lf 8412499018511429255212) (lf 1958095) (lf 1958095)) (node (lf 16175177905) (lf 573491) (lf 16175177905) (lf 16175177905))) (node (node (lf 84122774184073) (lf 11274616843) (lf 9445795896623801139220) (lf 84122774184073)) (node (lf 8855301943827497320616) (lf 117659019165736) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14832853203) (lf 1080989268317175908) (lf 14832853203) (lf 14832853203)) (node (lf 16980599019) (lf 8781280757807751200776) (lf 16980599019) (lf 16980599019))) (node (node (lf 8117288054694580748428) (lf 963877533110681628) (lf 8191345248612301635616) (lf 8117288054694580748428)) (node (lf 16711622825) (lf 131956697071716) (lf 16711622825) (lf 16711622825)) (node (lf 15772475619) (lf 1112470481216372748) (lf 15772475619) (lf 15772475619)) (node (lf 70926889525313) (lf 1152996279988043784) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 10134560903) (lf 3244337) (lf 5682263785514463297550) (lf 10134560903)) (node (lf 99517413499013) (lf 954870336271843392) (lf 9445804944504986124382) (lf 99517413499013)) (node (lf 1728707) (lf 8412490009113151242280) (lf 1728707) (lf 1728707)) (node (lf 9298226494919463764140) (lf 1112510064575086618) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1220629) (lf 3178861) (lf 84672327663636) (lf 1220629)) (node (lf 1062946280693858444) (lf 1135039060579942512) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14698602707) (lf 1035922479141093420) (lf 14698602707) (lf 14698602707)) (node (lf 2056419) (lf 96765009772592) (lf 2056419) (lf 2056419))) (node (node (lf 1269787) (lf 1138784) (lf 120956614574106) (lf 1269787)) (node (lf 11363716797751741530148) (lf 136350985551916) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 68725987057693) (lf 1135043453861691488) (lf 68725987057693) (lf 68725987057693)) (node (lf 14020102025499227619420) (lf 81372987424776) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 122606352326807) (lf 86870747512862) (lf 8117360116132747804708) (lf 122606352326807)) (node (lf 12550774941) (lf 6420241640352802766872) (lf 12550774941) (lf 12550774941)) (node (lf 129757741858980) (lf 1062947927746248716) (lf 129757741858980) (lf 129757741858980)) (node (lf 141304224751857) (lf 5903624713299868942348) (lf 141304224751857) (lf 141304224751857))))) (node (node (node (node (lf 1106053) (lf 3178761) (lf 6051252709085342334988) (lf 1106053)) (node (lf 53328528793625) (lf 1026915282369413164) (lf 129754184122416) (lf 53328528793625)) (node (lf 4362592303) (lf 8486258964412544385052) (lf 4362592303) (lf 4362592303)) (node (lf 8120999977) (lf 16577052686) (lf 8120999977) (lf 8120999977))) (node (node (lf 900812293645844612) (lf 3440961) (lf 6051252710184853962766) (lf 900812293645844612)) (node (lf 11745419399) (lf 138551888470140) (lf 11745419399) (lf 11745419399)) (node (lf 1679555) (lf 1035937876733116456) (lf 1679555) (lf 1679555)) (node (lf 140203907735759) (lf 1112511164489383968) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 7822122132367603810436) (lf 3375481) (lf 8707601874500905631764) (lf 7822122132367603810436)) (node (lf 1071961176731410574) (lf 105563585773596) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 12618104422856248672278) (lf 1144024268192858158) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712114357) (lf 1112511168515915868) (lf 16712114357) (lf 16712114357))) (node (node (lf 51129505521691) (lf 878307490654584856) (lf 9445732849527552720922) (lf 51129505521691)) (node (lf 1466535) (lf 13423345728) (lf 1466535) (lf 1466535)) (node (lf 69825498701855) (lf 806222407751811080) (lf 69825498701855) (lf 69825498701855)) (node (lf 115457138711704186634747966) (lf 720650711867850760) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 1089541) (lf 3293455) (lf 96766418878476) (lf 1089541)) (node (lf 864779649745649816) (lf 1080959577409585198) (lf 140753327095916) (lf 864779649745649816)) (node (lf 12819226783) (lf 963856088607408156) (lf 12819226783) (lf 12819226783)) (node (lf 16040943843) (lf 1112477078823108628) (lf 16040943843) (lf 16040943843))) (node (node (lf 774704907278172292) (lf 3260747) (lf 96766553096206) (lf 774704907278172292)) (node (lf 97318121824421) (lf 1035945571368353878) (lf 97318121824421) (lf 97318121824421)) (node (lf 1679501) (lf 8855473075661373751336) (lf 1679501) (lf 1679501)) (node (lf 8657969261) (lf 999897534573559844) (lf 8657969261) (lf 8657969261))) (node (node (lf 14429708439) (lf 3408255) (lf 999880487445512212) (lf 14429708439)) (node (lf 11216124835161333678124) (lf 10603986974) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 136353804877976) (lf 1116998268757999680) (lf 136353804877976) (lf 136353804877976)) (node (lf 13872528070710259515448) (lf 1153057310265835630) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 121506572230797) (lf 756690508633669660) (lf 130852622024736) (lf 121506572230797)) (node (lf 8120705081) (lf 138552693194836) (lf 8120705081) (lf 8120705081)) (node (lf 53332690051105) (lf 990866690986631176) (lf 53332690051105) (lf 53332690051105)) (node (lf 70927023841377) (lf 129751499767816) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 11074183301) (lf 3440927) (lf 1071933684510670860) (lf 11074183301)) (node (lf 88255274414891845003001860) (lf 1144021519816441908) (lf 1062971565098647622) (lf 88255274414891845003001860)) (node (lf 141300197744817) (lf 8855220868584682405918) (lf 141300197744817) (lf 141300197744817)) (node (lf 139104396091627) (lf 1153057304226037780) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 927837190347636870) (lf 3162463) (lf 1152999578522927118) (lf 927837190347636870)) (node (lf 59926672416781) (lf 139647305891936) (lf 59926672416781) (lf 59926672416781)) (node (lf 16040714383) (lf 7822230229749414133804) (lf 16040714383) (lf 16040714383)) (node (lf 958547) (lf 14765416540) (lf 958547) (lf 958547))) (node (node (lf 10268893321) (lf 13087637548) (lf 8117288053041151606810) (lf 10268893321)) (node (lf 1080969475564863656) (lf 131952670539816) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 16846151899) (lf 1117024662405972080) (lf 16846151899) (lf 16846151899)) (node (lf 17114816731) (lf 5903597689503081414664) (lf 17114816731) (lf 17114816731))) (node (node (lf 18144022421519) (lf 1035913685531148316) (lf 8707863089876363362336) (lf 18144022421519)) (node (lf 1414197357364863026) (lf 136354877866086) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 7315693667) (lf 1112477078286237708) (lf 7315693667) (lf 7315693667)) (node (lf 70926620958785) (lf 9445723832432693313544) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 747680011046158471) (lf 3391797) (lf 6493920524759159963662) (lf 747680011046158471)) (node (lf 8412526040113757855906) (lf 1026926277485690944) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 21744091140) (lf 9371720700947792756776) (lf 21744091140) (lf 21744091140)) (node (lf 62129856929839) (lf 1112518860668239898) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 46732801155093) (lf 3309933) (lf 8707556838504631844884) (lf 46732801155093)) (node (lf 34637904994319) (lf 1144050657881211000) (lf 34637904994319) (lf 34637904994319)) (node (lf 6241820755) (lf 8486529189186280128556) (lf 6241820755) (lf 6241820755)) (node (lf 1859763) (lf 1062947930162167856) (lf 1859763) (lf 1859763))) (node (node (lf 85232590957989897477251082) (lf 16107266160) (lf 140747824168986) (lf 85232590957989897477251082)) (node (lf 12416622741) (lf 13423198254) (lf 12416622741) (lf 12416622741)) (node (lf 12839492374438441861148) (lf 9150621013826612281444) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 17249050875) (lf 8191020976244990836744) (lf 17249050875) (lf 17249050875))) (node (node (lf 87421577519247) (lf 774711504212951080) (lf 990882084149575716) (lf 87421577519247)) (node (lf 12953493661) (lf 6641611576436974796824) (lf 12953493661) (lf 12953493661)) (node (lf 1892455) (lf 1153019920293822476) (lf 1892455) (lf 1892455)) (node (lf 1157564759124410608) (lf 666609715362562060) (lf 1157564759124410608) (lf 1157564759124410608))))) (node (node (node (node (lf 1597573) (lf 3293449) (lf 8117288045344570212364) (lf 1597573)) (node (lf 53330676293661) (lf 1080958477897957420) (lf 14898937926) (lf 53330676293661)) (node (lf 4228341791) (lf 8855211860285916020764) (lf 4228341791) (lf 4228341791)) (node (lf 1621361844068073512) (lf 990869989521514510) (lf 1621361844068073512) (lf 1621361844068073512))) (node (node (lf 106507) (lf 3227973) (lf 8191075022739054264334) (lf 106507)) (node (lf 1384489) (lf 116561319559252) (lf 1384489) (lf 1384489)) (node (lf 1695939) (lf 8412679160297501147176) (lf 1695939) (lf 1695939)) (node (lf 9372026984762366017710) (lf 1071944679626792992) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 7822230220957885309060) (lf 3473785) (lf 9932685332) (lf 7822230220957885309060)) (node (lf 26941189365801) (lf 10469769244) (lf 26941189365801) (lf 26941189365801)) (node (lf 14430150857) (lf 1144009971320225838) (lf 14430150857) (lf 14430150857)) (node (lf 16443547861) (lf 1112519964609069148) (lf 16443547861) (lf 16443547861))) (node (node (lf 18143888187405) (lf 963853892469833752) (lf 90170691190816) (lf 18143888187405)) (node (lf 2023615) (lf 136352327729216) (lf 2023615) (lf 2023615)) (node (lf 105784551419033653416149022) (lf 693629112828510216) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 141304358887647) (lf 90169080578056) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 73733) (lf 3277077) (lf 129751768203276) (lf 73733)) (node (lf 105563922088088) (lf 109963243511860) (lf 1062946276331012144) (lf 105563922088088)) (node (lf 35738356162593) (lf 1144000075715575836) (lf 35738356162593) (lf 35738356162593)) (node (lf 68726792478821) (lf 12013699092) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 7527046286980775231620) (lf 3424597) (lf 129751902421006) (lf 7527046286980775231620)) (node (lf 97318121808009) (lf 1135024766928781398) (lf 97318121808009) (lf 97318121808009)) (node (lf 1695823) (lf 9372026945722454507560) (lf 1695823) (lf 1695823)) (node (lf 141303419363565) (lf 1071955128611618852) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 13745439023113) (lf 3309953) (lf 8191345242015231868948) (lf 13745439023113)) (node (lf 132503030849709) (lf 138549069316126) (lf 132503030849709) (lf 132503030849709)) (node (lf 1794139) (lf 9298185939426093072448) (lf 1794139) (lf 1794139)) (node (lf 1153058410315284664) (lf 5903588682303826657288) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 121506840682645) (lf 878300893853155356) (lf 8191147090228696973344) (lf 121506840682645)) (node (lf 12953526453) (lf 138552827412566) (lf 12953526453) (lf 12953526453)) (node (lf 1585320401457348640) (lf 1112511162878771208) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 70927023808577) (lf 8117360100739585015816) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 1543577607) (lf 3277089) (lf 8781641047976964751372) (lf 1543577607)) (node (lf 99517145063587) (lf 954870335869190202) (lf 1153051255569743942) (lf 99517145063587)) (node (lf 12953460897) (lf 1080950779504492574) (lf 12953460897) (lf 12953460897)) (node (lf 132507057823917) (lf 10335182874) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1543675923) (lf 3342687) (lf 9445723835731228196878) (lf 1543675923)) (node (lf 130304007577765) (lf 1080989267981631588) (lf 130304007577765) (lf 130304007577765)) (node (lf 131955221430472) (lf 864785692898099244) (lf 131955221430472) (lf 131955221430472)) (node (lf 2056437) (lf 16577822828) (lf 2056437) (lf 2056437))) (node (node (lf 101715094446217) (lf 12483387450) (lf 738675005982015514) (lf 101715094446217)) (node (lf 417827) (lf 102266124582956) (lf 417827) (lf 417827)) (node (lf 9224371956933029675162) (lf 1117018059967332448) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9372081034554964132026) (lf 639585918575034376) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 52228882915343) (lf 1144000076588236828) (lf 96768029491236) (lf 52228882915343)) (node (lf 16845856923) (lf 139654083887216) (lf 16845856923) (lf 16845856923)) (node (lf 7315693605) (lf 16577036300) (lf 7315693605) (lf 7315693605)) (node (lf 116061638510494949099438144) (lf 8781713103371979554824) (lf 116061638510494949099438144) (lf 116061638510494949099438144)))) (node (node (node (lf 1188972292462395396) (lf 3359031) (lf 8707529813608332689422) (lf 1188972292462395396)) (node (lf 8412526040113757855876) (lf 1116999922857476160) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1468229559387799623) (lf 8486285992607378423848) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 69826438291535) (lf 1153057304628690970) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 83418980840616371656237074) (lf 3244399) (lf 87970862596116) (lf 83418980840616371656237074)) (node (lf 61027123585039) (lf 92369177608216) (lf 61027123585039) (lf 61027123585039)) (node (lf 7852433429) (lf 9371981911925203976236) (lf 7852433429) (lf 7852433429)) (node (lf 8389599349) (lf 120952453644339) (lf 8389599349) (lf 8389599349))) (node (node (lf 102815008792731) (lf 16912572540) (lf 8707655920994969059354) (lf 102815008792731)) (node (lf 134702322458773) (lf 136351119769646) (lf 134702322458773) (lf 134702322458773)) (node (lf 139103053717661) (lf 9372081021903331885156) (lf 139103053717661) (lf 139103053717661)) (node (lf 141304224719085) (lf 6051225685288554807304) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 122606218043535) (lf 92368305651752) (lf 8707854084876131860516) (lf 122606218043535)) (node (lf 16980123805) (lf 810731502253277208) (lf 16980123805) (lf 16980123805)) (node (lf 1108016365720846502) (lf 1112470481350590478) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 1157563659344281792) (lf 8781316788803793485836) (lf 1157563659344281792) (lf 1157563659344281792)))))) (node (node (node (node (node (lf 90117) (lf 3260675) (lf 6493947545257412608012) (lf 90117)) (node (lf 8191210140627843104910) (lf 810742500255236140) (lf 9445732855025110859812) (lf 8191210140627843104910)) (node (lf 864793395117523100) (lf 7895918118056491204636) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 8121016421) (lf 806232303759261710) (lf 8121016421) (lf 8121016421))) (node (node (lf 110511187370119) (lf 3359035) (lf 6493947546356924235790) (lf 110511187370119)) (node (lf 6912598055) (lf 117661167083606) (lf 6912598055) (lf 6912598055)) (node (lf 1646729) (lf 8412553059507934543912) (lf 1646729) (lf 1646729)) (node (lf 110620845065368920025317422) (lf 16577200160) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 99516339626131) (lf 3359091) (lf 8781370836397368541204) (lf 99516339626131)) (node (lf 131404458762415) (lf 136349643374616) (lf 131404458762415) (lf 131404458762415)) (node (lf 16443482325) (lf 8855247898978539700270) (lf 16443482325) (lf 16443482325)) (node (lf 8389566517) (lf 129750358917190) (lf 8389566517) (lf 8389566517))) (node (node (lf 8043492070650799079562) (lf 756688309610414104) (lf 1153006175592693786) (lf 8043492070650799079562)) (node (lf 93696104730989123072213014) (lf 131953475846196) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 9298154428528259072156) (lf 135799215906830) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 139104664527069) (lf 8191047997842755108872) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1204363) (lf 3260685) (lf 6493992581253686394892) (lf 1204363)) (node (lf 10625756967207516225564) (lf 109964250431534) (lf 129757136912476) (lf 10625756967207516225564)) (node (lf 12953575611) (lf 9371729701549977747484) (lf 12953575611) (lf 12953575611)) (node (lf 8255283307) (lf 1112518859862933518) (lf 8255283307) (lf 8255283307))) (node (node (lf 1269899) (lf 3211591) (lf 6493992582353198022670) (lf 1269899)) (node (lf 3288670245) (lf 1135023663659057236) (lf 3288670245) (lf 3288670245)) (node (lf 1925315) (lf 1116985074618466344) (lf 1925315) (lf 1925315)) (node (lf 1974385) (lf 16577232932) (lf 1974385) (lf 1974385))) (node (node (lf 10268893331) (lf 3375485) (lf 140747421515796) (lf 10268893331)) (node (lf 35737416605737) (lf 138548935098396) (lf 35737416605737) (lf 35737416605737)) (node (lf 16711868569) (lf 1080962874132398132) (lf 16711868569) (lf 16711868569)) (node (lf 974951) (lf 1153057309192093790) (lf 974951) (lf 974951))) (node (node (lf 88521223397517) (lf 1080947482781679640) (lf 8781388857392947822624) (lf 88521223397517)) (node (lf 1515577) (lf 15302459492) (lf 1515577) (lf 1515577)) (node (lf 1144036915530088654) (lf 12013600776) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 9445881521099734106302) (lf 8707601867903835865096) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 172037) (lf 3522841) (lf 8191147079233580695564) (lf 172037)) (node (lf 1351717) (lf 1026919680415924276) (lf 8707863098672456384560) (lf 1351717)) (node (lf 11806492703664705568816) (lf 9150620974244193681436) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 68726792429613) (lf 990873288056397844) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 9961593105863866925062) (lf 3539287) (lf 8191147080333092323342) (lf 9961593105863866925062)) (node (lf 792726454291169416) (lf 126456924258400) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 6375989263) (lf 7084333445201925619756) (lf 6375989263) (lf 6375989263)) (node (lf 16175194289) (lf 12013928496) (lf 16175194289) (lf 16175194289))) (node (node (lf 10330428896601853558792) (lf 13087506460) (lf 8781650059574266019860) (lf 10330428896601853558792)) (node (lf 132504104607917) (lf 102265856147496) (lf 132504104607917) (lf 132504104607917)) (node (lf 8255168603) (lf 131954818023520) (lf 8255168603) (lf 8255168603)) (node (lf 8523833403) (lf 8117197971152999383048) (lf 8523833403) (lf 8523833403))) (node (node (lf 121506572181645) (lf 109964250284060) (lf 1062937480237989920) (lf 121506572181645)) (node (lf 12953526425) (lf 16912449632) (lf 12953526425) (lf 12953526425)) (node (lf 6913024035) (lf 1153057303420731400) (lf 6913024035) (lf 6913024035)) (node (lf 70926889590881) (lf 999873890375745544) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 4764917767) (lf 3440943) (lf 8781713105571002810380) (lf 4764917767)) (node (lf 99517145063557) (lf 109964048818240) (lf 9445795936206219739228) (lf 99517145063557)) (node (lf 141300197695649) (lf 7084324435803647606824) (lf 141300197695649) (lf 141300197695649)) (node (lf 9298240007368016167084) (lf 135800021368858) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10403111059) (lf 3514795) (lf 9445804900524521013262) (lf 10403111059)) (node (lf 15906218149) (lf 1117024658312331376) (lf 15906218149) (lf 15906218149)) (node (lf 14430150867) (lf 9298113870836938735660) (lf 14430150867) (lf 14430150867)) (node (lf 2023651) (lf 17181335680) (lf 2023651) (lf 2023651))) (node (node (lf 12416458905) (lf 1638595) (lf 9445471640749164757018) (lf 12416458905)) (node (lf 1466515) (lf 11543511084) (lf 1466515) (lf 1466515)) (node (lf 68725718605853) (lf 1117024657037197408) (lf 68725718605853) (lf 68725718605853)) (node (lf 70926889492573) (lf 9445372551661757775880) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 105014166282395) (lf 109961767116830) (lf 130852890460196) (lf 105014166282395)) (node (lf 16980123835) (lf 8855139800492854706200) (lf 16980123835) (lf 16980123835)) (node (lf 134706081079461) (lf 1112510063635562508) (lf 134706081079461) (lf 134706081079461)) (node (lf 141304358969585) (lf 8707502790911056789516) (lf 141304358969585) (lf 141304358969585))))) (node (node (node (node (lf 155659) (lf 3514795) (lf 8707556834106585333772) (lf 155659)) (node (lf 18144022470681) (lf 954870334929666092) (lf 11811733552) (lf 18144022470681)) (node (lf 1135009372759752860) (lf 7084306414808068325404) (lf 1135009372759752860) (lf 1135009372759752860)) (node (lf 8121016361) (lf 9529876494) (lf 8121016361) (lf 8121016361))) (node (node (lf 110512261243017) (lf 3350935) (lf 8707556835206096961550) (lf 110512261243017)) (node (lf 15503532199) (lf 126457260105830) (lf 15503532199) (lf 15503532199)) (node (lf 876635) (lf 9298023796645367906344) (lf 876635) (lf 876635)) (node (lf 132507192090799) (lf 135800424022048) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 99516071190661) (lf 3506547) (lf 738671707447132180) (lf 99516071190661)) (node (lf 855780697969049742) (lf 94568469331996) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1098999269653364884) (lf 1035937877135769646) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16980582645) (lf 140746079264838) (lf 16980582645) (lf 16980582645))) (node (node (lf 1286173) (lf 810731505138958360) (lf 9445723842328297963546) (lf 1286173)) (node (lf 1515671) (lf 12483035194) (lf 1515671) (lf 1515671)) (node (lf 69825498701915) (lf 135805658841139) (lf 69825498701915) (lf 69825498701915)) (node (lf 9445872513900345131228) (lf 6051252706886319079432) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1597587) (lf 3211535) (lf 8707601870102859120652) (lf 1597587)) (node (lf 106113677910173) (lf 95666840535086) (lf 130856782774366) (lf 106113677910173)) (node (lf 12819325103) (lf 1035937875927810076) (lf 12819325103) (lf 12819325103)) (node (lf 16040960235) (lf 806229005626982420) (lf 16040960235) (lf 16040960235))) (node (node (lf 1206988891270258698) (lf 3162443) (lf 8707601871202370748430) (lf 1206988891270258698)) (node (lf 3288670217) (lf 117657073090646) (lf 3288670217) (lf 3288670217)) (node (lf 8634058124478226382986) (lf 8855464068462118993960) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 8657969263) (lf 98417297113124) (lf 8657969263) (lf 8657969263))) (node (node (lf 10671546515) (lf 3539325) (lf 8707655917696434176020) (lf 10671546515)) (node (lf 11215908654132681343016) (lf 105563719991326) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 16711753881) (lf 1026930679088971840) (lf 16711753881) (lf 16711753881)) (node (lf 2023655) (lf 1153051258992459884) (lf 2023655) (lf 2023655))) (node (node (lf 10537361557) (lf 1135014318682636312) (lf 120957017227296) (lf 10537361557)) (node (lf 8120639541) (lf 17047289982) (lf 8120639541) (lf 8120639541)) (node (lf 1144036915261587614) (lf 1112485874110955528) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 2105473) (lf 9127378952) (lf 2105473) (lf 2105473)))) (node (node (node (lf 11074084997) (lf 3277083) (lf 990868890010042380) (lf 11074084997)) (node (lf 55528894308389) (lf 1135006071473012788) (lf 1062970465587003462) (lf 55528894308389)) (node (lf 12953575585) (lf 7895981169550786134046) (lf 12953575585) (lf 12953575585)) (node (lf 13429788191944845590572) (lf 1071955127537877012) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 113811198828687) (lf 3277149) (lf 999877188910628878) (lf 113811198828687)) (node (lf 1417261) (lf 136352529055840) (lf 1417261) (lf 1417261)) (node (lf 1695887) (lf 8486285994806401679404) (lf 1695887) (lf 1695887)) (node (lf 17248952497) (lf 1466438) (lf 17248952497) (lf 17248952497))) (node (node (lf 10268893333) (lf 11275427880) (lf 9445804903823055896596) (lf 10268893333)) (node (lf 1080961229026328744) (lf 11275075624) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 16846135515) (lf 1117018065336205412) (lf 16846135515) (lf 16846135515)) (node (lf 16980599003) (lf 9445363544462503018504) (lf 16980599003) (lf 16980599003))) (node (node (lf 1302559) (lf 85771235885084) (lf 8707854082677108604960) (lf 1302559)) (node (lf 16711622809) (lf 136354743648356) (lf 16711622809) (lf 16711622809)) (node (lf 15504007331) (lf 806229005090111500) (lf 15504007331) (lf 15504007331)) (node (lf 70926889394241) (lf 8191345235418162102280) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 11208302727) (lf 3260721) (lf 5903624714399380570126) (lf 11208302727)) (node (lf 125905692565637) (lf 963875882702389312) (lf 9445804952201567518828) (lf 125905692565637)) (node (lf 1859779) (lf 8855211866882985787432) (lf 1859779) (lf 1859779)) (node (lf 9298240007367613317292) (lf 999897533902471194) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 46730922074131) (lf 3195245) (lf 6493947549655459119124) (lf 46730922074131)) (node (lf 1433647) (lf 1144046259834699888) (lf 1433647) (lf 1433647)) (node (lf 14430134419) (lf 1080958476085887020) (lf 14430134419) (lf 14430134419)) (node (lf 2056403) (lf 990888681219186736) (lf 2056403) (lf 2056403))) (node (node (lf 32437673631771) (lf 1597536) (lf 122056126218266) (lf 32437673631771)) (node (lf 11363716797751741530132) (lf 138550008840236) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 68725718556701) (lf 1144050653250650208) (lf 68725718556701) (lf 68725718556701)) (node (lf 14020102025499227553884) (lf 6493920521460625080328) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 105014166282383) (lf 107212987695134) (lf 8191147092427720228900) (lf 105014166282383)) (node (lf 16980074669) (lf 7084324427007554584600) (lf 16980074669) (lf 16980074669)) (node (lf 134155788370084) (lf 1112518859728715788) (lf 134155788370084) (lf 134155788370084)) (node (lf 141304224751809) (lf 6051198665889813790732) (lf 141304224751809) (lf 141304224751809))))) (node (node (node (node (lf 1138821) (lf 3211529) (lf 87970325725196) (lf 1138821)) (node (lf 53330676293663) (lf 1026927928967725100) (lf 130853695766576) (lf 53330676293663)) (node (lf 4362592287) (lf 8855193845887406506012) (lf 4362592287) (lf 4362592287)) (node (lf 8121098281) (lf 1112485874513608718) (lf 8121098281) (lf 8121098281))) (node (node (lf 7379454317793297612932) (lf 3547567) (lf 87970459942926) (lf 7379454317793297612932)) (node (lf 15503581351) (lf 139651399639166) (lf 15503581351) (lf 15503581351)) (node (lf 1794253) (lf 1080973873006903336) (lf 1794253) (lf 1794253)) (node (lf 140203907735727) (lf 1062937480237834272) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 7822230220957885309074) (lf 3408249) (lf 8781388850795878055956) (lf 7822230220957885309074)) (node (lf 8781505959783715618958) (lf 13423050780) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14967038163) (lf 1035923578652721198) (lf 14967038163) (lf 14967038163)) (node (lf 16980549861) (lf 1062970470351863900) (lf 16980549861) (lf 16980549861))) (node (node (lf 15944730714125) (lf 109961364463640) (lf 8781713113267584204826) (lf 15944730714125)) (node (lf 1466519) (lf 12885688384) (lf 1466519) (lf 1466519)) (node (lf 52232909938719) (lf 1112467182413004808) (lf 52232909938719) (lf 52232909938719)) (node (lf 115457138711704186634616894) (lf 8117288043145546956808) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 872488965) (lf 3326223) (lf 9395814412) (lf 872488965)) (node (lf 88521290514584) (lf 1135002772938129454) (lf 140753461313646) (lf 88521290514584)) (node (lf 17114325167) (lf 9371909845535072895004) (lf 17114325167) (lf 17114325167)) (node (lf 16846282987) (lf 806234503185203220) (lf 16846282987) (lf 16846282987))) (node (node (lf 918820095354028164) (lf 3293515) (lf 9530032142) (lf 918820095354028164)) (node (lf 92919941079177) (lf 1080981567642140758) (lf 92919941079177) (lf 92919941079177)) (node (lf 15906611405) (lf 9150620980841263448104) (lf 15906611405) (lf 15906611405)) (node (lf 7584194609) (lf 1062939679261089828) (lf 7584194609) (lf 7584194609))) (node (node (lf 14429642887) (lf 3441023) (lf 1062930883168223252) (lf 14429642887)) (node (lf 11216124835161333678120) (lf 125354929586206) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 1117010369560772760) (lf 1135012667535917120) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 17249018101) (lf 5239505895649074839560) (lf 17249018101) (lf 17249018101))) (node (node (lf 14832345243) (lf 774704907143184412) (lf 140748226822176) (lf 14832345243)) (node (lf 3825541145) (lf 139652204838996) (lf 3825541145) (lf 3825541145)) (node (lf 70925010329633) (lf 990890333439754248) (lf 70925010329633) (lf 70925010329633)) (node (lf 70927023841345) (lf 130851011411976) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 738671712145571973) (lf 3490079) (lf 1152998479011299340) (lf 738671712145571973)) (node (lf 88255274414894044026257412) (lf 864793392365174842) (lf 1071978764487606342) (lf 88255274414894044026257412)) (node (lf 141300197744801) (lf 1080973872335814686) (lf 141300197744801) (lf 141300197744801)) (node (lf 132507057873069) (lf 720660606197432346) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 927837191354310794) (lf 3211615) (lf 8191345238716696985614) (lf 927837191354310794)) (node (lf 59926403915789) (lf 139651063988320) (lf 59926403915789) (lf 59926403915789)) (node (lf 16174915785) (lf 810742497369554988) (lf 16174915785) (lf 16174915785)) (node (lf 1007699) (lf 14899634270) (lf 1007699) (lf 1007699))) (node (node (lf 88520954912905) (lf 13087653934) (lf 8707583863400931000346) (lf 88520954912905)) (node (lf 1466419) (lf 136350717116456) (lf 1466419) (lf 1466419)) (node (lf 14967070875) (lf 1135039060915486832) (lf 14967070875) (lf 14967070875)) (node (lf 17114816699) (lf 6051171642093026263048) (lf 17114816699) (lf 17114816699))) (node (node (lf 52229017165839) (lf 1080949681804935196) (lf 8781650066171335786528) (lf 52229017165839)) (node (lf 11585104751532957909018) (lf 138553901154406) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 827491) (lf 806234502648332300) (lf 827491) (lf 827491)) (node (lf 70926084087873) (lf 8707863076682223829000) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 1122313) (lf 3424565) (lf 666610814874189838) (lf 1122313)) (node (lf 8412490009117514285188) (lf 1035933476740448320) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 178127595274244) (lf 6641611585233067819048) (lf 178127595274244) (lf 178127595274244)) (node (lf 69826572574823) (lf 1071955127940530202) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 46732801187861) (lf 3342701) (lf 8781343814799604269076) (lf 46732801187861)) (node (lf 61027123601455) (lf 1144052853146370172) (lf 61027123601455) (lf 61027123601455)) (node (lf 5704933397) (lf 9150611975841031946284) (lf 5704933397) (lf 5704933397)) (node (lf 1728691) (lf 1062946277069520944) (lf 1728691) (lf 1728691))) (node (node (lf 85232590957988797898440714) (lf 16107724912) (lf 792718201510559770) (lf 85232590957988797898440714)) (node (lf 101716973625493) (lf 11677728814) (lf 101716973625493) (lf 101716973625493)) (node (lf 12839492372788973043740) (lf 9150666049822886068324) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 139105067180253) (lf 8707529810309797806088) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 122606218076311) (lf 810740301231980584) (lf 1062939679261245476) (lf 122606218076311)) (node (lf 16980123829) (lf 783709904489005080) (lf 16980123829) (lf 16980123829)) (node (lf 6913024071) (lf 1153057303689166860) (lf 6913024071) (lf 6913024071)) (node (lf 1157564759124410560) (lf 8117234002149041668108) (lf 1157564759124410560) (lf 1157564759124410560))))) (node (node (node (node (lf 1138823) (lf 3326217) (lf 8707583855704349605900) (lf 1138823)) (node (lf 53330676293657) (lf 1080971124496269356) (lf 15838576710) (lf 53330676293657)) (node (lf 8523341883) (lf 6641611578635998052380) (lf 8523341883) (lf 8523341883)) (node (lf 1621361844068057128) (lf 990890333842407438) (lf 1621361844068057128) (lf 1621361844068057128))) (node (node (lf 122891) (lf 3260741) (lf 8707583856803861233678) (lf 122891)) (node (lf 26940786663433) (lf 1026937272601968724) (lf 26940786663433) (lf 26940786663433)) (node (lf 1794255) (lf 8855401018067335692328) (lf 1794255) (lf 1794255)) (node (lf 8855513644349823500462) (lf 1112519960582537248) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1237015) (lf 3506553) (lf 120956211920916) (lf 1237015)) (node (lf 35737416622125) (lf 125354795368476) (lf 35737416622125) (lf 35737416622125)) (node (lf 16711868629) (lf 8486529190285791756334) (lf 16711868629) (lf 16711868629)) (node (lf 16443547829) (lf 1153057309057876060) (lf 16443547829) (lf 16443547829))) (node (node (lf 51129505521685) (lf 83572212629528) (lf 6493992592248802672672) (lf 51129505521685)) (node (lf 1368215) (lf 138551351017536) (lf 1368215) (lf 1368215)) (node (lf 105785658228184424664121374) (lf 1112473779482869768) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141304358756543) (lf 6493992579054663139336) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1409392645) (lf 3375385) (lf 130851279847436) (lf 1409392645)) (node (lf 105563922071704) (lf 954870335466537012) (lf 1071953475719970864) (lf 105563922071704)) (node (lf 70922862583841) (lf 8486529180390187106332) (lf 70922862583841) (lf 70922862583841)) (node (lf 59930565189677) (lf 792714901700608020) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 1171471) (lf 3490133) (lf 130851414065166) (lf 1171471)) (node (lf 101716168319113) (lf 1144031962425442390) (lf 101716168319113) (lf 101716168319113)) (node (lf 6375989319) (lf 9298275998224501112872) (lf 6375989319) (lf 6375989319)) (node (lf 16175194349) (lf 1153011673150677028) (lf 16175194349) (lf 16175194349))) (node (node (lf 18143619768329) (lf 116561319460875) (lf 8707854076080038838292) (lf 18143619768329)) (node (lf 106114751783081) (lf 139648580960286) (lf 106114751783081) (lf 106114751783081)) (node (lf 6376104027) (lf 9371981922920320254016) (lf 6376104027) (lf 6376104027)) (node (lf 2056315) (lf 6051162634893771505672) (lf 2056315) (lf 2056315))) (node (node (lf 10805813389) (lf 837755301926486044) (lf 8707655924293503942688) (lf 10805813389)) (node (lf 12416622761) (lf 139652339056726) (lf 12416622761) (lf 12416622761)) (node (lf 12987084341976450695200) (lf 1062947927477813256) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 70927023743073) (lf 8191147077034557440008) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 4764803079) (lf 3457315) (lf 9445723834631716569100) (lf 4764803079)) (node (lf 125905424130211) (lf 963872584167505978) (lf 1153052355081388102) (lf 125905424130211)) (node (lf 17248559281) (lf 1144001175227203614) (lf 17248559281) (lf 17248559281)) (node (lf 139104396091565) (lf 12013748250) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1812111379) (lf 3375457) (lf 8707863079980758712334) (lf 1812111379)) (node (lf 11879686285) (lf 1117018065000661092) (lf 11879686285) (lf 11879686285)) (node (lf 16107815116) (lf 8412580083304722071596) (lf 16107815116) (lf 16107815116)) (node (lf 2007267) (lf 15972810803) (lf 2007267) (lf 2007267))) (node (node (lf 10268876937) (lf 13087752250) (lf 8117306067439661121562) (lf 10268876937)) (node (lf 417811) (lf 105564659515436) (lf 417811) (lf 417811)) (node (lf 1810525) (lf 1135032458745249888) (lf 1810525) (lf 1810525)) (node (lf 2072701) (lf 8117206978352254140424) (lf 2072701) (lf 2072701))) (node (node (lf 52228882882575) (lf 1144021518205829148) (lf 11006427172) (lf 52228882882575)) (node (lf 1126004372998078618) (lf 138555109113976) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 827429) (lf 1112485874379390988) (lf 827429) (lf 827429)) (node (lf 116061638501487749844697152) (lf 9445795890026731372552) (lf 116061638501487749844697152) (lf 116061638501487749844697152)))) (node (node (node (lf 9740061028098481635332) (lf 3408183) (lf 8781316789903305113614) (lf 9740061028098481635332)) (node (lf 1368103) (lf 1135012668542779456) (lf 1368103) (lf 1368103)) (node (lf 1468220762757849094) (lf 8855220874082240544808) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 69826438291503) (lf 738678303241830432) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 83418980840616371454885892) (lf 3260783) (lf 6493974571253223391252) (lf 83418980840616371454885892)) (node (lf 11142112670088899641358) (lf 98966247473176) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 12544308438262509879316) (lf 9150666019036560490540) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8121131093) (lf 120958292295750) (lf 8121131093) (lf 8121131093))) (node (node (lf 120407194837147) (lf 16913031292) (lf 8781442897289941483546) (lf 120407194837147)) (node (lf 9002839869819446395028) (lf 139649654702126) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1135028616763703500) (lf 9150666050922397696102) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 17249050869) (lf 84671522357256) (lf 17249050869) (lf 17249050869))) (node (node (lf 122608365592719) (lf 107213658783784) (lf 8781641061171104284708) (lf 122608365592719)) (node (lf 12148121757) (lf 1080947480969609240) (lf 12148121757) (lf 12148121757)) (node (lf 135255434215590) (lf 693632411363393550) (lf 135255434215590) (lf 135255434215590)) (node (lf 3162371) (lf 9445399575458545303564) (lf 3162371) (lf 3162371)))))) (node (node (node (node (node (lf 155653) (lf 3318163) (lf 693631313126834188) (lf 155653)) (node (lf 8191210140627843072142) (lf 878300894926897196) (lf 8781713118765142343716) (lf 8191210140627843072142)) (node (lf 1135012671697354924) (lf 711654509474201628) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 6913040425) (lf 1112477078420455438) (lf 6913040425) (lf 6913040425))) (node (node (lf 110512261111943) (lf 3391803) (lf 693632412638461966) (lf 110512261111943)) (node (lf 11342766243) (lf 13422911584) (lf 11342766243) (lf 11342766243)) (node (lf 745551) (lf 864783493874843688) (lf 745551) (lf 745551)) (node (lf 110621361578709332567638062) (lf 792721498770374688) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 86321931657349) (lf 3391859) (lf 9445453623052120358932) (lf 86321931657349)) (node (lf 131403519221903) (lf 139648178307096) (lf 131403519221903) (lf 131403519221903)) (node (lf 14832803989) (lf 900825490267832366) (lf 14832803989) (lf 14832803989)) (node (lf 7852564565) (lf 135805524607046) (lf 7852564565) (lf 7852564565))) (node (node (lf 8043618172539944263818) (lf 774702708119928856) (lf 8191345245313766752282) (lf 8043618172539944263818)) (node (lf 1515699) (lf 136351522422836) (lf 1515699) (lf 1515699)) (node (lf 1135028616360984732) (lf 135800021213210) (lf 1135028616360984732) (lf 1135028616360984732)) (node (lf 16980549869) (lf 8707556831907562078216) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 1335435) (lf 3293453) (lf 738667309400621068) (lf 1335435)) (node (lf 10625756967207516225560) (lf 954858787842981934) (lf 130856648556636) (lf 10625756967207516225560)) (node (lf 12953575599) (lf 8855247889082935050268) (lf 12953575599) (lf 12953575599)) (node (lf 7449960547) (lf 1071955127135223822) (lf 7449960547) (lf 7449960547))) (node (node (lf 1155085) (lf 3227975) (lf 738668408912248846) (lf 1155085)) (node (lf 3825541157) (lf 1135023667417153620) (lf 3825541157) (lf 3825541157)) (node (lf 1925339) (lf 1134999473396383784) (lf 1925339) (lf 1925339)) (node (lf 7584211053) (lf 792723697793630244) (lf 7584211053) (lf 7584211053))) (node (node (lf 10671562903) (lf 3391869) (lf 792714902975676436) (lf 10671562903)) (node (lf 62125695672361) (lf 139648446742556) (lf 62125695672361) (lf 62125695672361)) (node (lf 16711852233) (lf 8855464075059188760628) (lf 16711852233) (lf 16711852233)) (node (lf 974935) (lf 1071986465699643500) (lf 974935) (lf 974935))) (node (node (lf 10805813403) (lf 1080971123154092056) (lf 9445471644047699640352) (lf 10805813403)) (node (lf 4362543157) (lf 15436677222) (lf 4362543157) (lf 4362543157)) (node (lf 1004422578034032798) (lf 9127780360) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 9445881521099733975230) (lf 8781388844198808289288) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 303109) (lf 3162395) (lf 8707655913298387664908) (lf 303109)) (node (lf 29139809902627) (lf 1035926879670681652) (lf 8781650074967428808752) (lf 29139809902627)) (node (lf 11806492703664705568800) (lf 9150666010240467468316) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 13429788193594314408036) (lf 999897533499818004) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 9961593105864873598986) (lf 3178845) (lf 8707655914397899292686) (lf 9961593105864873598986)) (node (lf 828755251310133384) (lf 131950724382816) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 7449731087) (lf 900815594528817196) (lf 7449731087) (lf 7449731087)) (node (lf 17248952557) (lf 11812134960) (lf 17248952557) (lf 17248952557))) (node (node (lf 10330428900450345598984) (lf 10604339230) (lf 9445732846229017837588) (lf 10330428900450345598984)) (node (lf 132504104607913) (lf 105564391079976) (lf 132504104607913) (lf 132504104607913)) (node (lf 6376087579) (lf 139651399532640) (lf 6376087579) (lf 6376087579)) (node (lf 8255266875) (lf 8190984947447971807240) (lf 8255266875) (lf 8255266875))) (node (node (lf 14832345237) (lf 954848892238331932) (lf 1071944679626948640) (lf 14832345237)) (node (lf 16711688377) (lf 17046683744) (lf 16711688377) (lf 16711688377)) (node (lf 15504023779) (lf 806222408020246540) (lf 15504023779) (lf 15504023779)) (node (lf 70926889590849) (lf 1062924286098456584) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 4765048839) (lf 3178801) (lf 9445795892225754628108) (lf 4765048839)) (node (lf 125906229469349) (lf 109964250579008) (lf 9445804943405474496604) (lf 125906229469349)) (node (lf 141300197630113) (lf 7895981175048344272936) (lf 141300197630113) (lf 141300197630113)) (node (lf 8855504637150434525356) (lf 990876586591281178) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14161240211) (lf 3309929) (lf 5903651739295679725588) (lf 14161240211)) (node (lf 130303739076749) (lf 1117024662070427760) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698586323) (lf 963864884700430380) (lf 14698586323) (lf 14698586323)) (node (lf 2023635) (lf 17181892736) (lf 2023635) (lf 2023635))) (node (node (lf 12416393353) (lf 14228676692) (lf 96767358402586) (lf 12416393353)) (node (lf 1482805) (lf 125355869110316) (lf 1482805) (lf 1482805)) (node (lf 68725987057749) (lf 1135039055815114848) (lf 68725987057749) (lf 68725987057749)) (node (lf 68727329366109) (lf 5903624711100845686792) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 122606352326811) (lf 954849991749959710) (lf 140748495257636) (lf 122606352326811)) (node (lf 12550840493) (lf 6346436649659320827928) (lf 12550840493) (lf 12550840493)) (node (lf 134156258156770) (lf 999897532962947084) (lf 134156258156770) (lf 134156258156770)) (node (lf 141304358969537) (lf 9445372553860781031436) (lf 141304358969537) (lf 141304358969537))))) (node (node (node (node (lf 286731) (lf 3547567) (lf 8781343810401557757964) (lf 286731)) (node (lf 53328528793629) (lf 94567328907308) (lf 120958090969136) (lf 53328528793629)) (node (lf 1135012671294636188) (lf 900812294920142876) (lf 1135012671294636188) (lf 1135012671294636188)) (node (lf 8121098341) (lf 12013649934) (lf 8121098341) (lf 8121098341))) (node (node (lf 756688309476966532) (lf 3375425) (lf 8781343811501069385742) (lf 756688309476966532)) (node (lf 11745419427) (lf 131954818703472) (lf 11745419427) (lf 11745419427)) (node (lf 1486246157188972554) (lf 9371810772940340330536) (lf 1486246157188972554) (lf 1486246157188972554)) (node (lf 140203907735783) (lf 990879885126164512) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 117110136316053) (lf 3539315) (lf 8117306064141126238228) (lf 117110136316053)) (node (lf 1071961176731410598) (lf 95667980976156) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1761367) (lf 1117002670428586030) (lf 1761367) (lf 1761367)) (node (lf 16712114405) (lf 140754065293382) (lf 16712114405) (lf 16712114405))) (node (node (lf 18143888236565) (lf 878300893584719896) (lf 8707863086577828479002) (lf 18143888236565)) (node (lf 2023609) (lf 136351925076026) (lf 2023609) (lf 2023609)) (node (lf 69825498701911) (lf 806221308240166920) (lf 69825498701911) (lf 69825498701911)) (node (lf 2089087) (lf 87970057289736) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1597603) (lf 3244303) (lf 8781388846397831544844) (lf 1597603)) (node (lf 106113677910169) (lf 107214061436974) (lf 140752387571806) (lf 106113677910169)) (node (lf 12819325087) (lf 1117002669220626460) (lf 12819325087) (lf 12819325087)) (node (lf 15906726115) (lf 1112473780288176148) (lf 15906726115) (lf 15906726115))) (node (node (lf 9887652997285959254020) (lf 3195211) (lf 8781388847497343172622) (lf 9887652997285959254020)) (node (lf 3825541129) (lf 117660831187030) (lf 3825541129) (lf 3825541129)) (node (lf 1810637) (lf 9150611973642008690728) (lf 1810637) (lf 1810637)) (node (lf 7584210993) (lf 990882084149420068) (lf 7584210993) (lf 7584210993))) (node (node (lf 14429642899) (lf 3359103) (lf 8781442893991406600212) (lf 14429642899)) (node (lf 91882494649641645491191848) (lf 13423067166) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 136353804878024) (lf 1026926274868412480) (lf 136353804878024) (lf 136353804878024)) (node (lf 2023639) (lf 1153057310131617900) (lf 2023639) (lf 2023639))) (node (node (lf 121506572230805) (lf 1143997877564981272) (lf 122056528871456) (lf 121506572230805)) (node (lf 4362543145) (lf 14227865684) (lf 4362543145) (lf 4362543145)) (node (lf 9371950412022486253726) (lf 74771488727048) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 70927023841401) (lf 120955406614536) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 10000375941) (lf 3326235) (lf 999876089399001100) (lf 10000375941)) (node (lf 55528894341157) (lf 1135014320561684532) (lf 1071977664975962182) (lf 55528894341157)) (node (lf 17248559295) (lf 774706003769131038) (lf 17248559295) (lf 17248559295)) (node (lf 13429788193594314358828) (lf 1153002877057654804) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 783713206178758790) (lf 3293533) (lf 1062927584633339918) (lf 783713206178758790)) (node (lf 26941055082509) (lf 138547794247776) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040845519) (lf 8855220876281263800364) (lf 16040845519) (lf 16040845519)) (node (lf 1153054011731837104) (lf 2023494) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 88520954929289) (lf 13087604776) (lf 6051252716781923729434) (lf 88520954929289)) (node (lf 1080969475564880044) (lf 125355600674856) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14832853147) (lf 1080990367828803686) (lf 14832853147) (lf 14832853147)) (node (lf 16980598971) (lf 5460875831733246869512) (lf 16980598971) (lf 16980598971))) (node (node (lf 18144022454287) (lf 107212853477404) (lf 8781641058972081029152) (lf 18144022454287)) (node (lf 9150449853405299277976) (lf 138553766936676) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 8634112179769926238370) (lf 1112473779751305228) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 70926621089889) (lf 8707854069482969071624) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 10134610055) (lf 3309873) (lf 6051198666989325418510) (lf 10134610055)) (node (lf 125906229436549) (lf 105562445185088) (lf 125906229436549) (lf 125906229436549)) (node (lf 21744091220) (lf 9150359772062875484200) (lf 21744091220) (lf 21744091220)) (node (lf 1957999) (lf 1112511164086730778) (lf 1957999) (lf 1957999))) (node (node (lf 29139004497941) (lf 3244397) (lf 693635711173345300) (lf 29139004497941)) (node (lf 26941189316623) (lf 1135043458626453624) (lf 26941189316623) (lf 26941189316623)) (node (lf 8043744303020015894674) (lf 1116987273641721900) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2056371) (lf 1112510066051481648) (lf 2056371) (lf 2056371))) (node (node (lf 85231410240267290920763402) (lf 15302418532) (lf 129752707727386) (lf 85231410240267290920763402)) (node (lf 93091568007182266614972436) (lf 139649520484396) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 12839492374438441861204) (lf 1144052852273938528) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 14020088513050675347548) (lf 666607516339306504) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 122606352326799) (lf 1134993976845107230) (lf 8707655926492527198244) (lf 122606352326799)) (node (lf 16980074653) (lf 774702705234247704) (lf 16980074653) (lf 16980074653)) (node (lf 1099008066820260004) (lf 1071955127001006092) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 141304224686273) (lf 81373255860236) (lf 141304224686273) (lf 141304224686273))))) (node (node (node (node (lf 1204357) (lf 3227913) (lf 6493974566855176880140) (lf 1204357)) (node (lf 35736342732825) (lf 1035922481624170540) (lf 140749300564016) (lf 35736342732825)) (node (lf 8523358271) (lf 9150341751067296202780) (lf 8523358271) (lf 8523358271)) (node (lf 1621361844068073572) (lf 98415820718094) (lf 1621361844068073572) (lf 1621361844068073572))) (node (node (lf 900812294652502150) (lf 3178821) (lf 6493974567954688507918) (lf 900812294652502150)) (node (lf 15503515783) (lf 963886877818667092) (lf 15503515783) (lf 15503515783)) (node (lf 1925325) (lf 1117002670025932840) (lf 1925325) (lf 1925325)) (node (lf 140203773452463) (lf 1062947929088426016) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7822230218758660702340) (lf 3424633) (lf 9445471637450629873684) (lf 7822230218758660702340)) (node (lf 1071961176664227982) (lf 116558702215196) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14967038103) (lf 1080959575597514798) (lf 14967038103) (lf 14967038103)) (node (lf 16980549845) (lf 1112518865097424988) (lf 16980549845) (lf 16980549845))) (node (node (lf 51129237069845) (lf 109964250251288) (lf 9445795899922336022554) (lf 51129237069845)) (node (lf 1564839) (lf 125357211287616) (lf 1564839) (lf 1564839)) (node (lf 69825364451359) (lf 806225706286743560) (lf 69825364451359) (lf 69825364451359)) (node (lf 115457138711701987074490430) (lf 8707583853505326350344) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 1409359877) (lf 3178773) (lf 120955675049996) (lf 1409359877)) (node (lf 864779649745649816) (lf 837768496066019380) (lf 990888681219342384) (lf 864779649745649816)) (node (lf 17114325151) (lf 1026906483659112476) (lf 17114325151) (lf 17114325151)) (node (lf 1126030764565946594) (lf 1112479277846396948) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 918828891447050372) (lf 3342667) (lf 120955809267726) (lf 918828891447050372)) (node (lf 97318121824393) (lf 1080981571400237142) (lf 97318121824393) (lf 97318121824393)) (node (lf 14832738445) (lf 9371981909726180720680) (lf 14832738445) (lf 14832738445)) (node (lf 70926084186161) (lf 1062947929356861476) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 7895918115861830975622) (lf 3539327) (lf 1071938082557181972) (lf 7895918115861830975622)) (node (lf 11216124835161333661736) (lf 131951999451166) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 136353804779672) (lf 1144019866924875840) (lf 136353804779672) (lf 136353804779672)) (node (lf 16712114361) (lf 5460866824533992112136) (lf 16712114361) (lf 16712114361))) (node (node (lf 88521223348365) (lf 878297595318222876) (lf 792721500045443104) (lf 88521223348365)) (node (lf 8120639529) (lf 14362083414) (lf 8120639529) (lf 8120639529)) (node (lf 70925010313249) (lf 990866692798906376) (lf 70925010313249) (lf 70925010313249)) (node (lf 70927023808625) (lf 140746616209416) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 1105927) (lf 3178785) (lf 8191345237617185357836) (lf 1105927)) (node (lf 88255274414894044227608580) (lf 109963646165050) (lf 1153043558988234822) (lf 88255274414894044227608580)) (node (lf 12953526449) (lf 1026907583170740254) (lf 12953526449) (lf 12953526449)) (node (lf 139104127639781) (lf 1112477079225761818) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 7600842271574514024582) (lf 3277151) (lf 8707854072781503954958) (lf 7600842271574514024582)) (node (lf 11879686309) (lf 1035953267949748324) (lf 11879686309) (lf 11879686309)) (node (lf 131955221430472) (lf 8855247897879028072492) (lf 131955221430472) (lf 131955221430472)) (node (lf 111830139851395718072385586) (lf 16577708126) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 101715631349909) (lf 12080734260) (lf 90170288537626) (lf 101715631349909)) (node (lf 434227) (lf 138549740404776) (lf 434227) (lf 434227)) (node (lf 14698569883) (lf 1144046260170244208) (lf 14698569883) (lf 14698569883)) (node (lf 16846250171) (lf 78074452492296) (lf 16846250171) (lf 16846250171))) (node (node (lf 17044242358287) (lf 1080971123422527516) (lf 8781713116566119088160) (lf 17044242358287)) (node (lf 1414197357163462682) (lf 136355548954736) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 7315693667) (lf 1112479277309526028) (lf 7315693667) (lf 7315693667)) (node (lf 116061638510497148659695712) (lf 8781650052977196253192) (lf 116061638510497148659695712) (lf 116061638510497148659695712)))) (node (node (node (lf 9740061028098481635332) (lf 3506485) (lf 8117234003248553295886) (lf 9740061028098481635332)) (node (lf 8412526037914533249156) (lf 1080969473014235200) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 178127595274244) (lf 783718700582027304) (lf 178127595274244) (lf 178127595274244)) (node (lf 69826438324327) (lf 1071941381696372762) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 83417800140907063963435012) (lf 3162479) (lf 9445426601454356086804) (lf 83417800140907063963435012)) (node (lf 61026184060943) (lf 1144052856904466556) (lf 61026184060943) (lf 61026184060943)) (node (lf 7852499029) (lf 9371972904725949218860) (lf 7852499029) (lf 7852499029)) (node (lf 9224480056518695862450) (lf 1112518862144634928) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 85232590957989897410068490) (lf 16644137080) (lf 8117360110635189665818) (lf 85232590957989897410068490)) (node (lf 12148056213) (lf 126455514972206) (lf 12148056213) (lf 12148056213)) (node (lf 12839492374438441811996) (lf 9298276031209849946212) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 16980599021) (lf 8781316786604770230280) (lf 16980599021) (lf 16980599021))) (node (node (lf 105014032031887) (lf 878300894658461736) (lf 1153011673150832676) (lf 105014032031887)) (node (lf 12953428125) (lf 8855220865286147522584) (lf 12953428125) (lf 12953428125)) (node (lf 7449927751) (lf 666610813599121422) (lf 7449927751) (lf 7449927751)) (node (lf 1157564759124345024) (lf 8191020978444014092300) (lf 1157564759124345024) (lf 1157564759124345024))))) (node (node (node (node (lf 1204359) (lf 3178765) (lf 8781370831999322030092) (lf 1204359)) (node (lf 10625612834976808796184) (lf 1116999921515298860) (lf 15972810822) (lf 10625612834976808796184)) (node (lf 4228243487) (lf 7084333436405832597532) (lf 4228243487) (lf 4228243487)) (node (lf 1925227) (lf 990869991333789710) (lf 1925227) (lf 1925227))) (node (node (lf 221195) (lf 3293509) (lf 8781370833098833657870) (lf 221195)) (node (lf 3288670247) (lf 1035944471856726100) (lf 3288670247) (lf 3288670247)) (node (lf 1925327) (lf 1026913080728879144) (lf 1925327) (lf 1925327)) (node (lf 9372026984762365821102) (lf 1153057305031344160) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 2080579607) (lf 3539321) (lf 122055723565076) (lf 2080579607)) (node (lf 35737416622121) (lf 126454307012636) (lf 35737416622121) (lf 35737416622121)) (node (lf 14430150809) (lf 9150611976940543574062) (lf 14430150809) (lf 14430150809)) (node (lf 16443416757) (lf 1062971569863491678) (lf 16443416757) (lf 16443416757))) (node (node (lf 51129505521677) (lf 107212585041944) (lf 738678304516898848) (lf 51129505521677)) (node (lf 2023591) (lf 139650862661696) (lf 2023591) (lf 2023591)) (node (lf 122610245099679) (lf 720650710592782344) (lf 122610245099679) (lf 122610245099679)) (node (lf 140204578824415) (lf 738665110377365512) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 2483134469) (lf 3408153) (lf 140746884644876) (lf 2483134469)) (node (lf 10699552943005363372067) (lf 963869285632622644) (lf 8191345257408394657840) (lf 10699552943005363372067)) (node (lf 35737953509409) (lf 8855464061865049227292) (lf 35737953509409) (lf 35737953509409)) (node (lf 68726792478765) (lf 1112485874916261908) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 25840603750407) (lf 3359063) (lf 140747018862606) (lf 25840603750407)) (node (lf 101716705222793) (lf 125353654517856) (lf 101716705222793) (lf 101716705222793)) (node (lf 7449731143) (lf 9372062974519473537064) (lf 7449731143) (lf 7449731143)) (node (lf 132507192107185) (lf 1153019921904435236) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 18143619751945) (lf 10201686040) (lf 8781641052375011262484) (lf 18143619751945)) (node (lf 132503030849705) (lf 94569274638376) (lf 132503030849705) (lf 132503030849705)) (node (lf 6241869907) (lf 9298239982621621616704) (lf 6241869907) (lf 6241869907)) (node (lf 8523849851) (lf 76974940848136) (lf 8523849851) (lf 8523849851))) (node (node (lf 121506840682637) (lf 878304192388087836) (lf 8781442900588476366880) (lf 121506840682637)) (node (lf 12416622745) (lf 15301640288) (lf 12416622745) (lf 12416622745)) (node (lf 1585337444088922144) (lf 1112518859460280328) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 70927023743041) (lf 8707655911099364409352) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 1543626759) (lf 3309861) (lf 8707863078881247084556) (lf 1543626759)) (node (lf 99517413499043) (lf 102263910301754) (lf 8707863122861712195676) (lf 99517413499043)) (node (lf 17248559265) (lf 8855473070163815612446) (lf 17248559265) (lf 17248559265)) (node (lf 139104127590605) (lf 792718200235491354) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10134659219) (lf 3408225) (lf 8781650056275731136526) (lf 10134659219)) (node (lf 15906250925) (lf 1135032459752079460) (lf 15906250925) (lf 15906250925)) (node (lf 16107815112) (lf 8855301941074556616748) (lf 16107815112) (lf 16107815112)) (node (lf 2007251) (lf 15973376110) (lf 2007251) (lf 2007251))) (node (node (lf 12416393365) (lf 12886040640) (lf 8191093043734633545754) (lf 12416393365)) (node (lf 1482931) (lf 13423181868) (lf 1482931) (lf 1482931)) (node (lf 68725987057755) (lf 1144039658134208608) (lf 68725987057755) (lf 68725987057755)) (node (lf 70926889607261) (lf 8190993954647226564616) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 86441664369572614550798358) (lf 878296495940796446) (lf 120957285662756) (lf 86441664369572614550798358)) (node (lf 12953542837) (lf 139654620758136) (lf 12953542837) (lf 12953542837)) (node (lf 7852630117) (lf 98415686500364) (lf 7852630117) (lf 7852630117)) (node (lf 141304359002361) (lf 9445804897225986129928) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 1188972293469052934) (lf 3424567) (lf 9445399576558056931342) (lf 1188972293469052934)) (node (lf 3154452519) (lf 1144019867797536832) (lf 3154452519) (lf 3154452519)) (node (lf 1468229558850871302) (lf 9150368779262130241576) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 61029808201775) (lf 1112479278651703328) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 83418980840616371656237060) (lf 3285391) (lf 720657308937617428) (lf 83418980840616371656237060)) (node (lf 97318524477583) (lf 105563317338136) (lf 97318524477583) (lf 97318524477583)) (node (lf 14832804051) (lf 9372062976718496792620) (lf 14832804051) (lf 14832804051)) (node (lf 8121131061) (lf 120954265763910) (lf 8121131061) (lf 8121131061))) (node (node (lf 102814874558611) (lf 17046790270) (lf 990876586591436826) (lf 102814874558611)) (node (lf 516153) (lf 102266661453876) (lf 516153) (lf 516153)) (node (lf 995415378645057692) (lf 9372026979807314968678) (lf 995415378645057692) (lf 995415378645057692)) (node (lf 141304224653533) (lf 6493947543058389352456) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 7010483411371519295630) (lf 1080956278874701864) (lf 9445723847825856102436) (lf 7010483411371519295630)) (node (lf 16980025517) (lf 1116976278525444120) (lf 16980025517) (lf 16980025517)) (node (lf 135255904018598) (lf 806229005224329230) (lf 135255904018598) (lf 135255904018598)) (node (lf 3195139) (lf 5903651734897633214476) (lf 3195139) (lf 3195139)))))) (node (node (node (node (node (lf 155655) (lf 3326211) (lf 8117261023746805940236) (lf 155655)) (node (lf 8191210140077751713934) (lf 864785695783780396) (lf 9445795905419894161444) (lf 8191210140077751713934)) (node (lf 1135012671697354908) (lf 9371657643955939688476) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 8121098343) (lf 738668407637180430) (lf 8121098343) (lf 8121098343))) (node (node (lf 92919001325701) (lf 3440955) (lf 8117261024846317568014) (lf 92919001325701)) (node (lf 11745435815) (lf 13423370336) (lf 11745435815) (lf 11745435815)) (node (lf 876623) (lf 8412580081105698816040) (lf 876623) (lf 876623)) (node (lf 110621361578709332299202606) (lf 1112485875721568288) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 99516339658901) (lf 3424627) (lf 90169885884436) (lf 99516339658901)) (node (lf 131403384938639) (lf 86871887822876) (lf 131403384938639) (lf 131403384938639)) (node (lf 16443416725) (lf 109962840506414) (lf 16443416725) (lf 16443416725)) (node (lf 7852564533) (lf 130853897093190) (lf 7852564533) (lf 7852564533))) (node (node (lf 8043618171440365453450) (lf 878296495538143256) (lf 8707854079378573721626) (lf 8043618171440365453450)) (node (lf 1564857) (lf 13423296570) (lf 1564857) (lf 1564857)) (node (lf 1826911) (lf 2023475) (lf 1826911) (lf 1826911)) (node (lf 16980549853) (lf 8781343808202534502408) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 1597579) (lf 3326221) (lf 8117306059743079727116) (lf 1597579)) (node (lf 10625756967207516209176) (lf 954870335063883822) (lf 140752253354076) (lf 10625756967207516209176)) (node (lf 12953575583) (lf 8855301932278463594524) (lf 12953575583) (lf 12953575583)) (node (lf 8255299691) (lf 1153019920428040206) (lf 8255299691) (lf 8255299691))) (node (node (lf 1206980094170578948) (lf 3293511) (lf 8117306060842591354894) (lf 1206980094170578948)) (node (lf 2751766537) (lf 1144030862913814612) (lf 2751766537) (lf 2751766537)) (node (lf 1794187) (lf 1144006672785342504) (lf 1794187) (lf 1794187)) (node (lf 70926084202605) (lf 806241101328810020) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 10268893319) (lf 3416479) (lf 8117360107336654782484) (lf 10268893319)) (node (lf 62126769446957) (lf 92369580261406) (lf 62126769446957) (lf 62126769446957)) (node (lf 14295834777) (lf 9150611980239078457396) (lf 14295834777) (lf 14295834777)) (node (lf 2040055) (lf 1112519965682810988) (lf 2040055) (lf 2040055))) (node (node (lf 121506840682651) (lf 1116999920173121560) (lf 96767761055776) (lf 121506840682651)) (node (lf 3825639465) (lf 16644636792) (lf 3825639465) (lf 3825639465)) (node (lf 1144036915530088606) (lf 16577003528) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 9445881518900173848766) (lf 9445471630853560107016) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 9463472261) (lf 3195163) (lf 8781442889593360089100) (lf 9463472261)) (node (lf 29140078370853) (lf 1080962875944468532) (lf 8781713125362212110384) (lf 29140078370853)) (node (lf 96718788228421268019740704) (lf 9372026939125384740892) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 13429734148749317144620) (lf 1062947928283119636) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 81605370723245044522893318) (lf 3195229) (lf 8781442890692871716878) (lf 81605370723245044522893318)) (node (lf 828759099802173576) (lf 131954482479200) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1827023) (lf 783720899605282860) (lf 1827023) (lf 1827023)) (node (lf 141303419347121) (lf 16577331248) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 88520954929301) (lf 13087522846) (lf 8781713109969049321492) (lf 88520954929301)) (node (lf 864788446912544936) (lf 116559507521576) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14967087323) (lf 1035953272043389028) (lf 14967087323) (lf 14967087323)) (node (lf 17114833147) (lf 8707493781512778776584) (lf 17114833147) (lf 17114833147))) (node (node (lf 14832345229) (lf 954870333855924252) (lf 1153009474127577120) (lf 14832345229)) (node (lf 12416524441) (lf 126459138850916) (lf 12416524441) (lf 12416524441)) (node (lf 15772459235) (lf 806225706555179020) (lf 15772459235) (lf 15772459235)) (node (lf 70926889525345) (lf 1071931485487415304) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 9597689991) (lf 3211569) (lf 9445804899425009385484) (lf 9597689991)) (node (lf 125905424130181) (lf 954868683447631936) (lf 8781713150650979549278) (lf 125905424130181)) (node (lf 9445602264933327044768) (lf 774711501327269928) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 9298240007368015970476) (lf 990890334647713818) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 7748434236364146507923) (lf 3441003) (lf 6051225691885624573972) (lf 7748434236364146507923)) (node (lf 15906218125) (lf 1135039056821846128) (lf 15906218125) (lf 15906218125)) (node (lf 14295916691) (lf 9371909854331165917228) (lf 14295916691) (lf 14295916691)) (node (lf 2023603) (lf 96761721282608) (lf 2023603) (lf 2023603))) (node (node (lf 6789122479188201341064) (lf 14362894422) (lf 10335338522) (lf 6789122479188201341064)) (node (lf 11363446580124630417428) (lf 131952938975276) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 53332555767837) (lf 1144046255204073568) (lf 53332555767837) (lf 53332555767837)) (node (lf 14020102025499227619436) (lf 6051198663690790535176) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 88521357582479) (lf 963857191004717086) (lf 792723699068698660) (lf 88521357582479)) (node (lf 16980074677) (lf 8412471985918548705304) (lf 16980074677) (lf 16980074677)) (node (lf 1099008066820260004) (lf 1112511163147206668) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 141304358904001) (lf 5682263784414951669772) (lf 141304358904001) (lf 141304358904001))))) (node (node (node (node (lf 9518673074317735018500) (lf 3383707) (lf 9445426597056309575692) (lf 9518673074317735018500)) (node (lf 35736342749209) (lf 107213927219244) (lf 122057602613296) (lf 35736342749209)) (node (lf 4362592315) (lf 8412471988117571960860) (lf 4362592315) (lf 4362592315)) (node (lf 7584129065) (lf 9530433550) (lf 7584129065) (lf 7584129065))) (node (node (lf 900803497552822404) (lf 3408193) (lf 9445426598155821203470) (lf 900803497552822404)) (node (lf 15503515811) (lf 138551888011388) (lf 15503515811) (lf 15503515811)) (node (lf 1695949) (lf 1026930677478359080) (lf 1695949) (lf 1695949)) (node (lf 132507192058031) (lf 1112510064977739808) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 6641530511650192507012) (lf 3252619) (lf 8191093040436098662420) (lf 6641530511650192507012)) (node (lf 1071953480082833550) (lf 102265050841116) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 52232641470535) (lf 1135017068938100782) (lf 52232641470535) (lf 52232641470535)) (node (lf 16712114389) (lf 999920075568562268) (lf 16712114389) (lf 16712114389))) (node (node (lf 18143888236557) (lf 864774700667502616) (lf 8781650062872800903194) (lf 18143888236557)) (node (lf 1564851) (lf 138550948364346) (lf 1564851) (lf 1564851)) (node (lf 53332690001951) (lf 1112466082901360648) (lf 53332690001951) (lf 53332690001951)) (node (lf 70927023726687) (lf 6493974564656153624584) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 7158066364012550996100) (lf 3260687) (lf 9445471633052583362572) (lf 7158066364012550996100)) (node (lf 106113677893785) (lf 1026916381881040942) (lf 130857722298476) (lf 106113677893785)) (node (lf 17114325179) (lf 1144024266984898588) (lf 17114325179) (lf 17114325179)) (node (lf 16846266603) (lf 720657307662549012) (lf 16846266603) (lf 16846266603))) (node (node (lf 95118293049477) (lf 3244363) (lf 9445471634152094990350) (lf 95118293049477)) (node (lf 89462576903014139050622984) (lf 1026938372113596502) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1941709) (lf 9371972902526925963304) (lf 1941709) (lf 1941709)) (node (lf 70926084202545) (lf 999889283538378788) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 10671546503) (lf 3383707) (lf 990873288056553492) (lf 10671546503)) (node (lf 11216124826914795126824) (lf 117658348077086) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 117661972889752) (lf 1080969471202164800) (lf 117661972889752) (lf 117661972889752)) (node (lf 2039929) (lf 1153052358504087662) (lf 2039929) (lf 2039929))) (node (node (lf 10537361549) (lf 1144021517937393688) (lf 129753110380576) (lf 10537361549)) (node (lf 4362543129) (lf 136353669906516) (lf 4362543129) (lf 4362543129)) (node (lf 70925010329693) (lf 98415418064904) (lf 70925010329693) (lf 70925010329693)) (node (lf 70927023841393) (lf 122054918258696) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 11074117765) (lf 3408159) (lf 1062926485121712140) (lf 11074117765)) (node (lf 88255274378863047984037892) (lf 1144013270727770164) (lf 1153042459476590662) (lf 88255274378863047984037892)) (node (lf 106115691323553) (lf 9371720695450234617886) (lf 106115691323553) (lf 106115691323553)) (node (lf 132507057873125) (lf 1153019920830693396) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 927828394254614662) (lf 3342685) (lf 1071934784022298638) (lf 927828394254614662)) (node (lf 59926672416805) (lf 138551552344160) (lf 59926672416805) (lf 59926672416805)) (node (lf 14966972559) (lf 9150368781461153497132) (lf 14966972559) (lf 14966972559)) (node (lf 1007733) (lf 14764703795) (lf 1007733) (lf 1007733))) (node (node (lf 10805780631) (lf 11543863340) (lf 87971265249306) (lf 10805780631)) (node (lf 1080969475564880040) (lf 126455112319016) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 14967070931) (lf 1117019164847833190) (lf 14967070931) (lf 14967070931)) (node (lf 17114816747) (lf 5682236760618164142088) (lf 17114816747) (lf 17114816747))) (node (node (lf 52229017165851) (lf 1026906486276390940) (lf 9445723845626832846880) (lf 52229017165851)) (node (lf 1531963) (lf 131956831289446) (lf 1531963) (lf 1531963)) (node (lf 1876069) (lf 806232303625043980) (lf 1876069) (lf 1876069)) (node (lf 70926621089857) (lf 8781641045777941495816) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 11208351879) (lf 3375413) (lf 81373390077966) (lf 11208351879)) (node (lf 6641602578041397330052) (lf 107215269396544) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 21743960068) (lf 9297933724652820332584) (lf 21743960068) (lf 21743960068)) (node (lf 69826572574827) (lf 1062947928685772826) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 46731190542357) (lf 3260781) (lf 8117261028144852451348) (lf 46731190542357)) (node (lf 61026184060967) (lf 1144050654123114616) (lf 61026184060967) (lf 61026184060967)) (node (lf 1744981) (lf 1144008871808598060) (lf 1744981) (lf 1744981)) (node (lf 1859795) (lf 1112511165563125808) (lf 1859795) (lf 1859795))) (node (node (lf 85232590831888008332066826) (lf 15436636262) (lf 130852219371546) (lf 85232590831888008332066826)) (node (lf 12416622757) (lf 105564793733166) (lf 12416622757) (lf 12416622757)) (node (lf 12839366271999406669852) (lf 8855473108646722584676) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 14020102025498824900700) (lf 8117233999950018412552) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 122608365609119) (lf 1144001176099864606) (lf 8781442902787499622436) (lf 122608365609119)) (node (lf 12953493677) (lf 8855211858086892765208) (lf 12953493677) (lf 12953493677)) (node (lf 134156258156708) (lf 1112519959240359948) (lf 134156258156708) (lf 134156258156708)) (node (lf 141303956250817) (lf 6493920523659648335884) (lf 141303956250817) (lf 141303956250817))))) (node (node (node (node (lf 1335429) (lf 3260681) (lf 720652910891106316) (lf 1335429)) (node (lf 53328528777241) (lf 1035935128222482476) (lf 14764703814) (lf 53328528777241)) (node (lf 4228341807) (lf 6420241642551826022428) (lf 4228341807) (lf 4228341807)) (node (lf 1621357445350457384) (lf 135799216062478) (lf 1621357445350457384) (lf 1621357445350457384))) (node (node (lf 900812294652502148) (lf 3195205) (lf 720654010402734094) (lf 900812294652502148)) (node (lf 8486285992611741450374) (lf 116557561462868) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1679499) (lf 8412670153098246389800) (lf 1679499) (lf 1679499)) (node (lf 9372026984762366017742) (lf 1112518861070893088) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 7822230220957683957892) (lf 3449251) (lf 96766955749396) (lf 7822230220957683957892)) (node (lf 1450033) (lf 117658213859356) (lf 1450033) (lf 1450033)) (node (lf 1108007568553951382) (lf 1116988373153349678) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980549813) (lf 1071977669606621276) (lf 16980549813) (lf 16980549813))) (node (node (lf 51129237069837) (lf 954870333587488792) (lf 9445804907121590779930) (lf 51129237069837)) (node (lf 1564823) (lf 131954281152576) (lf 1564823) (lf 1564823)) (node (lf 69825364418591) (lf 1112470480947937288) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304358985951) (lf 9445453616455050592264) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 2483101701) (lf 3227925) (lf 122055186694156) (lf 2483101701)) (node (lf 105563922088092) (lf 864790093830291508) (lf 999895880608301104) (lf 105563922088092)) (node (lf 1581121) (lf 1080949679992864796) (lf 1581121) (lf 1581121)) (node (lf 1941613) (lf 9932529684) (lf 1941613) (lf 1941613))) (node (node (lf 918828892453707914) (lf 3391829) (lf 122055320911886) (lf 918828892453707914)) (node (lf 101716705222821) (lf 1135024763170685014) (lf 101716705222821) (lf 101716705222821)) (node (lf 15906480269) (lf 9150666016837537234984) (lf 15906480269) (lf 15906480269)) (node (lf 8657969201) (lf 1112518861339328548) (lf 8657969201) (lf 8657969201))) (node (node (lf 1253401) (lf 3178881) (lf 1153002877057810452) (lf 1253401)) (node (lf 97318524526761) (lf 136350046027806) (lf 97318524526761) (lf 97318524526761)) (node (lf 136353670561944) (lf 8855464081656258527296) (lf 136353670561944) (lf 136353670561944)) (node (lf 17249018041) (lf 5682227753418909384712) (lf 17249018041) (lf 17249018041))) (node (node (lf 10805813397) (lf 810733704162213916) (lf 8117360113933724549152) (lf 10805813397)) (node (lf 8120639513) (lf 136353804124246) (lf 8120639513) (lf 8120639513)) (node (lf 1585337444088922204) (lf 999897532694511624) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 70927023808609) (lf 792708305905909768) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 1006706695) (lf 3211553) (lf 8707854071681992327180) (lf 1006706695)) (node (lf 95119098552483) (lf 954865384912748602) (lf 1071986461069115462) (lf 95119098552483)) (node (lf 12953526433) (lf 1035914782559698974) (lf 12953526433) (lf 12953526433)) (node (lf 139104396091621) (lf 738675004706947098) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1204243) (lf 3318163) (lf 8781641049076476379150) (lf 1204243)) (node (lf 97318390243469) (lf 1080989264223535204) (lf 97318390243469) (lf 97318390243469)) (node (lf 13826097352) (lf 9297969755648862617644) (lf 13826097352) (lf 13826097352)) (node (lf 2023669) (lf 15839158380) (lf 2023669) (lf 2023669))) (node (node (lf 10805780629) (lf 13087703092) (lf 6493992588950267789338) (lf 10805780629)) (node (lf 483379) (lf 139649252048936) (lf 483379) (lf 483379)) (node (lf 16846119067) (lf 1080989262411497568) (lf 16846119067) (lf 16846119067)) (node (lf 16846119099) (lf 6493893499862860808200) (lf 16846119099) (lf 16846119099))) (node (node (lf 34636696870927) (lf 1134992877333479452) (lf 9445795903220870905888) (lf 34636696870927)) (node (lf 12819325083) (lf 138554572243056) (lf 12819325083) (lf 12819325083)) (node (lf 893029) (lf 12013633548) (lf 893029) (lf 893029)) (node (lf 116061638510497148122693696) (lf 9445732839631948070920) (lf 116061638510497148122693696) (lf 116061638510497148122693696)))) (node (node (node (lf 1188963496369373188) (lf 3522869) (lf 8191020979543525720078) (lf 1188963496369373188)) (node (lf 8412526040113556504708) (lf 1116998270033264704) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 56630687948871) (lf 8412499016312405999656) (lf 56630687948871) (lf 56630687948871)) (node (lf 69826438324271) (lf 1112519960179884058) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 83418980732527781374738436) (lf 3211631) (lf 6051252713483388846100) (lf 83418980732527781374738436)) (node (lf 61026049777679) (lf 85772107743256) (lf 61026049777679) (lf 61026049777679)) (node (lf 6241820693) (lf 9150620983040286703660) (lf 6241820693) (lf 6241820693)) (node (lf 2007157) (lf 1071953476324278320) (lf 2007157) (lf 2007157))) (node (node (lf 87421711769747) (lf 16644595832) (lf 8191147086930162090010) (lf 87421711769747)) (node (lf 16443154581) (lf 131953073193006) (lf 16443154581) (lf 16443154581)) (node (lf 139103053766813) (lf 9372063007504822370404) (lf 139103053766813) (lf 139103053766813)) (node (lf 16980599005) (lf 9445399573259522048008) (lf 16980599005) (lf 16980599005))) (node (node (lf 122606218076303) (lf 864783496760524840) (lf 8191345250811324891172) (lf 122606218076303)) (node (lf 16980123821) (lf 9371729699350954491928) (lf 16980123821) (lf 16980123821)) (node (lf 135255904018658) (lf 806225706689396750) (lf 135255904018658) (lf 135255904018658)) (node (lf 1157564758855909568) (lf 8707529812508821061644) (lf 1157564758855909568) (lf 1157564758855909568))))) (node (node (node (node (lf 1335431) (lf 3195149) (lf 9445453618654073847820) (lf 1335431)) (node (lf 10625756950164884652056) (lf 1144008872681259052) (lf 17180917830) (lf 10625756950164884652056)) (node (lf 8523341871) (lf 8855220867485170778140) (lf 8523341871) (lf 8523341871)) (node (lf 7449976939) (lf 999897533097164814) (lf 7449976939) (lf 7449976939))) (node (node (lf 1155211) (lf 3342661) (lf 9445453619753585475598) (lf 1155211)) (node (lf 2751782921) (lf 1080980468130512980) (lf 2751782921) (lf 2751782921)) (node (lf 1695883) (lf 1035920280117837864) (lf 1695883) (lf 1695883)) (node (lf 9372026984762097385646) (lf 11006271524) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 5838675991) (lf 3187075) (lf 129752305074196) (lf 5838675991)) (node (lf 62125695688745) (lf 131951865233436) (lf 62125695688745) (lf 62125695688745)) (node (lf 16711868617) (lf 9150666020136072118318) (lf 16711868617) (lf 16711868617)) (node (lf 991351) (lf 1112518865231642718) (lf 991351) (lf 991351))) (node (node (lf 51129237020685) (lf 1026904287253135384) (lf 8117306070738196004896) (lf 51129237020685)) (node (lf 2023575) (lf 14362935382) (lf 2023575) (lf 2023575)) (node (lf 140202699612319) (lf 806234502379896840) (lf 140202699612319) (lf 140202699612319)) (node (lf 140203773386943) (lf 8117306057544056471560) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 106501) (lf 3424537) (lf 792710504929165324) (lf 106501)) (node (lf 11208532131) (lf 98965375418420) (lf 8707854091473201627184) (lf 11208532131)) (node (lf 70922862469153) (lf 9150611967044938924060) (lf 70922862469153) (lf 70922862469153)) (node (lf 68727060930661) (lf 81368558493716) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 9961448981879698046982) (lf 3408215) (lf 792711604440793102) (lf 9961448981879698046982)) (node (lf 6789194545579406164104) (lf 125357412614240) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 5302181903) (lf 9372080988917983051816) (lf 5302181903) (lf 5302181903)) (node (lf 17248952559) (lf 1153057305299779620) (lf 17248952559) (lf 17248952559))) (node (node (lf 31337759285257) (lf 13087473688) (lf 9445723839029763080212) (lf 31337759285257)) (node (lf 132504104607919) (lf 95668786282536) (lf 132504104607919) (lf 132504104607919)) (node (lf 8255152219) (lf 1144031966519083094) (lf 8255152219) (lf 8255152219)) (node (lf 8389615723) (lf 6493884492663606050824) (lf 8389615723) (lf 8389615723))) (node (node (lf 14832378013) (lf 864776899690758172) (lf 990879885126320160) (lf 14832378013)) (node (lf 16711622837) (lf 16107044960) (lf 16711622837) (lf 16711622837)) (node (lf 1585337444088905760) (lf 1071955126732570632) (lf 1585337444088905760) (lf 1585337444088905760)) (node (lf 70927023611969) (lf 8781442887394336833544) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 2617368583) (lf 3326245) (lf 8781650055176219508748) (lf 2617368583)) (node (lf 95119098552453) (lf 1080966174479351866) (lf 8781650099156684619868) (lf 95119098552453)) (node (lf 106115288670369) (lf 9372026940224896368670) (lf 106115288670369) (lf 106115288670369)) (node (lf 139104127590573) (lf 1112485875318915098) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10403094675) (lf 3440993) (lf 9445732842930482954254) (lf 10403094675)) (node (lf 130304007577741) (lf 1144039659006836836) (lf 130304007577741) (lf 130304007577741)) (node (lf 16107798728) (lf 1026930677746794540) (lf 16107798728) (lf 16107798728)) (node (lf 2007219) (lf 16577839214) (lf 2007219) (lf 2007219))) (node (node (lf 101715631349897) (lf 13087801408) (lf 8707601877799440515098) (lf 101715631349897)) (node (lf 1532083) (lf 116559775957036) (lf 1532083) (lf 1532083)) (node (lf 68725718605909) (lf 1080990361923141728) (lf 68725718605909) (lf 68725718605909)) (node (lf 68727732019293) (lf 8707502788712033533960) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 88521357615255) (lf 878297595452440606) (lf 122056797306916) (lf 88521357615255)) (node (lf 12953542829) (lf 139654889193596) (lf 12953542829) (lf 12953542829)) (node (lf 7315693605) (lf 135799081844748) (lf 7315693605) (lf 7315693605)) (node (lf 141304359002353) (lf 78074720927756) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 1188972293469052932) (lf 3473719) (lf 6051225688587089690638) (lf 1188972293469052932)) (node (lf 6912548903) (lf 1144021520621748288) (lf 6912548903) (lf 6912548903)) (node (lf 1468229559387742214) (lf 9371729708147047514152) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 110621361578709332567834702) (lf 10737836064) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 86321931657363) (lf 3309935) (lf 8117288049742616723476) (lf 86321931657363)) (node (lf 131403519221927) (lf 13423018008) (lf 131403519221927) (lf 131403519221927)) (node (lf 14295916693) (lf 900818893197967406) (lf 14295916693) (lf 14295916693)) (node (lf 8389566565) (lf 122057803939910) (lf 8389566565) (lf 8389566565))) (node (node (lf 102815008776339) (lf 17047249022) (lf 1062934181703106586) (lf 102815008776339)) (node (lf 417815) (lf 12080382004) (lf 417815) (lf 417815)) (node (lf 1135028616763703452) (lf 9372063008604333998182) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 17249050861) (lf 693629114103578632) (lf 17249050861) (lf 17249050861))) (node (node (lf 8191075032088930599054) (lf 1134999474403246120) (lf 8707863092075386617892) (lf 8191075032088930599054)) (node (lf 16980025501) (lf 1143997876692320280) (lf 16980025501) (lf 16980025501)) (node (lf 1108016365720846502) (lf 1112473779885522958) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3227907) (lf 6051225687487578062860) (lf 3227907) (lf 3227907)))))))
set_option maxRecDepth 524288 in
private def p38662 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x297c3df8145154e20ec3a3880f07b621e452b840f0705202e08f83550e1203c44058142944b1c945338a6d131e138438480f1023e050c41d883d101e202445e88b7020a16bc27d499992c214941e583c507160e241c3894b074e0d941aa837f0e4e009400989e304ea2664533898f14e21c24078811f0496050c1b689ed8d2a20f24ccc02300260d9408a83a70a1a129c24f80a30142295408f89ed1332168c1038a250f7e28f655388418e1203c44204a25894e143424f85a3152e2af456889e901e2092c2cb910e93db27b4562860f157927b61d3835504361f4c0a28a9f15ae20f438480f104962024438836c93cb0e241c387a30dd217e24f1c5c50bf5266634685fc9327223c34ac92710e11a3e3a987a48cbf0e2c1c380a30142082410781fd13c909fe13f827d153a28942fe93170d2a2a7c3de8aa68bdf0e9c1aa82a7053e4a441b64441901e21e41c1437f8e4e197c39c85ef07020dfc1df83cb078a0e8c1c3894b0d1e149428f8a95147a29ac4cc8aab0e1203c43e587d30f7e086c55b8ab315760dac3a388710f462024349888f08811a3e393865f0e7217bc3478a850e4e1ce41e5852f078a0e2c1c389ed0e4e1ce41e28a630e4e1ce41c387bf13c60f2c4c949e3823a2a4c3a387a50b42278a4f6c0a301424bd408e8a8114f627b43df82070b422bca540c7cb14c5297e55187cb14cd28a652587cb146d197e388865f004a1c44009870d04ea1c3c385894b094e125c0118a290a3e148c2bd8115150a2a0452f824b1511297e4c980f1221a15945474a5b935a1ec44d44a2b804a006c3d187a50d261a3428a930294531c3438586d90e4e252c5578ab715561f2c3e387b114d62acc55d84290c0a1e8c3468ab08bdf17bc292868f8a362a0a220c441145117be34785ef152a147c5404441863a1102347c3bf0cbf28f428f8a388bdf0f1438485ef0e464c64078865f0a3e258232fc35507460e2c1c380a3014229ac1b58871101220f40a08209041e07f44f345ef878a0e241c3894b0142197c5158a6b14b617bc13e8a29062a1a3c34a8ab30f7a2aea515c3c50a3e28ac5314a318bd6179432c826e9457252c32f83890e4e28ac37485fa8cbf197c5454a2b870e0e1405183db1296197c98c80f10e120e8c1c480a1146221045688a5d0f7a17bc562827d14561a3c18a484186aa086c0a0880b90820dac405887494630e1c1c280a307b6147c393894b0f461a3434a8a850fa6297c518827d0bdd4c661e583c5070e1c9c4c789a114ab266c97a87d30f7e268c4d687470d1a1e8a32fc27f0cbe17bc52a8a5b870e0e140518a5b07b61d4c3a68abb0f662ada545cab10a3e2a2a52ac387070a028c28f8a8514aa1efc1ed87531525197e1e28a6b0a3e298a2f7c70906aa0f2c39a83c50746103c1c18879101e21bc1b5836901e2090c123824b130a267c97a865f0bdd4a3e0a08383251e20ea98bc2930d1e17f298ac70b0e714c4e214874726234c243d2530f833a4392986c6ed07414c2e011801b0a2a07a409a5309894e127c05180a1004e009400d80130b4a048c11681fca60f1c6c1bd530583fa1692564c74705ba1e2a53bca770fa62b22981c29707414c06872819d1fcd4bfe97e8fe903223fca97ec197031e43fa97dc80b10814be62d0820684cf0d7c13352f786be1ca43a986f494232844124824714852846508824b14050dee1ae837aa5eb266c4d487cb131d4bce0ad8092a5e3027c977d1d924220b4c81852ed8e820f461ab83d084cf1d4c13352eb925e22f2188c7470f450c3e187839506214ba60ab81b904754b9e07b92e5913620e647e8838a5c715340c152e18dd2179a223c411088e0e0c947888ca5bf1cac14785cb0bf117a62f486db0bdd32266468c850f6e322296ec387072a0b1238cc7190bc94b6e1e382c6a5b3013c93b41b5836a4b5e04f804d0165114623084510741239644e8617100b201447252d5813e0b9425b804f01694b4e95992d1a56e23b647692cf921e2262966c4b5009a070c05952cb922e21f2577caef15921efc53b52c987820f1c11c42d785ae02d2963c7990d3a12942d152c5851617f2161c2c307120b22091c12502461694253802ea58702840684a15852617142fc49f1942a182c4f852c1807a0b3495fc0a9257b0cbc95dc81f1242219a95cc6b3256549de04f9276a56f175c01c8470a56b02a4400c8211002226423852b38bae191a958c823255f23f446552ad8bbe011423852ab806e0a9c03c52a98c5612aa953c6c909b54a9644e885d91ae2172951c6bb0c561992950c2f501854a7e26584d8a53b154c25540a9813202a294dc04505424a6602d80788187026c0615297808a0a8c2ed824ea52b144436a88bf124e2412450c91f11414a4e3548646a5230e0c437928f925e21e2946c2b901214a2e03080c2a51312bc35d928789921362942c2d90cc94a0e40e9281923e20a20a6c14d074149fe408927d923e211293dc847124220aa93cc8f111ae209293bc4b1016949d626580d089bf125424e84d689bb137424784de91c3238c470410589c2144207fc0ff020a00ba939c4cd0d3d35ee395828b0741099e21783da84b7096c133802e8bff0a4c2ff4cb7996e35ec3078cb2996f18043028cb69aa318046a85271851617e2937c517025214da936c3a50885347e193831b1a3d097e12b825f005d) (ReplayFast.packedGroup 6 0x3faa2f7c0130046092c2bc83f907e6043c4c189f9136227cc3e687b701da280441f84290e8e115c48c4579894e125c2bc857d038a17ba32fc9690f6e25f22f7c24b0af2125c253857b0afa17bc1fc8401147117be125872f0af214c424b84a70af615f401280130596197c2f783f90f1209bc4d989850fa228dc53389f7131e29f412380f106fe43dc10889e0930b0b2c012801304de267a2bcc24b09fa14142818579037e28c43bb8789130a08d44d989bf0f9a1f444fb8a7514fa1ca421a87a30d1a28f24dfc24b136627e45368ad10f9e1ca421a8ac50f461a3452149b38f6e1ee453649858496009400983f307ee1164225845704de261450687cd0f6e286450f87290f461a344f8498584964bc44d989850f6e267e4cf89f893670c943e689f8930b4bc448c83191309262e349830e930b028430586110bd22b545178adf15ae1a341874919804a006c4c189f313fa28044d887290f4a03b43d1930b0d1a1a4c14b8e39074121864308901123115e651885790eee1e244c2898313f226c43e8821713ee0fcc4df89f2930b262c5258985147e266c50689cb01da0fdc536821521f126161da87b70fa2046c1fb89b3130a280c10b89bf81da43e208dc0a3014228dc5038a7d131e26fc1aa86fd07d603b410b8a5306d64394438816b1012278441e843503fa046c0a04a4b87e60ff451cca070fa228324c5c4a9004e0094165898b06ba0fcc1f38a3914da1f3c3dc8ac515a21ca437a8a4b06f60e1c3d1868d0bd21732525c025002609cc2e28a438c162b0251cc35d0596009400987b70fa229f44c78a53137e1ca410b86f514720dec13985c5147b182c5394a39814602841c3838b03fa27840b5914e93170b2c012801304de262c4cfc6110bd22af24c5c09f133e262c4db8217139f46648d782d32025267e12386110bd2273c4cf821701da43da518c4a7092e16044f689ff07e226824ffc9f90f8627fa514ca3f0f86292a508c695122527b64f68acd0f8a29b24f6c7c30fa229ea4d0c6130c1618444f687c3157a2b144d08ac093db2b9c56e89a115c1080e21381fc83ff07fc1cb8202934317144d0480b9016067c481c1951ff920fe051809f120620fa4f2c7292625268601280131461266640f88579242215a4a5c5e50dd21e2a1bfc43506fd20fe051809f107d240e97f9300907f4bfc877480b8146027c80c90ff032645422f7c4a7092e028c04f81c907fe15ea21dc5c50bc90e9e48b883e86ff028c050813125f1092e4ba824b04fe0dfc2928a3886ff09fc125837f0a1a1c9c4a584a7093e028c0508a3f074e1c3439c838707160f1451b8a290fa61efc5238a4f0cae1d1c3c587a50cbe4c121d3c27f147e14340138023094e13b439384a9004a290c1d38739070a0e1c1e28a3714521f4c3df8a47149e1d1c37a87a30d1a17321d3c7270db21c2c5148a4b0f8e1ec45238a4f08521e8c3468605148909fe3938711077e1ce2125c02506ca004c393827f0e721c3413a870f0e161bdc36c894b06fe10ec2f7824b15462a6c3e387b1153e2a9c21487a30d1a181454e424b92960dfc393827f0e721bdc386870b0e1e00941b2801304ea17bc21d8497094e15ec36f86d9074e1434011801b04962b743e387b115ae2b7c21487a30f4a1a343499309052e04544cf83a110164c2c508834308cd092e24b84a70af61434393824b0a562a3c3d88a9308524c42125c24b074e0d940118013022a202c4d48a5b08521e8c3e389a30c0a22f634689a090170d54392811f01e20db4886886f0b5e203c4cc45ef892e129c2bd8013074e0d941aa872500462a5c55e8acd09c2092c542852b022a266c078836d221a21bc3ae85d310f110ee1d383550e4a202c45e8a97157a092c1b48871101220f4542852b25ea047c0788141028610ec2f748bd90160e9c3e58a5f15ba092c45e92f50a562a3a45ec355023e03c410d836d108327b40a0480b892e129c2bd801306ca008c5338a6d14e229ec125856514c614ac08a92f501e2443213fc94b074e0d941bf87250a1a1c9c253849f014602840118013070a0e1c1c583c50e6a0f2c4b08525022a09fc4058a6714da263c38480f1023e2104529890314fa27943a387a50b0e169408281fd117a08244078a25907605024f2ca6714da129c24b857b14f6159488d49038e4a106c2f7484181460f6c3a6875314f61ec453e480b8a1a009c01184a709da0e2c1c383850e4a202c08f8841152e1c2407889e50dd2240c52e874d25ee2b343d98ad092071c24392890293cb028c1ed8a5d1207103c2f74879901e240c36a4841823e0e2c1c38385074e1c9428687d30f7e21e44208a9f154e1a344f24841823e21024ccc8bd020921e63df88791332297c3a38aa693330e9c4204879893e009c3df8023094e13b41d384a9014600941ed86f50b9a21e42d287a5147921e63e580a3014207f443c8a6114be103c38480f10bdd21e624f84970cbe1e2c32b84da8cbf129c24b865e9017009c01184a709da12a424f84970146028401292f513362954405427f86fe14340138023094e258429284ed07961cd41e2838b070e0e144a583a70e4e12a424f8497014602840128999144a09fc97a899b10171f4c3df89a3135a1d1c37a87a50b9a169432b81fd0f16197e0df857c84ff0e241c38385074e0d5439280a3023e202c54b827f0cbe)) (q (ReplayFast.packedGroup 6 0x20a6414891f102122d60ab823a907f40540cb91b68c8322d42464579921e2052106c3750585080e277857a803719044bc820307f2006a101c20d003608244f28579003608243f0820313c515e64db8944841b15e44a0820d12d115e600d864107f225e224fc5791259006e4ae80a3041202844fe81ff094e006c24f85a3140220fc49e4a01843625a24ffc82b11d72484475411b8f56046a4fec01b094e127c2d489e293f3264c1b549f38a6a14bc3f189718e1e105a00dc01b12b9080e25380a3093e02842d485a30a2a080a439c4290fce119a320c75b041212a425384970146127c050896910e627cc4f189f9127a08444a28427136e07f41fa8515129e168c3f389710cce190490849f993c621cc41f89f7894e127c98484290b45278e10480a3014207fc4f149f38eb627962538497128216044f24873814208244b4875b094e028c24f895d0f96006c439821b242a1fcc0ff893d0a46168a4f2c0a3013e279480189f1833a45d21e9c35702d60f4a4f6c35707a526de05180a1136d27960c7819120812236446892f925e24b24f1c945014602844f19177039a430a4f1c0a30142073c0e9908293c315140ec816e93b30e5c23349d381b605ba4e8c8830151272e41588979242225a4dfc8ed08e126ee3c48580936f109c233838b03f9267e0b7899ba4fa20724c7c8dd014d2466282857c91bb11bc441c8271116227a091c8a5121e20b200dc2090146009c01280130036127c050887303fe168421a81fd024625a410d893c90e72514109896890e3056c0474841922e21ca405c92f1105202614585fa8cbf109432f42c990162502125c84106d5046e08d82c9049625f448c465f850e0cec185424b8592092c08d45b982c2023a125c3c112e2092c21dc7272629092e12589748593046c01280130cbe0f041a283f707e610ec366865704ee26cc164443b8d76197c1f983f907ee0f8c08d83450782263c25484a7093e125c01280130876082422589b305860b1c1218277073a0a1c14587130d421d1c3d2878b0b0e156c2be89bf0a4e20244dd8a3506aa16e2404c357136e25542dcc3ab0dfa0da44388809107a23742dc899b133e03b40a049b7939626dc2dc83ab0dfa0da434a88dc937f127c24b84d69367127c24b89b18906135a21dc11b0cbe0d141f983f7078212a424f80250026119c1ca8429084a0b0435082770e2610ea32fc65f131d26b627e86f493531c4c32b878a931f263c08d49a1884e119a4c7c97d12e9261601180131307055c0874315850e0c524bec72707924c524b0c4330d35246648c8ac515c61f4453a491994ee24643e68a6c92331f3c3e88ac48e730e541c382c68cbf25a43e8895c8bdf197c57744178e4e0f2439c43e18e4e1ce2125c7cd12d1046e1f0824b0236197c3a385ef13f229b43e78ac50e52182c3088ac1082e2af22f7c24b0fa2046c1f0865f0f9a29d43a385ee90ef07741c192cb10a1197e4d989828237046c1f0824b0cbe20fe29089608cbf279432f43e18236092c4f689ff1232263c1e18729085221dc4d6883f13620f8411689a912fa0e841ae89a092fb092c48c898f13da10a44c28729004a006c4be43e1823621dc12589ad107e26c44f68919131e10a41f089850e520f0c012801b08ce0d0c205835d074225f614b897d0f461ba42fb49b1829e052c405483f93961f0c4eb480b901620fa4d6c877049627b44c7842902360f0c48c89ff0146028404f822f03920fc40a581fd134226a639484a7093e1b6436f87a51456169243bc24b094e125c2bd850314612036406887686d70d541b549a38e521d1c3d048b7924e22da405c0e90146027c40580a3013e06640c6819b200d262e1aa80f106d5203e39589e28af324bc48843e181460dfe1af875307b5046e4b483e104961edc08d837f13160fdc50f437f84961f0c4bc811b04961f341f0837f07ee28621bfc11b08521ca43a387a307c2092c34683f713e1046e12587d10f6e1f341f085790e5e008c00989ed140e29d44fb8a7d0cb60ed43a3878b0802292c38a810f0a62046c1bf823487c3092c1f089b3101e260e53e87d115a1203e12583e1101e27e453687cf13462b1248ac891117b245c48a480f849627b43a387cd0fa229d42f7c9f70e52182c3088a7314e2105e34685c50bf20e543d143e18af2092c2f7898f13521f0c1f083f11306275a1f0c919131e261451984290e5227fc1da8a29117a0d5437e824713ae0da430583e110de2b84530880f0d1a105c44187a30e760f424d4c24b0bde263c48c89ff13471ca4305861115822af434685c50bed267e08f811d15560dfc4f4498f93162b443d68acc93171f0c3db8af2930724644ff80a3013e25a43e189a9042e2614519898308b246ac8a7819720252616050833f1315260e051809f063248348b28197206125f6012801b0d1a1a4c14b491992322b143e18ae692331f043e68acc917b062c4ff82cb004a008c009826f021e28a42058919117a108c39487530f4517be12585790596009400983f907e609bc2f7897d1233004c011810f130626143db899b123228fa4c2c9ad149e246607682471231260e4e587b713b125f60098023021e1ca421487470f4625f445e86130c16274c34689d092fb28fc3e68a470d1a182c52248bd848e184c305891901da22f44d149198146027c88690e7032e) (q (ReplayFast.packedGroup 6 0x29aa999c4f708e94cc647f8682a65f150443d532d8a82036c0b9532b8bea11f2994c47d264f1a0c992c8ff114d4c4e02582b901194bf606f8182a58f113c989526f8066029a936c3052585245e2a289169ffb015c0604d5185a2292a0aac14702aa0e8256fc30509a22a0255ec057018529ae06f8110946708f41c14a2f85ea4a2a4f0c1d9120a001c060499f8c3e0bd4342498f856a0af41d0493d88be2af2456c23d115924e63708ade924f02644c74925813a28ca490c03f2569247e396926e922f00ec4cf40d389a2034a487c4cd258d2436264893c921713345174909899a24f2483c4cd14d5241604e89e09203064c97e42d7813e0b5a288c7250a21041639281048e631c7c39847938e421e4a3cac7210f291e46390879087ab0d5c1ea4175813a05d20b6c09d02d905ce04e817282e302740b848e38c0635420b7c09d02dd031604d80c486cf0d541b3436986aa0da21b6c35506d902fe04d80be818f026c06340c18136030245cc40f24d9029e04c80a68157026405540ad813202b2449c4cf1ff9222644988889087224c42148af922e22ba42dc91710b5222e48b88b8900f222c403485f9116217a426c88b109920ce445883290ff248443f47fd92421ff245dc8e3117508f6480823c91eb249c48248e7924e2492442c9271109235e46b89388fff243c3ff48a5921e229243dc91f10f51fee48f87fa91a3247c47a48b3923e234236ac90d0da922c648586d4915f241c36a48ad92121b52314c8e70c511236458848c915722bc246487f915a123243ec8b3091921ee455848c870721fc1c1485b90fa0e0a401c87b070508f642d823c801f200c00747fd8ffa003a403c807001d1ffe3ff800e8ff71fec0075317834602cc2498182a51712fc04d928a90131cac40443118e520c42971c72b262d4b1605192e2942b1cac50a52758e564b120c2c0a3030906060518180830f028c0c3418981460622066c0a10199035605080d48f431ca43d043db86be0f6a3d4c7290f511e8e39487a28307028c0c144ed88d213b205bc09f016d02e604f80b88163027c05847a78e521e9a073c36301cd17ee39585fa8bff1cac2ff45f78e5617da938c72b24e117e639585f88bfb1cac2fe45cd88d61732067c0a1019d28fe0509274816b027c05a40b3813e02ca28bc72d0a2d034626880d08dcf1b9c51f53238996295a990c7e912f94b3604f92cc91fb13bc2be48fb8d0a166c47d88d591fa23524cfc0990326036c4cf80aca63f225c40952f18a964bc298ec2990b9e09ca98dc48f093615f298cc2fd074123fe46b88fea62b1e3c342531388be4c12988c03f05a6177c95a530b8136204c4158077018204dc984c1cb04654c16034806b0741293e04f84b5149d4c0e09b8232a60311c44768646a5ff027c25a81bd008e02ca04bc4ef012d206e445881a812f143409b852e812b02540088096a5f312b426d427980b628d2138c279002e09c2068c0a100de0c1c06852f789ca156297ac1f107414bc62a486f491030e0c4498880908f248442348c78052045242bc857118d3ff6050855303ee3ff2965c2ab00f94b06409881f9242207a69ec43f0ec634f253fc033156129560518a5494df29bc53f87b714f1232e46588fd11354afe2a3857ca1cb0f0411d4ffd830600740674cbb8ea21e92579c033055602a4577d2bb066928f60198a3c95cf32ec65287b7197d28be517849312792b8e03380490119034e05080d295c30aac5a24adf8dd218cc2fd86a095bb12c426d4ad7973a2e4c3db8b9894db16d42b840d3819e034c0108a6c95ab1bd4541846b09552b160b082389583055c1194abd82c608e255bc01110a522664878899256d2ace155807495630aac94c4905920a1b52557c04d0352037c08b4aa7824a10c40fe4855803e09ca429c01f04dd211647188528443211442a8220953f00fc2eb92b4953b0084255481589de160a03fc869121e205403ec07f000201f24dfd2b30bae26fa54dc05714b92a5607d8837921e20da549c845123e2252460c91711812a3e143830c90ab247c42a4a8b8a8e1602544c067150b011c0484a838c6618c437a4a2f83da28ba540c0a101a523c601f88f1015129f613a8373074123c641288d711e24aca53dc0a3095529de25684d694eb00ac2554a73826e0442538c4ad136129b634584aa94d71afc3cc869c94cf11ac37a4a638b5e15c24e9c373022912262298238890b122424289d294c3054c04748279116209a42cc8fd10b1297e49088c694bb0aac03c4a5b8146037c9714a578142019c0674a5581be154c0c14a53896a0284527c1bd0165292e01980a8948f124c2478a458e5a1ca42d14a438bae176c9024a3f87221bc42fc48e591ca11c251ec0a7103a207c48f8921108a204c0b7800700f128e60df823a946f125c24780ce946b00cc03c4a33831e279406d899e909723f44254a318d821a72517c7990b511dc63b8877b0de928ae18586a094530a8c9604a07940e02a250fc2d5068d28662d588cc88a7114c23183a0941b0d8c1b0802e940f49e43244a0385a2280601982ab257d27f639986f490db235c436498f807e263a4f2c0990076066405349e383ce07ac1d045ab91ae23c22d3c5ab0936169a4dbc49d094a1692348c6910d1212aa347c729085e1a3a3d2c7290f4925161e482c6927b1afc26d492d80ee) (ReplayFast.packedGroup 6 0x32443018c8e9a9f353c308860b1a8d353e6a786051a9553c620994ef8f8a0ec43988915922a1112a76c62b0ccd53ae3a387a494c714ec531549b813607642a2949b018153a62a384cd0955539e01e82d301511af635e84d10d3549ce3cc9272a9cb185c40288a6a9c710d43d454e183160b2c05654df8c3a1d6c33354dd89da4f2aa6dc57d0b0a14e43ad887b11d2192216bc04f05ad536624e94d7936e168c21a87a2a8ab515497e54d583da08e2a69c4a50cc953460d394cf8a9a15f2a66c04d038602e29f5c03527d5532e27e85032795532601994c7833a029aa62c1bd27c5530e0b1814f07414d962669364a9834d7440854bf8342079497e53c98cd619943a493c8a78f154c9e354bd8ffe2082a5dc4cf03da033aa5cc1cd0181217e42f88f2a8f74cac30f947aa96f1e642d354b588ca08eaa59c05b274700cc9d154b18efa15eaa57c0330c8e52b693c80a8a957150443f537b81b64deaa54c03b0151529e9408864a94b130c0e980c4a947175c3599300a9434a04a3e4093803a024aa4fc55304095276415889708dd29ce44a8a72a93720cc3205499807212fc7fe89cb08e129560fb8a54a92f11c444e889f10ba206c127800900f14a6e01c929aa92b1acc9695493826e0452a47c2cf291d52460ad8ae2a91f187c43e943aa91b4a94127548b85320d2aa44c81b00f1521e9b88470a90b4c64a41c1f9019d4d2e00e8114a5374a6c2ef934aa903001c03a487d8b5621f2a3fc0450bbe11d2a3ec061097e0302a3dc8a5115551e64159477912e4ada539c03908de01dc2778a72a8eb151c0e18918a8e70bd406252a1898a4a82a38c4b5036202caa37c4f7272a232c0af546d85ea51ae9459469905a229499554678ec616d42ba546587360c32a31c8b31189518644d889f1072206ca3080f6a8af010c02d9456a8c3001c03b545f900e227c238545d89de11baa2dc0db282d10be3a9842f0f45516602b804328af4fac98f9394a8ab10b40c3539580864e52a29c2df016951460e985b12811513602d80352899513e957848ca89b4faca25c81128932284995544791d64a4aa22c15f280220cc4675443806a015c9f588131022211c9409404a88312fca1fc1cd1ff950f64528848a877177c949543380ce4c644c79432a873072c97e5437904e02b2a1ac3a12867056457152938c3e4a4a0a8c16502a20e82a18c4c110f54c660679319258550be972846ea85b20040564307860e0c241d0542b8a024f2aa14c15b00ce4c4aa13c1f903f60e8298cc4312631509602580672519057e2d8815ea84706b4a10c0df030d507e409881f24dd507644c8820a8370e1c100541982ba08fc1d05417839e15140b753a383324e8c9f549d382ba274aa0ac06d00de0e8297ac1f525e9504e45d88b0917f138428884fb116e22fa9adc541039a4d6c0b75411803e09d2a07ca83253950362778926a81705740a583a0a813500410f940790b220ba979c04925e550062619400a80b0734242c4850181500e06d80f6a803074c06053ff81be4ff6024850502b604429fdc51309d94fe60cc93eea7ef018425f81cd031e4fd60609283014d4fce25987830a12160a94ec0a325394fc602b8076a7df00fc2eb93ed9002029a9f5c13d00ed4fa62d7856ca7cf011c05953e5896e0b9402780b8a7c712dc16f80b6a7c3220c99953df9072208a9eec2cd01514f6e9e6928aa7b3130c0ec80c4a7af096401753d5821e1c740884a5783da133c52b526d89a249b29e9c4bd0bea11e29e8c03f059a4f3e2ed92b4a79b20ac40f80a8a79718bc9e4c62d0de94f1e0f28182a78b036c0c98904a7871b1c3be8666a78311f49dfc2eb0be21a6a9dec8050c354eee97886f50c5e12aa9dcc5cf08e14dae25e936aa76f206c03d53b589862af29d9c29900f14ec607084eca75f00a4139411988fa048c94541138232005408953ad8542292c9608a34a757058c11d53a980660a9c9b7931f14694e9e2aa86f4a73f4e7c53f53a583264d629d1d2c1014d4e86166929b273f4b04525539d833e13dc493536d905620b440f88970af24db4525539b89ee03da314c8af0c514e66451881f01594e5e4c7808ca72b13dc23753938ff21fdc9c8c7470f514e3e21787530f514e363568a00a65712f4995538b891e12743325389819e01b41d053878c561af43325341898a4d029c2c84b09194e0e2e78664a703016c403889f08dd4dfe1558079263e11ba9bec04b00ce0ae40b0808ca6f71514320884d02dd4de62a0817282bf14ec2b7414d82be05329bbc89f26eb209c053537388f64dc4237536b8bb64daa9b8c8a111294dbe2ed8470a6db00fc13c824908e14dae23885f5112a228423e53699146207c0535367914220429a7d2cf269d4d569aa9362a687010c9a1534f80864d3a9b2c7990b454d8e06d819502dd4d861d0935f825604bc017535da50203029adc84b105e03029acc0db02dd4d5e3b186b50c9918f631c85728c7713dc021863d0c7615cc4659332a6ab2a4c9995353803a023a9a8d32f11294d3e2eb9332a53b133494e534d8ec61ad4324534ba63e11c29a4c16101294d1e00880cea68b4c1404653438c8e23b4999534180ae4a8299fc60f00f14cf60d092fca67717d434144818a1a120299cc53b0c814cde2a08170926b1194360834e9113222449a5335833e00ec0564a6b8342)))) (q (q (ReplayFast.packedGroup 6 0x572637e95c8acc70ae4139566188661e9ab2fc7b32cbb1cf43c9565b88560f6a4c9c99308894d769ae926eacb31cf420a886f0d2a2034497888f12561e4c22285b10ed1595e398876911cf239c4895619898a586213dc27b10b553be37c94eeacab10cca7556538b06173c2778474aca31e042c0564f8e861e4aa0fc03300ae507c03c564d87761c6c132837aa783173c9f64acd8c1e4fb2551c4bf27812a5e36192f8938b2714566856b152d275e3c48666937706fc4dd49c5938a159c2b48aa2938b27142b289d6ac974b3c45549e78b1a16444f3531792d625a40174a3783c2068c98b80b3003a28daaa0c4312a815926282852e90e3012443856478f3607bc2d456138e1a105a2ccd6130b31236641988d8a94f0314a538330815706740555645865e0eb41985643838e58a2b20c03d27b958fe3c386f4ac7b07840d2818115020f5c186563b80b201d2b1cc1a925ad58de01a813d156558d69a082f52c61569e26195a6ac670aac1995631a94e0cbab14c04f2c5158be25881b4ac5b013c17080b4ac57128c350562985c202e2b13c7ed04755866b0c80c2ac4b018499555bf826e089a0e8cabd04fa015c060803300ee047420e95be80bb01740e880c0ac47056c04a5621846e587e02b813703965306a608076ac3b0b2c1a3561b879610ea42ac01110a9586641888ff0d09585e25e95e4a64f12f499395e4ac2b17142fb561391b220cc0605367a6ce01eab08c68f0d41583e09b8238ac1b019c51f560b808e49daa25c05b28964a6251cc45914714f9e25a81b127cd038e07181df030558260dd80b0ac0f0dd4137560583562952b01c1b708ba1032b00c2b906a157fe2f185e10de91856397827f0c321854afec2990b9e09c247dc0cf2586072c17588faabf7133c06754d38926534aafcc3ab06d957de0e98ce294eb028c2ab83d914e954be25f952eabeb12bc3c481bf0cd216042f185e125e14f06030928111424f0406155f3896e0b9c05b42d789620b5aaf8c541032205baaf7c03f08dd54be450928100c254bc06095ed8a1a5542af5c4ad09a957a602b93a8abcf12cc25286510b05579602d847cabc70b4405448fd831623f22b6c46f119615b2229c0cf047201b40378452abc30a9c88955df913a16ac32255dd833a4fbaaedc6db0a155766948898aabaf06749bac57126ea233aaeac4af0d8a1352ae9c99b014d57463bf8662ab9f115415b8350a5634ac405555cd8a8e52c625994b0ab97048408255c987561cc2ae3c4b127cd533e0d894ceab8b131c28b55c383ee0622ae0c0c3018201e4aca811d083a09f4adfc3b3251d56f6241815b0a6d247e48f852cab77016c03b55b98bb64fb2463c051118e09daadbc2b904e113ee27084faab6b063ca885559897e5562ad9cb212b632c6c3088b0894eb29d40c3541180225042ad7c4c709ad2846508836cab5b2084967936f808a4dbaad5c051022a00a413a55a9897e54ba482c0db1209569e0ec8ffcab4b180c5d255a38996033aad0c4b5037a02daacfc1c50225567637d8730ab3710d43d355898bb6175c8554ce380ae530403c4cd786be0d74ac44cd199ae338c3818cd099af1c243808cd6ab33163c45f5597824a081aabbc10d2aed565601c8076ab2700fc054492d80ae24b4061559180ae016c70a558f9c12015c6cf558d837e562e3c0857eab1306fc22e8781080d561e1518caaab0b225423749e1a4fa4a0426189e0ab07175c23855818d7253b2abfc883015955f623892a5a54a0952abdc05700c23d0298fd31f25314fb601f93ecaaf304b4017484b9096208c05655778e3a0deaabac057017d24c647389308dab203436a55738b1a0412ab8c92f11b509ae13585e8888f0c7413e8446818f018425f80c6aadf0aac1518fa2aadb0b44ab44c418c163102ab5c80b124555a601f89d108dd559e252849b2acb1cac3948696aac7018402b8fb6aac3015c03c555f80a2043a9bfc03926fd557601f937e894f2a7c7f040718942129c1c9807114194f669ec927b1209556e00a80110269556625d90daaaaf132435f84d4a6bb015c9ae881c94631e64518555583ee4c8aaa9c2d10d521922aa8c1cb0b49553e0cb854102dd5536023808eaa97067ca8b92b1a56215baaa4c89727291616030847c8aff15fc2498584aa8f12c40595443831a510aaa2c12f024a023aaa1c03f298d55060478091050e05422bad2af0ae954fe0239452aa7b132c26b553b8f1e166aa9cc1c705b602daa9bc015016554d61e382c4aa6711641a65531834e4b12a97c06108f554b62a981e50b494d8e2a09362aa57232c2b9552988ba08eaa93c84d119d54960f78238aa4711bca90c8cb0add547e0f89432aa3b0784067551b83c24c8a0acc1592a330dc408755178076067c053551580b611eaa89c1972a2300fc053463d807e13dc0cf80a7103a2084411887b259e4abc31e8474aa1f15149ac550d853228d2a85c63705d1514e25b94528cd709fc13746638cc61254335483d850e0b02368c11f0752050441d883d25d61a5428886d106d554260178a0d051a0e82a83c11d042205123a5c7490e9612aaa82c41f0f21540e008801f04ed540618494ff83d62a02a7ec4b5037a15f2a7dc74313d953e6380856b0ed1262e38083af131553de3ef84330d260c42a7ac7b329e710542224d4f8d221e8a64acd4f192a) (q (ReplayFast.packedGroup 6 0x35ea721c19d0332390ab58c72d02620e82b2cc40502f21032adbce65031606740cc92fd1c85547e1a5834d1d1b0f041624e539ca6266c7464e65833a063c732531589661e240df8a8a9c5f130498a4e078bea1aac3c78d7c9c031c4c2f54dfb9d1a2a54717414982922b8a6fac4cb2a3d361e355878f17b1051e36481470f1212cc333849d25f1051e76786c9028d360e0ce93ec828f361c2b08a951bea266c6fd80df1b060d4c70385cf27da06747008f292d62051c4c74e078ac2198ca698e069b0f132c6c3551f89065aa29cbc37504e1361e54a899b00ce033c961843106a639646c3951f1c6d381e54a899b1bea37ec9cb81ab01be176c0c38e0707ce56da1f1c3e307e62df29cbc99b27c20d4c6c18df51bf606ac06f818702b24fb41eb819d260a4e5c700548d808a5232223c7b12cb10eb61d68446a937130ca4d5405831a50129c0c03927014d6e0c8935aa6ab010c9aa532f813a4cba007c099001d57de26195f6a9e31be4a78536b808a4daa31dc48b0c75267e354899e81eb00d407a49c5831627120acc04902b101c61c88070ad5b1b2c97c46bd860a1af211ec35904794cce0219332921f1afc487565f896e5ab2b27c4152cbd161625f8584ac87106cb2755f98dfa57e2abbc4c72ba954e625a9538aa0312c405b54fb883653eaa66c4d12a014fee2a793faa8eb12d4a3a532d832a4cb29eec4b529994a5e25a964294e70ef4abb4815893a199a2b0c03f102a158416582e30152209442e893786b23b0494b8e9e8ac315843c484b3126e29cc3334937902a00fc35d893694e7205401f862b126f3b6c49b8a72902b026c16e856109661e249ee84a50d92198c2e7893710294f763c484b305ba1b243334a7394e63b0240ac03f06b60d643fd94bd112a062c40a8474a70f0d4c72b8d852bfd4de62ed8253807e094a98ecbdd173a1f145ef49d78966275a794c45906a13b262628abc9d6706b49ff4e3f824a081271dc4c7254d15862b08ece9b5b15340d3858084a74f74166882510ba094a539c09b06b60d645394561813615840ce94bd126f018476445619c7636b40ad84830ac23b6c262803f01360d6c1ac89370ffe20b406081cb1c7d24de02a8061126d38fe04d94bd031608cc73f4dad952a158476d84c5007e026c1ad83591c7e01843ff94bd105a062c0ce92a10182072c6d646778cee166a752ca951c6d398633880c29c77158476d84c5007e026c1ad83591b42015c3ff8a95297a20b40c5819d268203040e58dad158239fa6d6ce2f1c76116411b4d998b5e54ea539c7ff105a4a8249bca611d111ff60ae95188ac3026c2b094bd00c2015c6d684830ac2026ca5e806100aa2a544388e3e8fab115c11d456183162a5401f809b06b60d642b08e3f1b320074008805514e61fec44a846f09de04440ad8da08ac3132401f809b06b60d6403084bf2d861fec3ff87fd112a24dc41688a308de11c4945847d0ace15ac2b082eb0be2180430188ab0c3a1a6c35086bb0d7e1e343ea8f289b3306740c5899b007e026c1ad83591cc23a949bc8d9900ae4ea453987fb1cae00a440e8811112a02a403c847105964c72752c03f01360d6c1ac80511b42015c9d487fb103a204444a80a900f211c495b82cb0556173c7598ea5095e4e1a9bcc0df031600fc6d08a7381360d6c1ac80570ff620445394ee789de3aa61ba81169cc30d4c0248d891cc23a2406f81532d6202340a3810f131e0dd477393d11d51266e0cb951313360d6c1ab9378a97b0d6c1ac803f297a54424b0c9610d2d003e1ad835906aa00ec0cf800f01f5598e0259662ad870d6c1ac803f0bae517ab60c89508e15afe0aa9518ad7b058451c539781be061c97e842d0092054c0719396952b00fc1ad83552a2e13dc54a560780a2581a9f0c03f27c2545a129c35906aa00f41294a95833e2a5441048fdabde23f4a8856bb8d8a199a007c839001d5ae627b947e81eb0d6c1aa813d01e9296e0d68a5aab2b016caca56b7895a54f2a1dc2cf28755ad62a3857aad6715340d98582a8df066ca3756b1834a0f5c0f1818083cb07942a996af834a060ab56c2e701695aae2d8853b2a955aa625786c909b129860248a60a8db0184a36528d80964a32240c5f109021692b53c883266916e603385b8ad4b17d447256a38306126c06756a18bb62d32953c4af254d4c2e02b930a94bb20842bc8a5cad3f13bcab4569d80ae50023b4c87912461da2b4dc2d1153d5a662558a6788d2299ab4bc6052bc95a561559489256d5a4e02b93eaa8b70634a2d5691827a500e0c69402ad1f2a8c408548b85d6522ab46c6c3250d5a2e0198a7f2582578ab44c53b097621eaa5fc553297d5a1e44f881b2595533e25a94cead0b03b403e548da91a11c2b41c539115516660e984c30b6214ec2cc568189860302b3fc04d01714ee69dc8664a913522444f5541898e136aa18c53b2861502630f86a50c8d2226033926c8f230b34056474383a6502234fc06726465504b0643d188361d0c1e888890f211a6634f849d0d3159f625b80b8a68f551c265934683bf037c0c041478342051c0ef8232acf714542d256798e821da2b3bc193032a415aae5c58f2b9559d63218766ace70edcace56718e860f42b37d2eb124559b60988206acd714a40875669a1d6065c7f756678e060daa553c0a301422a9ab32c1bf2ca1) (ReplayFast.packedGroup 6 0x14d2b7bc54528f55bd6212830cade7226446456f190364faab77c47111da192ab76c61f286151dea3b8812add700a4aaf54618c3e12f443d529589ea13c494a5389807204f49ca84f703365182972d39525ca4e22435c85910d55ba621487a6ab5701dc03c8137053256aab70c4ff2dc14e6e282939aadcf16d45de56e5838e02dab71c895256d15d62ba889aadc303849fd5673ace61862b43d687256d5b7eb6c8812adbb09042e656db8a264d923ebc43f0f1e1f5aa09c4e1282613eab6cc89726dd528e02194a2adaf187c32456d584ea00a408b56d38b9e11b2b68c117005209dab67c0eb0ff550860d4942086e70dccad54b3d85562cf2a49c21f01ae524ab66c4930b455a9e30f86a92d4d4cc625e85f526615b2e1fd8274a663175c354861f08e24c04472889d06324cc2a32c39728c95b2644e96c78b5619329bdc09d26f55b1637785e4ad872b8c87c56a7808a177c1679300ad2f0d741b0827495272a4ca2d563d8c3e484ab19c5d70c99579e3cc87f6ab6f070405855218c222f525e7cbd50c162f3aa42c35d06c21b7c37885e504e9520e1ca820085770aec15983a0a8bf06ac0c35439824a0e82a11d6151a994eee0e2857ca7674bd452d53af8c3e4c02215c42b06194e9e2d087f2a7370dd4acf5389832200e409e80db273504be26781f7025e06229acc18d26b14e1e1ba8404a70b1514a475379887e16cc111485f81be06ac08846858f1a1a122c1c54d0b05093e02285df2876217c127533d8b56192a98cc09d0a8a4e14a2d52f183364bc2987c0df0356557a978c4f702bd4b162a681849b0b02746c251518bbe0b3c323514d835e0802775c43f06693b9e770857d0f0e4bc2770c5810afe140c9784ecf8a9a508a75dc0a100ce012c5064eaf86022a04213834c920324047578199033e4542757c901261e43ba756c015275d3aa602a93b310a93a7e03694828b5b1ca439681ed0b593a2622c840c9d0b124c25286669cff01bc98c4e7b86022a02732c4b30cc6579c3344e5d89ee54849ca4e5991ba02b2571d39515264d8a54ac351152a08ea0fcc15315c5052eb539394826b01b40fc851501ba052c09a4e578966362e3c48d8b1ca70b744eb4e4d89664eea721c19d02bd38de2598661094a15ea6fdce831d02054240ac48f1029362625e95149b0b151443d4d7b86ea231c1388a95826e0a6403e4a1584e2540c19e92c2933720842bc881d114212ecb4b8278926f016c99547db856e28522b0c4cf00ce52120b8c545039e05c21a9c35d06be102a129c36306be061a101c12b024a557a0bad19f032e4532065c20302ea032a101c03f01960b2c054882510ba0b8c18b893682eb0b747604173899e07dc06740cb8ac2032c705416d834e0784962812f803a033a065c16d095e132c065835b06ae0d6401f8099025e1e240df857f0b0213bc27284a50a7215342a5846f2ad219a444a927d0ff6015406781cb02ea39741669386825f266c0b985cf02da132c1ad8359007e02640f0812e82e7266c0b684cb019607846bd933d019e037ca69806f0d7658f20b6c4af019600fc3ed85cf152a1e2476082531b0605b42f185e10406029c40e882124fa4b3c23a84ef02e61e2425783531b0a4bc42bd417389de0d6c1ab81730a7215ea101cd831cb2063c73f416d807e39ec72b818f02da029c0e788211d5e4b3c2a3820308e9360e3c484af1b0306cc2a68580952b1f6c2e78a951ca639949f64a958fb6173c0658d83007e360441092cf08ea13bc7678a951b1237ec7528e369b131f6c2e782531d3d360e7428d831dd51f6e25784cb007e02646c487db0f12198c33486a30d8a129473f8ee1087e390c72c818f02da029ca5e81cb104a015499180d510da368417596329c8706cc2c04dfb835638da3edc99b1d1236241ad8359007e02646c08825103a2084411886d11ae1fec967885900aa11bc23884ef1c863b3c74f87db1bf6037c0d58ea88fb72a542658ead0eb61dfc72686b70b6a10fc11187db0396184406a82eb06653ab654a84af0cc619a436284a51c9a16d421f8e37044606aca1c4e4d9c9a3aec74cc0df03563a62721c4ef0316390c6fd8e7b01be3aa60288ee69c87062c0ce8e431d5a3a9606f8e9980a23aa2744d3791b1136762ab93a6933739644cd8ece9b1712942c04d8981963b026c0cecf2a8639fa6bdcea51d9d2e162498b83894a19a2065c5611c161b240654b81899e07b45404b7d8bea4c9a0b6c35b06ae00fc0c795d302d928561b782708d7b123c24e866882ff1b6437485ea828f278c9c440cb81960d4c35e8147007e05fc1a5834d0532116474c8d9d28963a220bfc3e30b9e032c1a986bd0142051c01f809905fa0c0450a8b7d01924fb40c58b8102fe0d4422c8e7e970339fc22c8b8106a10f8e9c592a6819700fc04c83e30b9e032c5bec35b06b2132c097c0cf00aa517a065c3e306a61af40508147007e032c1a5834d05320f042248d7b025e0b1412dc06f147d04be1a98355056209941d08957025e36020bfc35706aa099419d895716fa103412d877502fe0f6a5c0c355058a0eec1e48b831702181c5c24d818256096a1f1c09929a6198c3c483e32b6e52f402a938b019d0f8e33183e3069a032e06592a69af736046c5944b1b110f8e1ab835507c51af618284d10c561af4936834b069a2a0409783c10892))) (q (ReplayFast.packedGroup 6 0x214e525881d10424a042bc82308e9b13bc0a9c18b124d04a69048129179a054c429803f0bae11c444f881b112a2284940889d11fe16ac22c82cb04621d3498982b92c020d1c35186c305d63a2490f962524653a262eb9351244a3a2489053518c3e1314bc286830ec617d490b53138bae3ed47b493131f591d3622c874d046e1d6c0e597852eee3ecc15c8347243a0bac06353138d623a22752d3512729214e09490bd007e175c238889d0b560b2c0a986b120de3a2485a81bf10a53a263b1819f2ef1214e3a6875b2f0a5ddc85d474d88b208dc25684091b0210b42569763046e2a2c103415382a62a7a0aac75b27a9054e0aa82cb179a04a431b8459036e0dd474484030e9a054c36184c9069a4be4181878b07b61c5475241538bae0b2c1ba81b71d121d6c01f8471113a16acbc2889f10362254940845904623ecc02881530572214c98957878c3e1a9c32253d5895a16020aac03f179a175c238889d0b560b2c02881290c6e11640db83751d12100c3ad874d06be5e1485d8e110d861324a5695cf069a4be415883030f160e840aa80dd27a95e1630f86a50c892f36094977d179a2a7a69bc6b10c9a34dc3e58d56ac371d6c66d8e890f8a09fc67955758d6219343ad87632242064c91284ad1b0245ba5e6c459179948260c593ee979b175c16986370bd22f343618bc90d6247925e6d3ed031618dc2f4803f08e222742d58bcd222a48249ce81930c3e1a948fe91630c8a12b43ad8d80979b2e545de823b0f961f445e6961b179508c602b93f1146a04dc14c82312aea0d1aa60c05729815e0e3948698af031b0cbbfc4c909b55df60db977b88b222d2bbcc63b0c895dde2648a96add70dd4b7557758052005c08b5773abbe11c2bb6c49b09261362b75d6eb2c0d5d9e2a3952ead93177cb6492acadaf1a9cb6b5761826e28e29d7c6a7275d5c2e52592c127e15bbe16a9396a95b1164bb352b58b9e4ad254ac7270e521fda094c1290693120cbb8414f8dc61792094c14f02520d22478c61f0d4a23c21a4c4650d9602fcbb58465007e0d240a585d708e2227c41380ad03165c2a1a4d7710d96119401f85d708e2227444f85ab104e5bba05fca9505960d441a6829905d602fa094c6cb025108d601f94ac8253053c2eb8465007e11c444e92cf0b5620141a4976105960d4411a82992eea3ecc165835105620adc1a680990606369c6d183a102523ebc261853b11565d8c0c581b70c763da2bb1d77704755d8601f8471113e209c52580ad266a062c232970b8476055c7b443498bae00fc238889d100a16ac232970b05960d4411a829906925dd4bb98fceae175dc42eb803f08e2227c413889d0b56119452596ef815a062c11d83492dde187cb858fceaddf175c95996ef0d4a1d6cbb08fce86935da47d642358bae00fc238889f10362254940805700ee4fbc03c813703160a6411a957506915d86bb6857e817f015ca0f8a350316204411b9281017d2a5601f8a4b00ae207441092810af201dc03c813705325d820a7c14f2ec6053c31b95891241053e365814f152a187c85d4a9588ca175c01f8471113a16ac402814f153e0b2c1a88299152a42eabbbc125046d5dd630f8a958d4a186c322872f0eb61fe20a7c03f0bae11c444f881b112a2a7c165846501321b047088e0d1eaa5da4ae78351069a42d41588303074204a485b8a95029e42cc11d9689036e18ec8374a958596062c54a5773aee256342938a388253131c0f484db0472124c09485a4aee31b2c26e570bae164be2bb7c61f0d4a4b4abb6c5290ff1192e98890a08ac7026444e8895113e16ac43d88270c96158c056576b85a63e62bb4c4ad12195d9e16a8350aecb065ca0f576385a64282bb0c239069e55d60e582eb2ae95d7e40f889711f902fe0e580beaebb126424884daaeb715ec4d6c50313595d662569556aeaf0674536555b831e073c9bc4a6d8ec629b2a49d55b039e524abaac03f0af61604277818b1cb15d4e7ba84f71f9d5d46024869ea61f0dd49874583835a160aba7c4ad2d691a06302964f0d015d360e2857eab170714ac5574b8c3e1a9495957478bae5d1aba4c03f2b055d1e01f86a52d494b160d392c4ae8b1174ba1c1a504695d06282857e915b0d64456573f87ca043ab82c1570a0a5c12b8fc1bf2e3e5cd2b67d6cf00ed274e02889d29b0b12ec6c2573d8556512aae9c18f2ba6556a313c43f044d08962d9843f0449150e313854310f55cee14985fcae7315340c4555b831e505a28ac5152ab555c627185168b771e4cab885baa57b4af4af1573782b6141429b5735837e15fab99c2cd23e55cc61dc83a0ae5f141474c572d85a64762b95c5cf12415ca616691e0ae4f063c0c99100a6ab15049aa5609809e5822b92c57f09de51fab51d723112916e602585b8946f5a8c51b572389823612a2ec89528b95c862608d852dc55c7e1f98234a63f00e495b82ab263d5c7628383790229549eb88952726c55c6e50c864cac97187cb25571985964b4ab8bd39511965c42b8ac45d2e27149c11d56a3802200540f081a32d455c462a084f7032a15bab87d2350bea4902b04c2e12c115c3639687290b4d5c2e293931aae131d6c277857eae0f151443f88f6ac97592c956570583720442b81c157036e0dd408957018ea21e8ab7fc7e106215bf60db87d4adf7175c5b256f98e4e) (q (ReplayFast.packedGroup 6 0xfc2eb8471112a22843c382b91c1a38448598483251a025402a806b2656054485d84490d860d426fdc48325190c0e15c804b2352424c7408e8300c24cac8d886c32b9e0d2c17f83031bf64d123c3c2d302521e1c76691988f0f00fc2eb8471113e209c44a928105a61e1c85093ef2a86063c8ee915523b6296c754c1cb28f93a3624196228c97120cad7425586060e820a7c255007e175c238889f104e192c0a789e51ed12b7e238846f0b9e13bc56f4b9589de5d3a12ac64b007e175c238889f104e053c12a95431f5909563258255029e4fbc0c7972f1ef52b7e02882d506ea0714b684935833a06647b7464b829e24d212aca9f2ed6053e31b803f256e227c413881b0c96132c12a8adf299227949f78a9f0316063c1658b95150228fc008801f00aa01bc0368ea9146a0a641a3826f084e4cec38d814e972b0b2c31b830505fa2e5476f912122de3b749128719056e4eca5cac2cb256e22544508637126e132c5ca92f9242d2e5619e871922312b7e95b864b04aa2e5401f8b7d113e209c05681291d1a28fc03784cb15023a0474191b10d864be48d5814b032e43e48a78adf056e4bd2746cb7d1d192e56265812905962e547468a3f00de01b47408e8323621b0cae78eaf07413a3618291b0972b4adc44a88a1025224dc8d442558c964adc44f881b0bae18dc01f85e904aa4fbc54f82cb172a2f243529087147e0d341a5806f1d19421e1829600972b2ef410b821900ee2e5402a833f147d095601f92b7113e209c3258787015a062c5be84cb1036227442e85d7025246648d882a70d8649b412a92f9003a004402a8365235601ec0a58137021e43e23c3c12905a64662325d2b7113e206c41385d70c6e00fc9f78a9f03160b2c3258787299227940c7908700ae4fc451a820b0532526490191188f0f175c95b889f10364fbc325812921264adc44f881b00ae28d414c8a9f05964fbc0c5889d0b56175c09486370e323a0474190f9273a064c8d5914f095a028c2a68d810afa1d6c3c3877709fa5e1453386f5236218c426484aaa10f41bc38c8375053201f409b930f02261414843464ba62204a48cc9311007e192c9f8820b2932476a53ec0512d2e007c0368a7ca6a3047c45f533b86ba5cc2901c03f2dde0dd4b0385cf005211c4aaf889f026e206c9f8519785aa35ea38cc05106ea5bbcb03802904821c6408b4ecda6224fe48834d379142207256fd72b2ddd24d60948f8c881b04940b3436f8f1a2b5c3dc87bf178104a6094840d26fa0dbc54f8129081a2224169935086df0dbc094840d11121b2c01f923316fa0b4c8f2440d82521034232c30509a22b7c06894cd1702079cbbb86c3090e125434d869d2aca17ec37786f10db61ba428b81470f4a24d41e383c90a625bf4285440d86de04a401f840d1a6e132c7668b81147e2a0403781e103d6560c44f8827015a062c8cb84652ee21b2c9c9852b0475465e0c584cb1e5e3cc48cb81470326117c45a914a9d9b103469b8129060204a41b7803f0bae11c444f8827015a062c91984652ee21b2c11b823b03da14ac9c94d37881a23c25bec61f0bae1a94980440d86de0b2c2068b7d1d9a48ca5bec2cb06de04a417e83012c0248cc76f8edd099634da206c2d305960dbc094803f0132187c5be8b81099628fc540805500de07842068ecd143e0a642eb974708e2460cb5192549d9b1194365834c881b1034365920323ea458c26096f696fb187c16982cb06de04a401f82eb05fa0c045be85d70d4a11c444e88ff1d9a12f499d4ecd8996487c7668ecb1a6f34dc0a34b7d8c3e3e648ed86a516f934de36595ce86df0dbc0948d37284b120ca124d3782520dbcb0682eb2a36222452b8637007e17a4b0d85d708e2227444f85ab104e02b40c586b11a6e1932b0dc09905a658048ef91550c3e1a9cb0d436f8252132c3d5836f060a0344a6686c3170255d624384950d361a749d7c5fb1ab71ba43d244878d86136a206c34d0696117c162436f8252132c01f9575090e356c2eb86b108e222742d5864d2d7e0bf41808edf1dba051c22c82d506de10326add3af090f1ac416595750252132c01f8d5b0bae11c444e8895113616ac45092af090e5afe51f8a8100de3b7c76e96bf13c5121e26587ab05fa0c0476f921d1dba3ecc0a3845906de103432284872a2a1434b80922b298608ec51c818b14c64892b80c4cb03da169cb8085a4881b1d6c3b1840d037e48926adc129099600fc30f85d708e2356c44e88950eb61d8c47f88a12e0e28fc5c08a8100aa078499591672e464862b83c2eb1c5e5c1c90c89371f5d5c1ea5d80552656485c2a381bf27a95afe15b8a1eac371304b838e2eaaeb1ac4bbc86370bd204a4265803f275e175c238889d113e16ac413864d015a062c69b8a3f15020074008806f00da07ac76f8edd07425afcaba4d378f561164b0d8d36af131d6cbaa561b8672586abbcc2d3007e175c23888952c0222847cc893723b54ebe01f85d7275d4d469a882992c025b1eba391da8fb70b543ed54d597020c040f6970d297601bc26794c3028e117ca6a560185a6478a9a8c2cb1e51356e01f847111da5e1a50fc459143d220e99a8883266508d611a864c9a73356c6ba87d11a7139ce7398e7707414c4e3b196d6a4135b1c4124e89803e005c047448d891a4abc2b94bcd8dd61e2a094c129153d) (ReplayFast.packedGroup 6 0x447c8d7922328de2b8c8b69555245151ae24196b6a86b053c01f911f244611640cf93ff2c1e45b2a07cf251e4e0e829ffc1e12e854ff63968530a79f1e3c5e25345838a4ff20a4c14928694c360c7819921e1465e74a8e9707413c0e0c7819d22d1395e0e28e569b7b23fc33f485d8b9e0b749c54853824a08023bbc3eb030d1c663c08d80890b1ddcb1f43d78dc24c32156c5db1105082e1ba820a853f2c7c58887bd1649082e02896d0829706dc3c49740818b4e8c89940bf817e121416a80c509062d72062d345090a0b5405f814f007e031438c80a92ad22074277928124fa082c0a5829f1f2a5cc425683d70559082e0a78f7304160a7a0a5c85d01de5c2a062d345090a0b5405f814f007e5df44298dbd02963f34b8580c501de55a26dec485268a5df422c82d5029e3dccb3180c490a702fc242934508b20b540a7803f037e214c7d84485817e00fcbc58485279e36f2764d49f030d36f60a791a12ad213bc6de91f902960674888804902b6120c4388b5d16260074751c3fb022936f601f814f015220849678dbd08e11216bc580bf029e00fc22c84851d464dbc44f8827015a062c0b0823a9d4747e40a5978d22211216b5e978a848301849b54231848e186a05fc2410596053c05f8231090a4fb42e7911f273a3a8c15c88551bf53a8e2ed91f91b7b176c8d084832e0212b45d086cb2b5e481c2d991fe890b5cac0cc948a84a312b4b7b881d112a23f2118c0bf268a0904b95939d029e08c415c8a1f295a0bacb5e86c324964984030946a846302fc120972b273a053c2f4823123f2176cbc94231ad7a02fe120814f007e09449a280bf0462029c40e9281053e5cc47ca83d728023f4cb7b8fc487af01847e242ada80250147e98f850a8e3a8a14fc03f014e207445093ed029e015ca0f86050b0a44cc9d191c2846309041289345017e053c42e820b033246ba105c0572e4e062c01f8e491c8e4404878819d22761534256974727e2082c2be8d8109de140c27e877708de299c44a9281280203048a084c5281e451a05fc14f007e02fc053881d114208c4b9897771fb258947e24231807e02fc053881d11424fb42e985cf04860b2c0a7941f05320ab414f860504e21614b95939d249600fc05388210af24fc409c8099124e015c40e96cf297a49f494084ef0596053c11881a7047a45fc781838303ae1212118c23107e615fa062c03f014e207445093ed283e18142c282992502053c062939d2496249c0a7803f014e2074940941f053220842bc93ed00ae031422c85cf04e24fc409b927d09de06fcb0f93ff090a072cb8f40c59e52287c36182eb1d92451a05fc14f007e062c05f8f732e6236f46dd81931f0a11642a683d701c60ac4bbb84ad046e287c7ec857d03960bac26284ef293a031205fc18b029e00fc22c91972cc64e7411d80bf046e04dc36181cb2d7e5302b31c18b029e00fc11d8237026e072c89984bf2981465e0c58459029e00fc8cb819327fe587e2a68459095a08ec11b857d026e149c0e594c1097229da9ffd777046e08ecb0f9192a40704dc56f5197aeee08ec11b961f228d2b7e26294c085630adc15883a087af078c1eb92c484a309040a7977904a121767b981991f29094601f90791ebe42acac482a726de4ea49f6889d113e002442e881b2d0a0942120d3ff00a20b2c56f82b9232e4fb42e7966310aa09c4120823f011a17ec0838b090c0a2c728cbc2cb03165daa56fc2cb268a4ffcbbe8719829e00fc38c8adf27da029c49385cf104213bc2bc8e99232e3e147ca93f71f892b7e1ba8051029e00fc0c58adf2406204c44b96d188e211bc2e784ef2da12b7e7ca819d1f991c660a7803f038a2b7c38c889f0532209c40d9561014e3e540c7972f1f095e560ab939aa7ff4d14bbe93ff2f295e4e2418ba2a7ff4dbc44f88270bb64fb40a7979327fe488caa191aea7ff062c8d7818f27fd5e5e282958aaf2b053c9a2977d2f2600fc8d0979509062c4c0d591f327ee457abcac14f2efa46849a29793031606740c793ff23f15e4ebc995e91f615e4e01f8fa323425e4c9f680a7283e207430288a10b0a47cabc9c18b033a063c8fc915f2f2312b42a68918af1f176c8fc578d836e22d2bc5d3452ef3053c7d8814f2bd24782b0fc4c52c3d5dae15c8718ac1f4e5444d883909ee2b8c06d81cb2c1e03dabb3d50905220e82b0dc4b30cc63a14b0d8580ae8f12b4baf8812ae633dcc9ce8fccae57053c88f570781de11bab80c48309b95bf620b8536adef131cbb3528f8766015c55e80c104fa4a3ab77c1b72d8f116411d484390860502b5fc4c524c14a3e08e841d251d5a8e23889cb2801588e26194c0ac37062c9e05607831e461ab00c197229d454e8e5819722a5560e0e695f0aa77056c98753ffa7fe45b2a45c14f235d480e01f920305325582a19c789096619a29d9d48b15794d160a790b8a51b13142a281d92a7539963c48e64a10f0ae47464edf8e1a09d2766c4290d39095617f82548f0f120c26c430383564bf20a7ca9f029e0c0ca1287869d4706cc2be4e1186ba0d841374787829e0c0c16981292332583426583011d9a22248f18ea11d4650ccb63829902910c0e165814f025218dc01f85d708e2225444f92811142209c3c382b9060638449f789e503161c6488c806125164cac17591210d860d2a708c14f0596))))) (q (q (q (ReplayFast.packedGroup 6 0x60760d19546b03713bc9bf581989de605e02b937ea02300dc80858158a8e53f208cc0610f32133434e869705d617c408c53ab8986026c43d4a3189a20344a66814688c7118c9d54877899a28c209cc41d076609f409c887690fb187c43e92928617258418558138d2e258465d4d3d8d6a34f2c08c4832ba9554e30f9552b01f1ab417a8a289dd71adc775580da68220a4965580b89de536aa39c4c528e5602636480beb00f0664493416d899605b2c02d3210a6907e62eb861f11d6225c43f81f92f09583e021960eae670b44b995353802a4d4ab94c2d12e5155feba482d12afd600e168920eb0035a6c91a57ff85a2482abfed52f10395feeb1293252ff157b6249848f018e57b4ad457f98d4a17d430f84bd0d055b2eb658272afef1a4cbfac4330f455fce00a801d0121565e2189596afdf0b3416891f894af350c18645b982c2120c04a85b907160f2429b853509c65fbc52b8516afdf120c0b0809509ba0cf414397ef06154dde01f937708e95fc62eb85db205516e60b08483012a137419e82872fde20f42dc830aafdf10942188ac4ac6358c4061483d867a20f2bf6c19b28a15fae2d9878f1662566c5e257e98a9a06b42be57e79c860674a2288cf00025ee641394c6a8bf155ca2f57418a2e14c2974d2e903725ee41f99740afcb0bd419857e3a5024a82bf0c03f0132150443d881d2f8d5f7e0d78892a5af070496b57dd82e607dc097806f08562a02a53c6a9294d5f6e0fb85a8aeaf0b9cac0c77f2b014d36023965e81570b440558825104616ac957934d09165d5abecc6bb09b5172e0d79628851f0a3c2e585faafaf0734a3e57d58fde0f821b6c3a901e20db2be9c7cd0f6a34d2be8c05106ea09da093c125024e033abe7c7ad17355f361b78bc4af975b7c95557c989965ab26a1d2c30862033a629cd4318a616446aa57c7832e029abe2c4b12a81189e2da8626825b13ac09680e6af8712d4be0c4cb09b55a0602b9680af7f124c26d57bd96a22d141908b3eaf7306e40ab97b8af630e441c282c72f615eee1ae836313055ee62828112af6f06ec9f157b58f125cd2bd9c36106ba014413a4da9854e36a2bd8c36106ba013c172826eaf470b8cbd157af837657ca6cac03900863652bd6c62b096653a2bd5c5db2f530a8c5a657a586be0d7416d97a4af4f0a8c6cf4da9854636a2bd2c45908055e8e1af835d0f1206fc20557a19d860b347504dcb9b8a07346e5579f908224ca223c703088e0da2bcecedd05ea3832bccc2a31d550b8602386f10dbe0d841ae82e12f315e6e09e8af8af33179413b578ba5065442bc3c2d31dad5ce61af83632e71372e0e5835f06c637146e581d30312154c6f2549f871e0e4c1af83630302527c129561f8572587abbcc391071e0e141c9963eaed70e441c783850726053cb1f574783625cba097c553025d22e61d289f911715d0e0d9972eae63036c9ad572f8a9a094ab95c03f015a20942d5974aa8bf037c1ec945ea70f0b549c357278b9217e2a24cb7d2e960004a2488e8a5bf49d4b0a92df04e536f66de88a6ada35b44053455f809a157a230c4610ff15c7e0fb80d4a9af127428994d6ae171b1c71bc77d096638dca658660ada32074450893691a7073ca2d854511a54feeb5a93fb09095b3e351937d8bb617d4153937c9b1314346c456c18aa607dc0c156a581be517ab0bc541032229b2a8dc09d0a82539602d947b897a51eaa1bd43711e552469b88936a86b016c9959371256d50a63b19786a84b016c9b553c38bea1a9415385d926fb5394b0b536785b606bca80501180b60a9c9b3932a9d3f171c31a4df5a79650ca6eace1105b252125e3c8050c312226241869e8ac3127424793c2866f1764a564149866e50a40a4455f85b656da0a4c1492d4a524419b41f98abe11b20a4c88903f240ec2b083371112583417e85fd1bea17a418082eb03f22f1c6ea8dd3204a05242fa85d70d4a0cf46b74bc78c3e4ab444e903311fe12f42fa86a50d051586444960d05fa17f46fa85e903f240ac5e3904e866f5094a1a83371112478a19bc561066e15849be856114ae50d46fa81f920563fac814861f0086546c7ff97231513175cb604561ac1a1584544960a8ac3019c6fd856091f323dc47c8897114a11c4000932a8ac3583418082eb099650d46fa81f9205637546e98feb0c3e010c2eb86a508e2227447f90111d3e15844c7816509060252808d029202238bcb56902ead7f17941384337808e019cb0595c72c1a4c8c19b8229011939267248e47074150d6a1a96bd85b6582ab52d60b066e5832544c33709062a225e3c5f50bb62f1aaaac4cf1d3d50d644481f9207650d452b8df503f2546c81b9001098202742a2964b207150d699181cb2c1a0bac2658df503f250d481b955520023fb4571946b206950d681c861f255a22747f6943511fe1a94b568e2f20795a162e7938aacc737346e583a0ac7f37646eb83a09c0311ac24884a30cce3804332561f80963842469c84711a6166ab03c5db2d49522e245859aa86b404ca379034a02340447f5902728de40a20fcc14f2c1a4c8c180948b03ce37d4a1a81f91dae3b644c75435a8d637d4a45960d06020bf40a794351dae3b640a654ad99e231a43058cf2a54b4dbc2ed92a4a917053c6fa948b1dae3b642419750a93b0674b03548ba8d6053c6fa93230396) (ReplayFast.packedGroup 6 0x2d545a987c3169547265c48bb3182256c2144c3f307de149c2578288852f021c1f7829714e608fc0258272852f0fcc1f78663077a0e5414b86b902c2119a608cc11032e06547fd4c11a0b6064c89f4bb3976630440b58b190f862c8a608cb8f0f862e2a5d9cb310f862ce25c4cb21171a05ac59b480b96321b3e3e18b20852f0fbc1f88395077a0e741ae930507e6198c6208087187e1af431b83dd02c2119c43987ab02b60a5c9618d471822310c5c1837b0dba1bdc073816923922cec40586cf17a62f6c3058b54901724a449188bd10162e24a7d8bdd16ae31245d94b89971a2d0c6248b88a3932c8c5878b2508361daa608c08919290a5e0ad83f307de198c1f88087072a31040b08e652be60f7414b8015186656cc59d890120690a5e0ad83f307de198c1de839507e2021c620816110e639941ce835d260a57cc1ee8c4301220dec29086db0bee3044014830f052d30460fe8c3304c6165c6088b3b1921434e24b84a90cd12e0e1ca839d170532468e49055031e461261fc491094619a25c1c0a12a124b0a2ddc06f019d098e35e8b2f170616a2106c19f2a2e4f7c07e408787e60fbc3318345041a021c13182c2841b0fcc1f7820d0e3a04342938289096616ec61dc4e70a1508361f983ef0cc60a2c106808b18822e9cad28ba285131af426b420d87e60fbc33186bd072a0a1c14492c318760fc47328345026e0834116845d187e148435d84af0cd212a425184a50c5e26dc6a78597247a434c7e5980d24bd30fe1f983ef0cc6083422e827f045a0d1435e83f107ba0b0c1ba852d09ae124c2dd8185025930ee1f889c387e6614c1f98b3a841b0d141de820d02cd16ee24b84912d75108639e8591084216ea1e9c41907a527064e089c3005d30466088c91187d304661d8c0f0c06304261dc60b0c2230eab15c4992c55590e58a86fb1641033603380cca9bb0c645844ec9925e590a6bccc710c2233d2624c3b52b3930b63e187b1189130366068c2c9aef120c2fd8c949aeb2c64583859116492eee24f96429763013c0584bad8bfa325259dc18b175a2ec2597c48f092616a22cbc59717762cec2c68b2e9777163c2c88bba9ae708b46b8c42704010a462128291267507f611681fc9a9b1b2c26d4c43847e09ca620c7ef04fd30560ef8187045a30540fe4597978a2ed42cb8b308fe31c9c39487f0982b126c73f46098c1230546088607182530563098c408c1330546228609188530ae3338e8529b907f621381fc981b30343058c2a9a971ca4214933a90c31edc3e18d78855f0ed415788610e61351e212872b05264cea5e8c60917a107f661981fc99db1eb46534cbd91c6352c6a386071a91238e4718ba4996f319c3088cec99271ec465e4c919886181460a4c8f9aee35d43d88d5898673b240c04c31995632dc6b9982b1ae1301e2b5856915312eb62b58569175930166028c07192618146a64c079a9230166028c070c12351a603cc8f180b18043078c909807300c6028c310b2e30e2602c5910b1e30ca601cc051806163460355a380de568a17ec06f05fa0332c29cbb11632159458a4bb196462ec42b38bc2ad770a24b5d41d18072130ca0f939d03a2029ac28c04f2a8d07464108579103a4a040e8584faa5e2042c26c9f30b455ee6349830c919f5ee4467584b8aa654bac24c19b2889611e3b18a62a91b176c153948caaa3026c940887b018214e4aa8584590665a72c21c4cb25f1588e0e99622b0834a0ca0053cd807e4f34a00583faa2260f64cd93ecb07712fcad481190a1a12949b242518a8e09423b9c5470ee560e6165863b031602dac1bc2cb0c991dce3b9974e900300e44008a4ab06b132c953583383a651cac18c08b078e0cf416356bb850a00ba2e2c5c50bd557363a787a0a69312cc2a3877d2b9a1d363a68580a58f13dcaa552a9895e5aea4c7c2870625145605084d12551113e0ca960e857b1df42bf41e982c24d2415e82b5089e07bc0f496b12df2263a227d34902c25c3411c92c7089e023c28a898e8f371e6c21885a8b05f60bc8f482ab1f3d60be15182a71f7160b636597c4a5c31b64970582b8c1232b254ec4cb153a28fa655d82b305a32ac3018cb0b05b18443058d6eb057184c303860d195160a62eb85db2341609e3048bd695a3070456856df80ae5a5601c9694ad3312c432547738ee619443c19698ad57154c181536980664da42c2567f8d3a1a5c14985faaba75074a6449e1831e278440e95b4a9e74dc4af7527ba78a49ecad35391894a2a8a239c93726e211ca976c897261533be0b0823299cf12c4ad74ce5895e5f5231ec0990a76130c31e4c4f89ee5aaa626c0db2ba5140e28196b482a30254048806b02a12b4625b82e72cfd2aeeb6f95608edf16942d385512fed1dae3a087672ad627b2367c76b0d9e1dba555c35d07760e824fcc433272127be20c92ec93d30e944fc94f293cf279c5688aab0b2e27a24f3c9e71576163c4f74c4b98963394626859719dd312e6738c4b0b1a313a673c58f0b22339a5e3cbc7114d5f663dc97ceafab1324bec571d80a25c72b96c2d12e59573e16a95ce933f13144cf57a5878a5f52a2ac1bb2f491c2606f945486db1c241b65671883659c2c12c4ad2b5d5d5e25b9756b047131c97c45ad899e16b247dc4c111f528f604e8a3cabeb0b8cafa58218b725832c0fc74f0955)) (q (ReplayFast.packedGroup 6 0x5240668466855f2c345848b232c862c8458c8b0b063209f43e182ae8ed302041de815b260d1c6e38d818f032638c238dce2d03323952369c6d3031e064c87c46d3a29e066487446098f5a2d5a24bd6631ba206346e4434b8696123e212833f08cd0f4e040815b2c990d2e6a3860885fb40d4096d20d059a4772080c12d021a0fc41f994fb02010b260ce960082030d74393812d02020fc408583dd077a0b2417e835d07e60fbc040871b0e4e5e94096810d02020dd429183d302ae0fc42bf810b077a1b4c24784970926169491085971a960ae4b5d834a8da70fcc38d97a50e4e0fbc1ae8c2b0bd1144621487a485fb0bf41ae83f307de020438d87272f4a04b4086810106ea148c1e9815707e215fc08583bd084a144404f80a3092e27dc4e28aa7192230ac4f392e10fca1e9217ec12d021a148c17e86d301d20fc41f98b07162a2c8c58b8b190242163c38088be8da70fcc1f8812d021a53ea288c425052254221e9c46b092230ac2f642fd86ba0f741f8812d0202042c39383bd0593109c99d81fd00de109c29181570e4e3c4417e8d730572133c2d184a1170504b6040852b077a4c1c5a1812d02cd0ae621487e508cd0ace4808903200e3fcc0c69018825b09b4b26872706ba1da40a8408985a24832043c4cf0b75020604485290112043453983ef077a020422c844902ce053415c8527056502060448a73021a13bc04383ef07e20f741f983bd026e2ec45d1808102ce149c28e8209045a11740964263a0921d8c82242598242163c131412d86ca04b412c8bc3171e2ce45dc816b8b1e05ac20c812104c70774428884f1182221428886d307a509662b48ba0825b2c6c5858b2316422c6432187c322920834832408197460fc41f7808914e6043438e826307e6058429393df059230ec0408259009604b498b89430ad225ea0a6c04b02992e8e131808717463054632920c982b0fbc044852716b92e8e1f883ef011229cc5d88263206920d6940883493871f0c5b1408987e2270c0448c1517453c460ef96a503fa4bd424d84a12b493b2682b85df204d240e76489031fd13b260cd81911fcd3ab60ca90029cdb4bbc16790209aeb011c0584c43a93a454a106c03b041903362138425019930561f7808916ba0fcc5d4864304c6021c9114b4388ba09fa594d13b2cee461a3b4c44d04fd022629583f107e653ec04442fd873a30546ba82fc81131da422c80890a42120c6218459077a059c08083ef07e202c42248263010e0f741f9835d1652352c99d8b431e2a0b4c6f14b2981620e7460a8d75165239b481a4d7583fa08042678288988711641de816706ea098c8ee47698a42098c1f883f329f61da46a58c43045a112c2d385971e224cea621c3f307ba0fbc29083f129f61da46a58b4321a6098c04383bd011202c46ba837502ce022c7568c432676109c22685a70b2e06048e4918498873c541688de296872d845b58b5916c633f45a18b6d12461634764476987e60fc4a7d90d30a42098c04383ef07ba0ef41ca93d70112119c05887ab188635d45b28b6116d62d645af872509c21bfc1ab87410ba61da2621c08907de0ef41ba8c430116059a9ebc3f307e253ec869852104c6021c1f783dd045a0584a808b2918ca3d0c82b931f20953196168922296532d845b58b5916d22c2c5af8b6316521d043e194f92cde572a445c8bd1116312427d82c318c9434e13183f107e653ec9064089877a042c04481669cdb0b4c9114cfd8f861ec467e4d75afde415c167902696872dac5ac8b690df259e2073c54d0a92039a498d72925dd0ace99d872b1929098e1f883f30afe149c13142978b9a3b82131c3f107e64f5424d8a76829b0acc621412d809602049eb408787de0fc41f98b85010e12cc2c0408787e20fbc14b814d010e04b20a6c0472cf9021e1ae83bd07e60f741f883ef010e352c14b814d170a1af43318187030a007421396b10b4608140a4846725861ae4186412d86ba0ef41f983dd07e20fbc0438d4b052e05345c286bd04c604b45838d7516462c3c58d8b0b164a2c643a084190dfe1ec4b3a89310f2504b61f983ef010e352c1ae83bd0d7a2e141ee83f1052e05340968263884e5ac42d18200825b0d741f983dd07e20fbc0438d4b052e05343318c4104c62d0c99d844d0892056c480812d011614848e4859720112d0e39685971bce3c440cb8e6c89cf0764a93412d87e60fbc3318c41052e0f741f88087170a0614af990d3187e2d0c02593df01020964017812d01ce139c29653df809621540484b43877a29cc1608b429cff12bc4d8414d970a08b4225814d08ba061413184ec852f021c6a583f307de2e141f883dd052e08b4225845d030a098c99d84ed8e4e1cb42cb8e6d1e460afe5d98b88852f021c1de816706ea0a5c15f83f307de04341bb81010cc60d746208e7f07322e1433186bb095e19a4b9393cb192a14842764e7f87e60fbc33183bd0d8a119a14bc3ef07e60a5a5a1d4fb239245a2043c3ef07e6021c14bc6c90cc50a261ce8e7e810f021c1f983ef187e1af433183f107ba0ef46208297051239949ef810b02020dd45a181fd2b4b01bc5c14b438c6e53ecc178b0916aa2d1c5a98b4b16862c9c37d87c3083205ac3b550239e7e0a9c81153df9cca57cc5c28167045a11740c291c927be53ee59d9852a7bf3e048c591750556) (q (ReplayFast.packedGroup 6 0x3c94761810b0d461bc41c885f91e0217d42268dbb2c1a25bc1758ebb14523ad2226c0332e79111e0e782bf8f1e16cc62d425f86ae111c12f97791da20274085838f010a0e44186960d1d86150476e8da31d960afc6a8425f888e0e44042810b071e0c34b06825f06ae3b0c1af8da31d96375c72d8ed11aa20264097881d2d123b4a223c10b071e02141c8830d09962a0437686f10c6a02842568a9d0a9a0e4c2a3820119ae1b321abc10b0996028404286f10dda0e441c783930962111c1868635147e2a0454e80112a8e05ec2268a5306ad113608584cb071e02141c8830d150228fc008954702f61bb4379855903da3a046d184b102160e3c0428391061a28fc0089547070a02d41fa8ec307260b1c1558b451696086c57c92d702cd111e1c8838f07a510664308c8e87a70c34b0643578a8e0802170c03306ae02a2085c10b1d8509ee32c8e1082170e441c7808506261bb436f838507265e74085827b281e1b143d183e1088e3cba13dc08508325e741c8838f0626125c765410b8d4602141e9841902160b84bce8391071e0c4c31b8edd098a113404f8047092e09eca429798892f17d45ba444dae9623a447988d12fc6209cbfc800101523772170c41902160f4c1c8838f010a0c4c70a979d010a38942fa8c7919960a8c70482e10b9e196471097f9288e23da085c3d307220e3c04283130dda1b7c1c2810b089a38846c886c505561e8c1f08e2707aa31fc63e87b718e911361e98391071e0214189844d05560f5459f444d82160e441c7808506261bb436f83851b7e36ec17a86c50f460f846e0844796e62de43db8b7a82170214351810b088e11346df85d71b1a187c32388e911e64a0441392a1000202a2226c2ab00ae0ed46f6979d1401111e7128d910bae371452592792525042e042863707a60e441c783130de21b7c22385e50215111e04286a3021a111c22685d91d72563c1da444d810a18dc36f86f10bce0434bce8c76888f38946c88e092786385220cc0850dcd0f4e1c28391058e120c1c88085071e0c4c1e983d5af3a3b0a1e9c38507220b0404286e70dbe0f543668419198a3434685826107a51066121835d0fde1fa43f18cff1a0a34446878d07074a111a1eac6c5082e342c6628d0d0cb20f4e3018d0887a3512470a43bd896258b21dac2f5098a58c21abd2c104f10b860259696857f518440e425f8c3e3b72042c6bb1dae1b0c12f80850d7e12c41c28391058e1bc436f82bf2c5a179c7538da90bb22d3215fc3850dbe0f842588391058e58b437886df072204342f385fb02d5097e37886df04be1b0c35d8ef10bca175cbc9427b92a658c402a8a0c84db175c5a6425f810a1b7c1c286bb0d7e0f841708317070a0e4416086df0de2179437883911aed02163618ec304da1afc35d86c31dae021414c827b153e0a8c6e9408589923b5c0428ee3099229c412f8825055f00fcaf1425f8b563b442eb9356810b29c46f883850dbe1bb41c883630f1637843b1897916aa25ec5b582c104be02145d4427b80965212136c6bf0d761b0c351826d1dae0e141c882c70bae368c1c286df07c20aac7718dd71aa22bcc41285ab0c9a1f143e58ca284db1b0c761425985d25bea116c2ab1b4505ae5a98b4f0c062d320a8ccad193a32bc3db83d08243062c129410d85565e9a085c04f2d2d03962d0843502621e943758516819b107408e8440810734b43e28d588103020c04083ef07e60ef4066816706ea03942f481018d92205495340e587de0fc404183bd019a059c08580b106ea0434074825902020f741f994fb05fa2d7c5b58b5916d2054437d96791252222c2908b5c819b02041f783f1077a0334b0480b102164c1a066c22d04b2040404083bd02ae4c1c066872d0a3a148422e83f107ba0fcc09082bf07e60fbc1ee83f108b21174090815129f60d7481a94fb02d645d40c0818501ca02242ab95ff247d05ae1688ba902d61f0c5d0416b971a2ebc3a083d50e0255ac3b6415196d6270c5b44121a9f6489a066c08102ae593422e822d0412096408083f107ba0fcc0b594fb019a489c0908bc317b62ee45c78b3917660542090c26d17822d2c5c58b31176a1c7c1da87ad17660d5c20c874102422f144f68d4b04f6221a136c7c3171a2edc5c48151166d0336066880b164505ae116820907e20f74293816a84b3020c1f883dd07e60ef42bf810d02ce149c28e822d041205ae5c38b9f17422cb40b58b1282a3106412c408382c2020a066d4fb0199020e2418082819b2c545848b232c862c84587967911ce3122041c0810ed2020c13682650121020e1de876906ea02041368265055e0334226810107e20f741f9835d003a020c033930518661cac0a88c0c855f0fbc1f88d7483fb00fc4e88474819b07f43b4837507a602041f783f107ba0fcc5d880cd084e10a4157801d03020acc2bf851d0da6169c224c597206d0abe1368483012103361de80cd07e20fbc3b48bb103fa0dd4040826d07a60f741f9835d08ce0544619801d1bf50546159857f0a4e02440a8806b0e36125a0fec3bd0ed2020413683d307de0fc41ee83f306ba0abc28e8527019a0244bf981fd00d606046a585a71806213c22484ed02a1213e2338425241e2c34a6e8b0a869711a424885810a150abe1de83d302020fc41a5876904860f4c039810107de0fc41f982ae819b) (ReplayFast.packedGroup 6 0x1ec421045f9876e1be4b2b451d8fa214722f3c3c507c115861ba80512da914761d88219122a5672218c43126c113b6218943888871c0c1b4441b8e220efc1bd4133826655e21f1c5612d590f56ae689a30ccd0f4e3ad810086c7071caf94361895e1dca118c375022904862e781fc80e30f8c1188ec300e20f4c6eb8ed7095e60d471d97d5254e126c37983930a2e3b2c376838f0f523b4c1c783930b2e60fc090820686bf0b7c9c5407184623b0c04186f10dbe0e441c7838507260d7c03883611b9e465c16b82df0bd64e2a1b0c07106be132c26383e3007208c476186f10dbe375c16b85eb07aa3c742768e21054e57da038c35f098e01c21afce8101063b0c1af97c507c600e4118836106ba0d8c6f48ddd306a37146e584bf0886338a1b1c35f07c63b0c118803901061bc436f835d06c6179405f8f0104be016ca5992f908364ea47239511124e3ad441084ef0af256aa1b1ce3b1d850d7e28e807187c63a0401c823106a63b0c1c7839306be0d8c2f38f1d1dfe60d402d94b3040a387c9d48e4527ee3ac4735805100e206222f3cecb06be52ccc1f818b033a063c2f38f131cde3b3c72345e7810660d4a4f8e671cae38aa28ec08315ba375a221d4c105320a9c09e8dd31b8e0b64221441b833a063c73343e386a6368a1eac08305be0f8a118c3531d86020c20d82d7096208c46cf8daf26de225426d88a1099613246c896251b7d08c61a98ec30836157c6ca82d70bae12c4238889d100a0e441c282c50de21b7c31b85ed01060d742fd83d5186232ac292852b09b6132428e94350d4a2df475582311a4914761ae8e4b1d720a9c6408c9701e22f9a221c05104dd106ebb58ec28833187c262864088070acc58f43d5810613721e9d4551d850f460c5951086a7020cb804337866e074c0e78e1b2e7237f219bce1f1e1e0734b9c8e6a84f7131c26a425f86be0d8c2a995c2848f4a04ad34151831e0734583410d8f1e234a085c4b10f0d02162fd8c30810702141c8838f021a091c35d830d1dba020cb068ecb28da3832041c08305960434042810b2f420e441c2835d058e09c42e7865727da062c1a9410d810a3b0c085808305a23b5a085c391071e0e141c9810b02a258fc041808505960e441c2960b058e04347504247810a3b0a0a8c10b01060b2c0428ea11bae582cbd8410b82165de4bd7838502161b141c786bb010a020c1658391061a1b9c12182c106be0d7423384050cae091c0a883d4848f0d742fc8249049a31ca0a8c10b0d761b9c04283850722090c16086df0d8a0f841c7830d2c1a36a40b5410b9dae021404182cf1d8502160858dd701061b24bc386cb0d921bb436f81510f161b2404182cb1d42587c086834501060b2c36486cb010a0d7c1ae8403038a1b0c37683850dbe1b2c1f0838f0f460e4c0b38da31dc63a0471c813d06de2c120a8c6c901060b2c1af835d1d4204341a28404821b1bc436f835d2d7d042e36180830596582c16b810b021a3ae46cf94351d55043604182cb05ae042c2eb86c90dbe1bc42f383852c161b2c1f0838f0dda1b0c3d1835d021a0a9c1238dc11a5234843db8d26821b020c08582cb05ae175c36486df0de2179c1c883852c160b1436583e1071e1bb436187a30dce0c5c1af835d195a320c6408ca9195e32741d581512ce2106c33d87b7110a31dc447833f0886321a085c6c90dbe1bc416b85e701060b2c1c883852c160b1436583e1071e1bb436187a31b7613b479582a70bb632b465787b71939021622c827a81070cdc08583850dbe1b2c1f0838f0dda02143d1825f0d923cac373808302920f4c08685f507a20d0c1a082d51d6a0a9c6448cb50f7232ca1e8ccf919ee1edc674433784be042c3648f0084f71bb436f835f06ba101420181bf0f15097e13d810b0106052412f427b821609ec0a78ddc84f7042c13d8339010628fc02a810d0c3e1a8c99588a311d64aca13dc6370de21b7c2f283850dbe042c36583e10106132c04286e702920e441ae8a15058a0f4413d83371d790f466798c6d0c0a33da13dc10b010605241c8838509960d7450a82c5071e1bb404286cb0f4635e4085808302920e441c284cb06ba285416286df0d960f8404286e70f6e32dc1c286df07c252b2041c10d0216021437886ed0dbe0e3c1c2827b0d921b2c37387a307c2020cb0f960b0bce147438d85d719e233d4679867b0f72332419f8cda8107042c3648ed7021a1a8c2eb80830eb6193447488a107a25894765408382161bec36486df0de2179c2eb810d0d96021438d8343070a0f841c786ed0f4634e420c80828e37512478446fb82160d0413d804b1ba917e61c286df07c231dc68e860b1a3509ee08586c904be09ec28ec0bf1bd109ee086861f0d464b4c08586c904be02fc6c6425f8de21b7c13d82430bd60e441c2827b04860b1436f825f07c20214373810b0bb60b6ca56427b82161b2413d84ed85ae3ad21e9c6c91b7509ee086810b0d46187c96982d71b3d097e365810a821b021476e410b871e021408584cb072214741c7808502160e441e9838504be1b1436f83e1010a1b9c7618391058e09ec08684ed02d51476008830d258513b61c2839104be0b1c36f86c507c20e3c37680850f46196432b8c6718de33f4771427b84f65a5a24bcc8915ce1ecc3e287cb1ad50d5e1868b8084bf0d5c12f8de9010a)))) (q (q (ReplayFast.packedGroup 6 0xdf246fc03f015a2074450891711be45fa48bd55908f5237e928891722651cee9248917225d0df69b1911886f7058411d818b06f60df439d4793a0ae402cb078ff68e7740047f6960f20690df604c837d01120b44909920b0a7651ea1bed22322da583c88f437ba06e600c914414582c207bc24184dd08c61fbc11d87e30fd2146c39b97710d8a1afc3d581310106137c50a8e89012a2c1cc10820900e6161c2638ce72c8e144c93a82bb260a17a453085cd06f61bd439d875907d205144988e6d206640ac7f1824120c505166688b6d136616f446f88db074e24bc3c9837d070210540a28bea93672fb46698cd919c203c44f44463890607bc26e8131010628540b08b070a6e138cae28a770a16145c4389647260a06dc23141ef8262120c0b0809526a62c1c4d984170a6e138cae28a7709ae145c285849103de0124b5d8aab036e043a244ca15072a0e3c1cc8397047212242148971158a1b7427196fc958b145cae285a892e314bc4b885348847108c2168ac4960f1cb4b7c4b0580960b0250ac49b0926135a480c05312022854582812925d243c2582c901142a014c0c58b05029e161c8a784ad21e202fc26597c9232a16cc28284db0afe1b0c4d193cf23252c1650a84ad00a6062c0a790f1231a141495f4a15942a2bbe0a78c42942b014c0c581292ef643c2480c18b0d922bbc582890105ba11641a68e3b14292c1636484af0316362a577c18b2ef6453c0ce91690d92395a553c77f06ea0b8cb0144ed850e13b2388c71108e92a761718df494e70dd4bba890294bb358c6b287c51a5d0486277812080a7014c0cc8193229e067c0c58a5d1f0239a4733816109060254119823b09ba0a6421b845908ae109c3519175260a023c025915b059a2bbcb204a5d80a606640c9914f03163dec2568161090633bca35864b1362025411d84dd0936109c9ea966d300928a630f887a852b0a8cb0341eb8bfa4b8c14a8a3e80a706640c9914f01d2062c5148a5d00a607ac8458a730252420a539d68b210907ae26596b73086020c0f58a73299a03443ea8a9d1ce11f560a394c30fa92a76731968b1cbd29ce52f86cd2e2a5cd20f5d8430106132cbbb8459147208dcbb1816303d60a240a38e731cc650d473849e38f1e1304073c5f51b7a24da029c78927aa126c953973509de12940298dff1bfa420cafa907f059a55a2029c7892e6a4f5424d92a7094a12842568073014a5adcbea8527046608ec0f3845701ce014c7318e5f089a39da029c1e73086020cafa89e300a6569252ec18b032606648a78a29154e12b40398a5d153a0c5c5828b070dc629ccb4d916c960f015c56f872d0e4e606c2964b05870a0e4436f86f10106335cbd182c707c217ec2f28c3095bf3b8477384fd09092a7652e818b032600ec0cc914f145212b454e916508b2588451c4a9d8972135a52ec18b032600ec0cc914f14522a9c2568a5d00e22a74bbb8459147208dc09b852703964afc56f94c10986463a54ece5f22e629cc8bc9435153929760c98199229e28a4553805714ba2c1c5828e7126fe2c363c484ef2e692c1ebd18e6e960b062c0c98199229e28a45538a5d14e645b252ec05700762974af14aa7832657a48aa4a9da2ca5ddc8b74a7b9262292a539c7892bea12949ea4a5f8f121e043664a29833e064c51491750076297c8c384af2faa4624226917c94bf45d4a0e95e294a7578c94192a09453067c0c980a501d206648a78a290d9204a45944a298332064c8a78459033e062c09491871c760b741a68a15847608dcc1a9596941b067c0c9916893ef35ac6b687c51a6927b61c583870409279e1e383c90a69197632a865d0955275e751811093a30704b1449c587720f0413a49c38f0a199a4bcc6d90bc924563c282e3187d240e17197d08f0b1dd43c28a6691e71aec33348e78a761d8c9f448d38072525a460c2a1006e1c7a447c5b32519222e33082cb2569221620894ee90a3151cb32484f89ee15bc46288c910f64b3c30e93832665202e52f887f29be15c23a6c53b27551a7e0088339258513963b1971b308d0d86168929311d223cc940882725420004af14203859e0a8438d40e185a203848d7414d898e153c25540e1859a466407091b1007e05347c6973d235105368d88e831d020c5c02584830d3e424c18782f516e103860a685cf059a466425785e31d063a04165862b0d7613244eb866723561dd4aff8a6727c24fb487c805106ea03840c58197022e453c2728a7a829b0b3416583610ed246c40a684cb235251b4849414da3321da48d582030efe1dd40a68f8d236211348d4414d8ed20534405874d23620c5c849830f05ea120c5b8480ba36646c42578317061a1e8cb06909305ea2dec3c7864b23591b4e28693d284072e1410188210af24b3caf784ef09ee43e41ba88c702b635ec7c64203807e3a0c74080a72a26545c0c5914f21f24bf4987870906ea5f44101941886c300fca198789093a12a430e862b0cc646c46c1914f0da6062c053881d2e460d848d646d3a8663a0c7408e6509de202c3698926901712949f9942a8e9b019c6a143619d063a042a384b30e9a0d823c3c6bf25f11dce6a182008ed312bc951471f80ae558441492a08e371aa4b1a4711a77a227234cc201086a1a6434e85c98b9217ea37dc123126d19065848b1f06522c42210c5650422) (q (ReplayFast.packedGroup 6 0x4dbc8574be797720b2cac98821259e5d248704bb9976e0b2cac9881d250200fc9fb947d039645c40c4c4a103112ede12982cb2b2620849678bb72e92475a5dbc2530596564c41092cf05c62ed69b791a497670b740a4814f1fb5182e3058976976301849e6492d806624b25d1d03d17132e245d14baf8922006405a4ba3877a17a44b68b7b8bae2dea5cfc61312ed28ae3958399073a1ca45154b8f8922006405a83f501652e2600c965e970f507c9b4860527d92dee2ed920696eb24dc83349c38946124416e89c284a711ac0a28b87173e48541298fc916ea17dc4808fdc96eb1244bea8b7a84a72e7c90a8b870922094c0168019004200ac4b2931716ea5f545c4881314fe5a6c92c4b75970e2e7c90a803f16ea2e3c90a844d24652dd624c846b0bee25bc00c802b004200b498b8469147e033ca5d81e72cc22dd428b897f0b1a259a5cfcb8709324a9c0949230970f2e1c81e4b8fa1a2496c5c6c2ab0e3d2e2601f84a10922207cbaf95e32a22159c9314b7bad363f6a480c5f512dd094e12981450922006424c8901242a4a9cbc089cb20a63d2c833943520c924060a2825316f624045c390531e965cf48334b878032272a5bdc03900863d2cb178f769203094c0a2849100325f5448089cb8376551a480d0531e964c7c832425389de094c01580192e0a12842358469037e4f543c48901242a01c40948f2d0909240625081bf27aa1e24235846912021214ab68f2c920306fcb978e4f00a6249a129c0a509de05142508021093200aca06818b170e094c92795ef112a4a044808c112316060ca8e81cb28fa4362480d24f003200ac0ab810f06ea47f49d096ef2429094e0c580190056067c0cb825316f6460c4808157021e48541ba93a122c5094e27784a30942124401084990056094c0c1951d14ea072c5c4913720fa51f44e595ee971300ac0f281570a0e4c3c5338f0d1e463afc714805b09764db40604b878316128c24884991fa2370c6e0819f032e3ddc7c4850714ea299a48acdc31fb624547d34b838e2617925bdc05321e92de601f957e96eb49542fa926895770a9c55d49d9871627620c4c02b03060fa40c44b71895e1b14be04b59a6964bca5a1c4f7302d2cfe155941e9673415482c8e0720952cde29d85af0ad92c5e1bd880f0d2d2c5627b857526652c3ea488470960b32e42c68c9a95ab1544aff4ac58e4e14b253bd4d1278a3dfa530c2ab2bed28361558b5093e7416c8078191203d0ed635482d1076a0bd400092bc93d361044f249b3898e137426d851f2d99263625e932889db0f1c27643818b1a24bc975965d070255ca498ca0d1d5a410226fc0f109bd24661e0834510e5245e21b86a306525ef246fc70d0bc9212e7f7819b208120d62a984cf2fb5109e21384251501104e08e84130881092e1d480ed0e06092a3c9c7eb0bcd1cce38785e68d8f0aac67146a19fe63dbc893968b225d16e6c0f8d4e8027008c009810e8a03505406a44df8752599a244c0f301de2632211c72b05260e821bed7d7106a500a1bdc69705261a72147c28f0bf611ac01742bb835a5e4212cc5010a122b520f7c4ad123107a6362866483c71df425986c705b25c2c3338e850bc64f2c27e94b082c3237c12c414583c605842418b07012a051496484dd01061224982808f0096553411c834503de07a412cc931207107be0b08483012a051496484dd04720d14583808309124c14047804b05820e6c11984af1cfe1b14ad789710a2e0fd41fc86dd0dde17ac35e41e982c2120c04a81452592137411c8345160e020c2449305011e012c0f1954d0bd20ba45b285db23c1078e0b08483160e02540a292c909ba020c2449305011e012caa68239068a18dc46f8161028a120c26e809504720d149648083160e1224982808f2a9a012c31b85e904b1051624184dd142a058404a9821028a279c29a89710fde5dc411d85b90d42078c1608395034a081a0f1c14503d2120c0b0809513ce137429a89712ee21a8450a85b90fde08ec0c586bf24ea1b143f4852f0e1e27cc0e5808309be3a24583804b0576023c21181e300aa1d6439985cd0dea13f427f81bb06f607bc425873b122d07be2418161012a13740a289710a6a1afc36297710fde28542dc852f01062c1c26f89f30fd2279c35082bb08461d6438792751d121ccc2e686f509fe13f4025808f00aa078c11d81cb03d206ec1bd818b0d4640cc1be81ee8e67120c0b084dd010602540a289e70a6a25c4bb886a1160e0aec21187ef0fd20994130840483d3120c0b08095028a279c4b8977103d21a861cd8b052a8907a60b08483012a13740a28a1503d216e6263984c83d3120c26e8161012a05144b886c50a6a1fbc11d818b037606fc0d281b70f2600fcbb886bf0a5e13bc4f39821040e0e54160804b011e01541bd8e58828b120c26e84df02c202542dc8131028a1b7436d95c51cfe07a428b88090b421a8436687330a6e1c5422e87f283d3120c26e808303d2145a46fc9311cd9212ea24916e83df43b48be81ef08c7175c9a141ef8c3e48720a2c14502c207bc24184dd08c61fbc11d818b0e6e5dc436286bf026214340e58095304206ec0d281b7037e081c1ca82c10096023c02a837b109640cc3c988df122f51242eb905926aa3fe246fd4492019212e46f873b807e02b441092cf2e910df639d803f1096) (ReplayFast.packedGroup 6 0x142a0f2c10509c2116431c8c3f03ca09fc20541e5975e00ac1ee826f02c228840f2835481e7116427080f3175e05a412984a30922199c32c816084a7283c3e38a1a81e71384250849107ea0fbc2c0825306960f140b485e70aba1c3407987c713aa299456c8c070bae44ea079cac7139a03cc55f8c070c7e44ea335caeb0f8e2b4a32cc27f04dd0396072895e89c305a41b6c9770f86258a130c65904c217a21aac42906fd0416082897b0cd605a2082c169020a0d543d787b1158d0d5657487bb159d04163c681690942124400c849900560d541b6852b0a4a26ac28f8acf04fe2a942bd8ab90b46293408a858d023e03c41d481052272230c2da884286db2a441aac63902d21ec455f873d02d21ec439086ff06da14ac292899d0a3e09fc54c8aad06aa29021b6c1690f622a1a1aac4e106aa176c2e986d506d903964bd81690f96265c072893b14465fdc36c8417122903964cb898b02d21f2c235893b145a03942088aad0e4a27ac13f8417101229043878ac306aa0e9454c8283150e14ac4ce811f2bb127ae0b48a23122a24ea4c5c99702d21f2c49d8a23145a27ac4c58915922a2afc31cca3b0c7124564fd89150c0a2b0a4c5c41102d21f2c235827f082e2024520870f15860d541d28a990e460a0c543852b133a262c08e92908c73584c31c4a3b8cb2237a125c11f0495265e0b487c512ed1c76234871d0a1503ce52080f3153112262448a3b01da265a532caa101e6292252cd66b022d288e5118ae90fa62b3a511c7c90f962b1a4f9c9f314dd287639487470106299a0f2c1e50d1d282655480f314a1237e23588de84df00b400c826f04ed27ce4f98ad30f722b2a4f9c7d10f7e2bc22f6c46b0e1a17b24ebc70b0e8e1e2a1a5c4a10e1e0d2a129c169003200ac08781170a52094a212c4a309321094766491588d624524cac7150a1524ee49d8af50f7e2b3a49dc7cb0f662b4a188c4350621245634685f692031ca43a38a6691e725f44bb4443874a110a3b5ca1d0c06284a335c7ad12ed182e305894c8c7311ac01680190cd61c342f5426fac2609ba2aec4a3092210ec1f0870d0cc10df61c286df07c1094e1298acb159e1f04563425384a62ba43e68aec84a71f1c3e18ae483132a1c54887c7151905a61be8b8904a641942ae92150d9206245c482531e9600e41be90651be637c490f81690946124423484990cca199c70085cf2bfe1d1c58b8b0f20cd15760c48b8904a63d2c01c837d20ca37cc6f8921f02d2128c248846909325cf483386bb0ed22c5c3338e010e8e57fa129c18906fa487c12984a10922157490a86390ed63f6c8eb8a7f10265d7c40f954324c51dae0c493d101060df490f81690ed630fc48a8785089a1aec798476b807e173c238889f10362ac47da46398312157490a803f243e05a425184910c72199433385cf08e2227c40d8ab11b8637043c246398312157490a837d243e3f6c155821f05c115761be921f2eba1b0c364980903d62404935437d86fa053c5d143cf83a64fd21bed21f03122e2490a837d263e3d2a1bed21502d20b444a84189831205245d1849909065aa405f4189890648540b4801906fa3b8c7728889031242f4187923305ea288a1bec48302d22e8c90a8a09043f0b449184189894612443c288f282d30f3c00c802b12c605a44eb8137043d05a65c4818904a6407c1be905b0b6241848298ffb09ee066c49d89c708020fec1fa83e903922a9451d8a6914b205a45f3855d0e06084c2078fe528fa1dac25f882b10fe225c31c9332843f2e240c48253203e0df482d89630b6241841e790530942006401084990056275c10f815b13e63d2c01c95bb1026204444b952f08de3f942b289950a42168c961975d29ee25ea4cac02d0032008401589c108022a424b1c02d003200840159316879f06245c4801900420f3c7a58963026e120c0474963892212644b1852709ad258e0c48b89079e3d2c2418994879f13bc0c48b89007211bc44f881b079e403c4b18b8904a6062480f84a1003200ac09b813d1ff65a940d5973e879f06245c4905304a6407c1be905b007213bc237889f1036226c9578839112a228493e8df31be2128c25081910a822fb40af856f0ae63fec830875b0a0e299c4b18211266e0f3c3ac879d16e9258e5c481892b2a414a1bec4a108d611a45c481891be637c42428963092215ec27781c51ff6010c0d9900f07ea414c129901f00322ecc7a5888909063f945438a6504360df25d9c043027a50bca01496388d611a45c481891be637c424284a1092216020c4c1890906258a10fc4a1003200acb5281ab07ca045a0c4cbb917662f9c6018fd71b82370c0c481cb176e0b2cac9882310b220849678019005655a42778c111fa206749ca85b11eee303410f4c11892211ac23484852d65300e5dc8bb317ce487c5db82cb2b2620849678579007e006401594b32b7655a4238813709de275c4cd91449767300c5dc82cb2ad213bc6088bb3242a5a6c9e8919505c6458a608cc03243e2edc1659593104215e401f8019005652ccadd90f5181b04dc4eb4c0398060b2cb4f4c03976e063c6018c0d094212444a184010af530365c482530392250a601c0190056275c1659593243e00fc4108579026e56ec0ad8fb497db5c44a01821126c52f9e0fb81889773487c165959310424b3c5dc8be705c6))) (q (ReplayFast.packedGroup 6 0x6401583250fa20cec088822f0f7e009c13b811f010224041a289db15522824147434589461244235846909320d7448086f514ea0acc4ed433b82d2020438a8140864b009c4af428f8ace43fa13bc7270e5227ca072c0e5023f020cbae40e5805a00ac00c8021262e047c0a08169004e257c4a1821901021284235846909321dc44808727148a25fc4bb841501161474748896502ae1c740724141804e257c04087d30f7e25cc50e897e823f009c4af80810ef61c2c0b480f18fa225da072c01908d200ac4c1850a804f009c040846b005a00642348021005603940b480f10e521d1c1a59317028225cc08f87cd0dea08be3858976828302043a38729053211ac23480830d1a1bd44b7870b0c15047e0408071064a0fdc4a840f192fe03944b5816901021edc1aa897681cb009c04087ed0fd62e7c4b9408b845e0502013c081129a009c1a580e512fe25bc045897301e21fac08f40f1810205a43da88f2811702041a5897f0fda4c840b4808b12ed009e4a68081004e020c3f6932102d225dc13b80f1120109de4bf808b8f6e25aa013c94d004e109413b83c10102128c235802109321f84a7584672976197c0454277894611ac24c83450676022a078c0810e2e1c4c36b9321068a11ac4048083005a00645c783f70f0a09dc0b0876b142d0206bae846b12f603c436286bf0bee25bc040894d0c0a182c46f896c845f161c2c6822f12cd099601f942c82f31bf41d541418b22251a013c4a30032009c010849900560dec1478696823f181c4bb40e588d649c2045c8090d350206bae897b0922126426b84830116020407886c509c203c43d5846b101225bc4af893f07821fbc3f382c7023e25dc4bf8287076e1cc439e817912a5022e04080e50922126426b80f109c212840168019004200ac2418739011614943f1851f128a168c1cd8287258608144bf893f262e25942108946811703c4362811f08d6202427082c30486022c4b7895712ee0994301896c811703c43d583a508861a54489814081030394248849909ae03c436284e1078e14ac045811f05864b6c121839b02ce03a4040852701e21eac0168019004200ac98b896507ba25dc1d8959c87bb244448992eb116e137a040c0f10f5625dc1d589570102257a1d5c3ab14225722072c4910932135c07886c501ca14ac1ee811f0a4e10b44af89770412127ca7888850452277a24fc0f10f560ec4398891b11c2221407887ab145a289c4da856b0b7d10b622e80f081cb03c422e80e4845f11a4103c1310a2d05e624f8510823f11ac37b86f90dfe179456d40e5841203c435f846b010613842348021047205e43f98729086a03942c394bb0f2e263c37a86f701e21eac216822f12ee1cc448d88e10b7a25aa072c4e101e21afc10481790fe608e407289670d8a11aca7186d90bca081c216822f023e1be437f8ada845f0edc1d78a78823f082421680f10f56047c0a0c73112ed047e08f823901ca0824234891b25f605040748531045e142a216c991134e22144c44207850e10a20bcc0f10106138425184a108d611a439387e302f21d644fe4179847208ec216817907b60f24248849909ae1284241851f058e168c1cd802109320f5c10382872585144633d950489f700b400c80210056257c98b821b127d0396072846902624e9c28b44e192f603c4365975c89bf149c290896512ce1594ae584fb128e03a420642538a92094a244c4a529b110a621997b887031ec41c0414d88d2053219bc1cb066d102e2658d4c8493151c12443f1807e11c215cc3c505710f7e265951c87bb0a1cc18436d895a4afa1aac70b0f250d2e21496fe81e31d6c0784273831e524a08cc4bf023109be24d97be84a71baca6b424f808a4a92125c06f14f9092625693ba831313042a14105859e093a078c16901e20db2079c187056503c60b48249031214ac2928169049203c413f8a410f8e2922078c36501e603941e28169020a092433582b90e4e0c5c03889c30942124400c802b0af604541258a99133a2b1c0788273180e1d8c4e683f504a609bc2f69111049a2afa139c6b12275092e38187c7154226942b284df01e221d445d851f09f62ad2124c0e501e604140b484a10922006424c802b04920d941258ad3175614ac29289af0a3e15ec554811501e2168c2b290ff0b6644e2125c3c510e610a42f386d90d861e8a124c0e5078a03cc31c81050696092c124810504e50d2e48c827384fe2942125c27f13e9092614c80e501e605a42508491005a0064010802b10e60d0c61f8273016a4c5c4ab896d12a20fc41248643139e16042da91f883cb07648a740f381ca13841178019005603cc0f283f507de296400c89cb07ea13841a5802b07be12840c3822f08b200b400c8021049618dc4b18355137226f44e387030e8215943b689c1125214ac42084df13010d5624884990ad2135c29584892235092e31c83c504121244235802d0032126417482751012105c36686d9028a0b1c143962b0a22135c2c3852b0a3e0d5452089cd133a092c556435586aa15a459484890d410d564c089b9138e272407886d0845f128424881bf0b0107962708459175e18e461f8021093207940c5822f04560fc40db80cf04de05845078a051426261c4ee8703023a0d5450580f10aca3b2401f80ad103a2284acc90752b5244ba1aac4690e1e) (q (ReplayFast.packedGroup 6 0xe1c36c83e09393126cc0945718a7e15c23cec4cd0f39039e25e80e6851f029414749c7813a3a924c1c4cf130504ce00a813283d312bc0f4428987220a224e1c0992979140e25985028f0b17843c249c18a0a5d3227dc09f0962140435f84d10d2613ec54049bd80862fb2392c725282526e604d8a288463014411849b58e4a4a524d7c0452af917e63e185f88833026c20c428987360a224d5c31f16dd13fe27f93b0930707b42d244eb88124e1c0e4413389d604ca3e2c983175104ce09985168f831f143e087c90f9e2f6a3e0cb990f822e6a2a7c54f15a9269e01c8043007e3cd24d2cad706de5f343e88bdc933b2c8c58c87cb1621265e0ab88088f7b09fc20b82708d9f1b3c591460d8c1a2c6a3dccb1116421ee4592460f8c1e265c3e787bd17b9265e5ea87b917b11f165eb8bd50f8a2e5a306c60d164126464c88c2718260c7460f499193220c8418f8c0a932330241948c1c931f29744c78d690f9e34ca4c7c7c90f8e1f046984413a63a104cbe78b988c132d543048b5293172b9c6768ca2931310d41d24987807e39624c1cba70f5a2eaa4c0cb23185a2c624bfc5070225184e4fb97d91ad21ecc698460f972e5f4c5cc4345868a184c3078bca92f713fcaff48298bb61282061c0570986558441480c292f304f402b97ec92ef4ef440c496f92de32121aec20f06b925ce21a94ea92df32943d98ca692db1adc5a848d38bb6234a4b5d5ad1495259e0cb89658a8228f24b1c05701151dce3b980ce92bf257c81944a1a666232c250495f859a482a2b5c4b30ad5256e2d7853b1cb9255e0bf88750f4a2c5a4a9c5db04c915be2b782c092a312cc2a68514929b055c27c475d9052569a0f2c1d303c904862598661024215ea2b8c5b50eba15c24a3cd8300a52516302847e89f30b8c40480292fa113ce27984f911e9250e21f85b5044503be07795ee927f0674a0f493b85c60dd446347b582ae1ed249cc6eb0db2142a461c8c305463cea494c0df0356045a48dc0a301be00ba185c5fb06161a6a48cc4b125ad2456195833505d61804af2847f09761434487905c92230b6c93b4901854e47b2479cbcf0c262f42470c4f72a564e5246fc5db1109230e15590229177016c1538884916f016c442c039291211c2251c4f7094521d61ca880f12c121ce0cb8f7a90870b447d44841a966451a41fc5cf2fa1202e0ab930e90130dd40db955e8ff706740cc913a8fe7295c96147f1a73a447a284c50928551fb63848205024a4c3a3f5d5ff0fcf0b8ca19479d8f3a24e2154c2a9087a0cd235cc2e30d711f862c995a88fbf163c5d047d3aa5e1eee4088ab08f6b0dd40db955f022600a427796d312051ebe277852e8f2f06941ec81848f27552445146a18c5e1a823c2c62d2db915ae2b5811b2d691d862e783f08c531d743b086288d731ae4ae84783862e01c4a6a477b837e2b7a3b8c2dd2a651206240869a8edb00e455d9112854b0aac152418383060054a3845c38b8628ca3b5c14921691d668a3953f1ee91d2e31889ac8e7b18c456f4721adb220aa38ed13b289a498238bd23f25aa47a2387c4d101a25334381d4c308a51bfe0d193c68df322549ca46f783524f9236ac7ef192911ae266846a8da34b547cc4667899a199a350c55109551a5e267971e8d231b04939468d85c64e5a335c55326c9199e2a886330955197e38483a0823f12d408f465d8efa1fc471b455d8c5a157232cc547099e12aa31fd4cb0af5140e3c185028c7312d43c481c71515182e391872508f1181e26695671489180e09e96228127005404945f7863e330a2f6c09d2955006600c865c8b7300642dc45bf80324d7a218c019086116f600c976682670064099456f80325aea28ac0190a2915ae00c97ac8abb0064726454380321d2a28ec01929d1144600c929c8a03006434844ab803212aa07fc01901fd00be00c802e89f710d42cf83a489c30b448d344df95462252251d52b08d9128627b856e893f202c4154295808a0a5224cc72b2f05124601b8aba88d71e6458b4469a84e1402221c54726c90d6e1ac835b0ff510b60ec84c3032e4fd2212c0e12b25108601c8474882b037c026942103061c2410281252e7d104e3d987b917b503f62c381d32fd503e607e800501f10f7603084bf26b600149fb43cf89661e242c143b78dd225e21d5c01908665d9a1d2c0191976607c3d2435d875e104c5124345aa422f2219dc03b00a602b2192c2010a010a961518fa4851f0a3c0c789f0851f20fc8a74277854a216a117c2ab054e47aa0b4c3a52ccd050608b8527021d047e0e39650811706741e740818e5a2b12016cdc928de379a015c6b30d4a4902013c2f5007e4f6a010d47f11da454200cc02712be00b400c802100564c5c045808102821f44117408b811605a2078c5df2335022e04087810115039639393fc8117020400c8491011602d420080b28117009c4af80e50102100401380f102d2022c54a808108d611a408f80710ee1022e078816901ca02043f487df04ee02041f6802d00320084015931712ee25fc4ad808b12ae2eecae4427787fe0202078c02704ee257c078896a84ef0204385814112d5047e4a8832712e5039604082770ef609dc01380e509f608ec08f808109421264480896b12fe0a3c0458a451d210a3e23584690ee109de4b58169004e039411d84fb0102) (ReplayFast.packedGroup 6 0x292cab093f1059625da605c03900ae209c40d8a4b2a224fc403c82cb031625dc88b4c09a72254ba572c495097e2b949df95e4980f12b428e4c03a2e644949e2923697db06dca8c41198d7e04625f3c0e1273d0466264879902312f76248919a97b746dc7c996df23952f663b186b10c892f5636197c48ebb0aac02b80392d2a55843ae91d097770b2c5dd4bd19f2a5a6c7c74bcf814615342554bcb85c65baa4abc4c90d7618ac5e5895705c604ca5e6c6c92f89171638985c497972c5c43a94ea978f1aec284c4c925f10f3e2a680a3095614241e74bbb8b9e1da2595c31d1695296e168922e90af07340e9918e8e3312b438c46679e6e3d2c0e685838322585c42b8942835b13242a69743035a291433343e786ce5e7c3ca43d9966a2c9c1948b2a84b35b7c7b441ad895a1324051854d035a296c7678709040a0f6471f839f04b2044c1f385828ccf12b426480a30ccd23be47792af2c2d158e1178fba82330464c1d84a51152158c2d44bb9806e00d47f546678cce153405182592fd12ede12892449767022454f4baf8596082a5d5c4ef04612ea687e824121ed2e9e8da824123352e8e2ad819d10952e7e0e5947d241523464688594954b131c5524b99926e45fa5cac9372495233693c94088bdb177ca14424d8bda20aca5c40f98336187c353876328ce233446485ab106e4c4c322824d01f1139e7b384e71ef12e3e0dd8b8985b654025bbc0332615223669b96248c930bd430f86a9133e1924b22833129ea2234b274b7584a23eaa526d20d04a2482a4bbc13714990e9e0ca83a6817b010405e4711806e25da2cac4c50b29011602287108fdb06ac3f640fd8f5603f220ac1a908290d7608e835c8183130c0604a69ae8e29a23ebc5b30fad272625289c8965f12bcac0428987120a22099c4af29d9008e01181328a2b12bc28a40fd8cda03f2594c61f20751f5e35787d688d3133c23449bd89ee26f2587c15524210916122808895eb150c3c54af180c2015c7b64aed93461e843a8857a8f2f155c3cb4aeb8bea2f1a07dc03d0c3e0b4c2ef80fa95d30c3c5b94a19943250a24fcc7f713f21fe2091c123098a00cc9d9944a95cb20ac45195ec95b73d1482693c320b92b668cd942523692b5e09b81cb0066530256ac1cb14b60792569c0391719218e36292f888db175c475889708da5e1213bc1d304ed11b6236841f8eb62e5213bc1cd201101962ed80450bea12f430f86a511f20194bfc936b11ca19fc431841f04fa018c13b4acf83762b2a010c6a900412b2e16580b6958b0bd4818434b958a1692188d3d506220d2c11b4ac7a52e3e2a0aac5d70c3e4adc44e88950b5621ecbc2853902a91c4615185db0e210c5618a8350958b0c442d14ac3a5aa1ab414a919890b74bfc527804f1f450bee42d903680cb23e4bfc84bd0d4a17d430f867f083e4dac030806505f523e62eb88f892ef0a9c2ec897700f52afe987917e957707349fa49f583ca453c2a289f4956b12d42a68ab490b71e3c81e42838506216a0acc1590add084627b8210957310cc5974ab583621602556c6452e1211d23bbc4010eed2aa62ec91e68b2b4a042ca41dfac22077a552c55309551c7e15580350e3d060e0d8854d03052a860d39004947b56d40e68a3c9533063c7bd4a91813a3dea18ac31506992a360cb8926950f0c04a7f4a7d8bb6457a53cc491234129d6a21917e87571ca41d5491b80a2246a537c1bf257d29a625a809f0a3a199c31889ad299d299e0c7926e94cb06fc3ea4a5d8736520a52cc1e52d01295e2ad89312cd12946153919a926b1ce454747578ab624d40cf8f648eab1d543ab4315a5ba0c52526c2992dd51d5e3ab84aa93ff50ec4ff94728423036c021854103221284999935504224b9a3f6c7ed060529262eb85e9166515d62ba84749483177ca3f8807113a122c99e4807aa5651fa2b1c8331d5109160cb916481f7158ca3f40bd81b6027407d816f048a02f4403468385a21a0c0544a3da50651ca4d7c5df135d28ee2e7937694671b5c372850b01c900662a78018945b17649ab4a27abbe4cca50dc78f188d27be35a876314352656a2f878a910f265438a8bcc8ae70bd491243a985ea48721d3c54101b64d8c996857301ee03ec4f783a9110e0e9ca834a2588ae112c1d04a23aa5e5612510d3250d0d28760d282369437175c4f84a1785ea5fea341c683104925fe25296db15050dde1bb897e8f2300f43c84a13a72a4dc4b124a118d5a0a52507c1a516311a0e47f868294170b44a5446238a8a07644fa40c183ca0302010c61f004113ce311862109e5137e26f936e93e727cc9a04a09831a4f624dcc9f3306516562ca89b893f71acc4fd4a058986258a119c1a10465258e0198962880707242014595933e1654a3949fd999a0c7466e49fb8bb2561a4fbc53b033a16c49584133805204ca341c6a90c3e0bd42628361076a181434149f5a8e627ce419841893e300fc16892092bc51b663d586d893d71314a1f463f89661e2416e8e531d0a18fa4efd55b133256d24eec03f2bad276eae687a10ea212aa4c7c4b3007e564ca8882cb0316198c74296528db3359cb7489a30db2263a4eac5cf1001273e166896a939b13149408e61275519c604c928110f619c455e47bd8e161ef24d5c2990185245ebde89cd122e26aa4e6cb97063a2dda36cc7a70f42)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x46d20eacbd520325bdc80b413faa5e5b8a09cc1f32cf502f69ca8895114256a428684bf0c16227c40d889b107200e402b809b06b649f494084f70b0e54bca3e928b2b2a558409c95510a72075c0ea827d027e036c0ca8621017a0e0c11e93809363151cc0a952f28b918f644a889711422b9209cd47d25164fc409c9560848f1334aca8c091021017e123911d048e017c02e863d029e2586b6f92b72bd2227c60591088c7b446c31e96df09923fbc25892b70bae243426d889d1136485435185ab255e1d8cc23864d03162b2a492d0fb0fc351e4b4e463d8d86132426d84b11fd9091e02f805d048e18f4615814f2dbe48f231ec24700ba18f43a5d6df241d18f612386c30992136c2589036848f017c123863d0e7b053c5d9424780be0174123873d0b32130c01c874b272a225c0dd930a8e975b7c4bc91a68e7b1664b6f920c85ff00e430191b6848f017402f9035048e09aeb6f9030848f09ac18b80710d8613dc26184c909b612549ca8247112a226c45092af11ce0bfc2f895e520650bfeab2869b12c240f480082ff29860694a5a426b92f2404a123c1d915c5017e02e826b0e7a5b7c038805f2eee38f489486c1048d017e03880bb017e43ec02f91248e7b0174b6f826b0e7a1cfc02993ee8e7f5ddc0388ec70d811cf6135805d00ae02ec39e80bf274646e239ec05d04d6015c05d89e9017e469a388c057274509ae02e96df04d518ce0de98508bf304f40e9969d280e0892135c05d0bf209acbbb912484d75ddc91b903f095a132402b80730c6606f452792f9121a5684b14826b0d46485416591e705862aa415389af2d92303c64e80ed0f861c42319c0390c0646d22fcc07100ba132425685f90c6638f47f791290a3a091e95b824721d518ce2cc86331fe917e625684c900e2156c01c805700e65ddc39e8eef208614748bb92b70bae510c44e889f237216ac402881b037a293c97c95a130a209ac35182cb058608bcb199301193a01ec30d873f0bf11cf625684c9097e01c401c80bb2062027c39e81bd149e4be4ad0801704d61a8c16585d7260211c430e889d112a12ac2d588a10a9658ccaf2875b0be215fc2e68a2b13591cf601c8603234d1b0625684c9014636b4a688bcf0a861d2a31dd4772d2518ce36184c9256e2254608928111421f84b404259874e5c5a02ec25900ba3ec228ecbcf299e18cc3a5425984b25a6c12c805d052f02ec05f8fa884b301747d586c100ba096414b873d0962027c360805d0086147431d81191f5a3ed49ca889d0b5628b41de8c1c8c773ee42eb8119272a485444e87630d6216ac513864d0c3a18ec55281951ef9147628e829780ba3eac14b86c100ba096612c8f6a852f1cf402e82971f5e12c47d6939509ee243444d8fb5255e239a14bc73d0d82017414b89251f1a175c0de8a4f2b42614413582c32f523e62492c04300c23ebc2eb96a2852f010c03084b109923b0c6d58fbb0bae11c444e88950b564a0445085850be250047c781bd149e4be4ad09851002e09ac35182cb1f364accb64861d0eb60a5a39ec05d1e791b06264805d0d862b7479e459989625e0228ed6f715110dee25a81bd0e7a147212ac7990d82133434e837b04aa114439b95e683bb03640ee44818d7e137204bc59928a2025ca22405d89020174492814521f124962d29119223e2494b4d95dd224d249624184c92bd6020c128805f895a132402f82d11762447202fc03f27ee38f463290ea80bb120402e805e89e705148d4405f80be0bc60a291ae80bf16940a2969b234d017624085a51362486c0cc805d00be30ac90b405f89061324af586a32ffe175c9bb841f046901764928c6d18560b444f2881d2502209443685ab0332492477c8efd098627a4a5286b30bae4acc154805d00be0bc42794c6da46a48dc27b97e6924b120c26484ad2bd65d6435189e5104a16acbff92b30c3a482c5e78924936312049fc89e5103a00fc9fb84c9136209449ce8a23b096461a4d8c06113d248a22d2c0bb017d13962eb84e48903169424046f9828a46aa2d2c4b1099226c2240cfed0086312426481450902413c80d9057097e018427b98492e6241748058553144512060a290130086312426485a509ee066c63684810d7e1be461990528df3066c27b85d704224ccc44a889b255e519cc25900e890340cc62484c900861694636848304f6125424984810df131b66398c6d0b624132639c4f700c2612481b45a5a09601842eb8471112a4a0445097d7280251f4ad4900720aa072c28685530b49120603084bf25022284a3e928b03960bac2404c6f8d865c02636d04b209a066c29d85d70941319e0a28fe898cb2f3c0d9873c989313245384a4983fe2922623d829110530fe0e99378985b3e2c7cf8fa7033613dc616492580a60abc4118859104a16ac1688c3f22d60734492848b257130fe4f081d326f245c2279c80309e64dda61dc6a308c530cea33934f119130b699988cb9196519a615c5d727c1091e1238894962f5a6c9204875899212bc35d862b162e21d41d24c1dadbe3e6228ec09f096a147260ac763166d304e3619540982312fc04d887b0c3a2a8a606d23923e65ccc9d64a2d859e28b25d7d16b245a065c2a0876326e92b5e35884e492ef2b5c11d43d187a2227c01c805700f2507c409818b103e2ebc52543d1904e0f4401c88271036) (ReplayFast.packedGroup 6 0x3e8a12ac05d027e17a405d805d047a5a64161947503823ea47d68f8d0bae3dec3598191186a303c2da82a3187a1afc7d3423d89620134b7084cd0352037c2a985110162527c0c38a4515060f942838aae827f12c44e841198272044402e823d027e0464235901a82330e7c25f80390232402c82281cd0d8d04661cf8247023209522c1c5cf0532221209fc111099a154c09c823d00720e7c09f87d3208911aeb6f9014827f154c266813e847b04e4088805d047a11ac7a3901b20164114241815b039a413ca3e882d105e0464452885920ca56a428696490c52415a235c111027208f402e82470b06091cb808f391e863cfc33386b30bae1afc4848bc9092a11aa2c1c6bf2026095681a9031200207342c1903c848f1414124423d827208f4bf885e905d205845b2423d80ba54ec79e41398f76044402e85f30e7e1b0c09c82550d8600e402b823d209e415c80584bf04fa091c248935b112a04dc81580d7175611ba28ed6f32c2d04e608886c30e7e17cc09c8255a036238480b41398d8600e402b8139209e415c13e81191022225483284710b6a4cfc5df413980ba0c5c03886c30c0e13342a9813901be252c28e84910cd60954812849512fe1354290971c8a3b412c82985d70a39252e36188e184fa5b8a39fc1110d86608a2f9c1110be61b0cb808f471e72175c39f8f431e8e3d2c2da86b10ec6355c6b2874b8e26252a2f9c111099a1b0c2f98f3c8e7f1b0cb8081191e8114762da86b10ec6355c6b287131329044667281110a3a1cfc02e855f235e5b7c8d3473f8a3a04443dd873f0e9648a239fc7bb0fc21cfa465d69d105a15e401c805700e64aacafb956f23d91cfe01c95f705564842384c039153648fa28ed013022240dcb4e882b112e4adc81c44ffa56e41121cfd03f2dbe413a098c1ab293e12941818709040a38fc1cf813106ee13fc5414277a56e415a088c11104ee2b4402e42778222147479e4111822212c496b805c82231cfc4658f3d2026120c088827720ae402c82e8191012e01848274277a06e044413b80bb03fe40d481885b12002160c81e86bf0d6631623d7c50d0f5d044681c805d01be056c024930f03560444277903703a64084a3f8895294240ca465cc6f1e791eee2af805c8e7f017496680bb00ba06b40ff84c925f21afc3608f451e723d2c0f285b316611b06282815b2b7a09fcacf437b86f62ac202ecce500b903be0778b868c7b00e430146298322250a310d13921fe278487745f3890657aa28ec4832511143ea3e882d114a16121bdc81104fb13346044263b09e5a4a11bc977046d0756b478ab080bf12c4264851c80bb017c88f81d500be017413184c90072015c05d837b017e4e7413e923f055601e4a0f88110326288c925427d81760dec05f827d04a2064c59f923886f700e41bd850f17aa00e49119395113e206cab082ab09220ef48f6450f80720dec264905709ee4e54c0b8895112e41144508c130d862b94827437b8992151cbbb8a450a1e5f14041837a8a1f413c2cc904484c7075402f805d04c6015c287939d2746472a287c057274609448e1426383aa017c02e84c90072098c5ea850f0c5218842f94629a386516492546219686472cb499443144620422f9d2392376515c91f450f97aa13242a38a4514d2143c2cc8a7523851666b7b87ba8a1f46eca21917884c7406cb4994591022415cb7b904e83ab017c88f805f00ba02ec0ea82632072143c78e8f1f017e490c9ce82ab24ba507c36080528a1f49ec9ce922304fb02ec05f84ad04fa0e0e1559817283e13bca68805284fb01c477a86c122f1098e0ea9229098612c448684c90072015c336809b09b61b0c131922309ee4e5444a88a106b61d34c0b92391de64854ad495e5166e143c2f9862884c712c426484db0d86130c01c80730c660b0c2f4826305562d345a5956119c6176c2c7881123e62284ad442638962132426d86c32421075602b81d504c609f49d191d084fb015c05d89e9017e46ec5f3921a83ab12c4264859903aa474478e8f1f288651648c6851d24b9075613e838309ee605c0ea4383807201cc3018bda84fb12c426480390c063a5474b91bb0a3a1d748a7426380724174301901a83ab46ec4bc924280bf017c13181d500ba09f4094896084fb09f431083832f8a1a8c258890d099a00e44d8911b2dbe485495b85d709221d8c44e91090b5660dc96c4383adbe3fba13ec4cd18261b0c5ea8ff10c7a4ada131c1d500be0174131814f04fa1882131c05f03aa01741318bd507061886b6f912487072f5413ec4cd2dbe43ec95b85d7112a5264a9781cd0aa643aa131c05d00be075426696df256e3fbc44a86c318123fc20ebc8cb08dd075602e81d503ae04a4b6f85d727de4f84029873f1765075e02e81d500ae5b7c0a793a3234d075602f805d03aa075cb6f92b70bae22742d5826309622f54be289090d4648543b18acf0c99098e95b889511425b7c266823d207e56a4286952d2006295c2a08ae311c2072ca5b8262847b4adc44a88a1112e133460986c315ca40ca0ebc4cd2dbe01c40eb8bd5241a151c522837a83af4adc44a88a1112e5b7c81884cd2eee304c3618ae52095075602f805d03aa1334a2c96df03ae02f48da41f38ec61ac45ec98390c99075ea2c84cd17aa02f480b41d5adbe4adc44a889f10365a4c0ea91b72dee)) (q (ReplayFast.packedGroup 6 0x2fc9ce871f247e50d4c004123855e0e7c262939d06c20bd4137920d2bd21b241a28123242d0d1616c91dc84df0e7c15784c506c20bd41758019095e015c1d986c904de5d7c4098a3505320d141a7852506aa15ea1d9c947170e482a091c1232c490d161a2961511e50e7e00c839f273a48921cfcd832f6a014ca06436180762af4496882b103e225cb83951085db1b243b842af81760bb405f82ed06ba0d840c582af0a4e5b1a157c2ed0d9212bc26d8e3b273a0abc44a885d07e10d8617686c9095e136c71d939d00760d8427782af103a2254056837b87e20b2cb4242af828a0abc93e88a12c4a3f0c53b8fc086c30bb436484af1c764e740a282af003257bc4c38895059649f445096251f863f049e283e31efe3f241ea81a70d56286a1aec6c909b90d6e3c9932a85db0bb40a28fa885db0abc104803b05da578c1688825103a16ac43688ff0b2a1922176c35b055e05147d582ed033e014c6c18fac86b705147d843598bae0d82176d78b145d0abe0a2827d80323eca0b4c169101a24ac3a088b9062e542c3b34245807a0b4c2ec88cd0159082e1f4812f0391077e26797dc80c711f423c8063136907565738cbf194a1ccc3df8c8a835b2c7c2008bd682b32284a8a4151835e571a098c09b0986611499c40d78f12263a060c35b22f1017606f80a30092056200cc1d50d76006402e80c10d86035c0a2839f06f5035e0ea86c30182006435d805d01d2035c098827d2472470c925820b1f8904c60ea86c30032017406080d70d760dec05d81ad048e02ec0ff93ef2d36062c8da815122e5035e36186bf0d761b0406b92592472470c925823d087e06742da882310b2088c61f81cb039a4944b55917e81af1afc36084830d86035a088ca6d09162f62060c1d50182017400c8131297e1aec36192e9028a04441d981df06b6065c5c38fb082230174a5f80192e92227c413811082631aec36192e9028a018405281310766077c122939f05560f440b04245a7a200fc7e98fa3085a202c1ad41dfa7a247e41ac8fcc8263055cba493ef112a062c940930928f903060ea86c30992006401f86bb00ba091406082510262077c157855318860d6c5c393f717a10abe01f87d32a5e3f3440e823c83bf3ef491f826b237504c6b4d974927de2254c25828e8183006436186bf09921aec02e82ed055e02ecba493ef018222540c5813125022284945947d0b0a0bac0e585f103bd0bb636180bb007e1aec0d680c105da0d6c9fb875d1f290d6e9e88f8506b2457a176d1792376278492140c180c25a6cba4889525020304907424583aa006402e82ed00ba1aec35f82470906056c3618019048a0d6c26686bb048e488a1adc05d00321aec36186bf0906091cb4d8245807e485412291bb247e4fdc0ce85b5185206ac8bc42ed8d7e107435d86c302b6120c0248061097e00fc074809b08d65a6c57f9353244608f440e8821250222841ad92cf251651f430595a92bde0bb41ae850d09de2e442998c410229133611e881d1042228496795a90f5e57ba235c061097e00fc12291bb247e022c921424582b64c449f78245051d1076241815b00921414b9b964904fe008c08a43e58a9e1da20eacce503a908f6aa1842484170aac49f41d5847a006402e970103aa082c1bd83b31f620aac9cf83d12e510ece7de95e9170e47b4bca923f032e202c8bc420b84160e7e074827dad363edc95b95e9113e302c8f3420bad361324ba488952502228413e8c1128fa56a42c9920e83ab006402e84c925f20754105837b9f8a48e402b8c0d06b30aac1e8420b803200fc02e82af04fa207444a95112b26062c16591af0416550c09642af897e0abc1ac8be717a10d6603084bf007e0d640ce808b170e3f4a1acd25d14c23f32157d243247e3ef44b191ba83ab07542eb93ed30025a6c0ce91b4850348d48da8fb7140a48da0eac4c901765d249f7969b112a0a3c13e81d484d706745c340d78bae035c8da91bf13de471a06bc15b0092485caa1819d103a4ddc93e84ef0a6e09fc08a80d701be560c8b980ab2305091698791d882b306ac9878158847b169400c41d582622a8a09fc2d105a6479a088c2af2a220914ac94019847a006435d813f00ba04440a2962f1e7a055c40480d72e0613bcabd8243013600e41cf84bf270211bc44a889f1142206caf28281097e2284305928106b24a2ca3e80772ac2107408e83b30b8500660ea81110c0e0174264826b00a206dc1718375129a5eec0998985003109ae09f805d02220754b1783e5073e00e4135837b208906e60dc850506d907560ea823d827e04440a2805d2c5e0954264823d0c561aecabd846b007255844088aa311be4092235cf3b09be3d0211ec11100ba58bc11e903883ab0174028823d027e04440a2962f099211ac81886bb0c563cf401c81d5206511ae0a2962f02ae41748228f47098600e41558ce303b2402cc0c8a6a87cb58bc0a28f3c84ab230c811423d8222017409f81452c5e09ac79e413f80ba5df40884119897e338a088c111099a046435d84af09b504e62ed91588233044402e8139023204fc12a83e52dbe0aac05d823d0072015cab088112502221453e8a792882486a1f2c05707ca5f2c8f643e58176175c11e8bdd07ca0734a4c849123cd0f96248915684ab12c44e8805c827f0174b4c813f0bd20b0c12a8fbd2f56) (q (ReplayFast.packedGroup 6 0xb2cb81880909de00a441f8420899b4d04ad3923c825b0d840968a4a89172c1c37a447988d60d8401997c72b6a10948db446b811619b4235847908fb12b428281c513824c6c52f84da88f3003cada842521f511ae1b0803300ae022c00781bf08d65e5423c847d0f125ed417197a327aa13bc27e854b170a57fcaae8e3c88fb2e34895447986c200cc02b808b001e187c529949b225111ae1b0808b014a11ac0a58a7a88d70f44216c03317190f460079116876714ec6cc43619f56018404594691f5e0d8403094011f190d860458a2f06aa5df47d44355801e3da20e8c7891381022e00c808b244a00649158019055e0aec974916f13c246c2045c019001e448400c836122de09f400c835503a200cc1d9808b02ae0f44216812929ce578c8f7442da40a5904b7792468117015c2618033011646c21d9c27d00320ecc1aa43d183422074940968103962b021d6ca150fd9074613e805706aa130c019808b06c2006476d83ad076639d48a781d102ae062c27c858317950ece02b84c30066022c40591b0875b57a48f1435584fa006402b83ad06c200648c780df06aa06744cb91d286ab09f400c835486c309f400c8360875b4ea490043618066015c2168edb1e42494c1aec0332f8e20842bc881d2502003c25f959507ba4a3c13c4355970e494a157c00f2241030ea6380c31039043625795ae81df60cc90640e38b660432007c00f01c603bc17c40fb80324712077c2af01f624dc4518897007622a440d80ef27e10abe07182af001e3e321a2c43b0a520bda17cc01923610bde256857a855f03ec0718159001e0abc8d380e1004d0abe00c800f236105662d286c92e0103ee00780e32351030e4599281098a030a071c15901c6482c07180fb02b2279440e8019114201844f4806126562eda0acc0fb13ca207445080190176056403094b313d24cac12898092e023f520acc0fb02b2279441085792d2612b43258b7482b348640ac89e5103a4a04b4e89e900aa37ec7d5415981760564c04970082b305644f288210af20664b4993ed0bb63e720acc0fb04a201844f494b31f5d03ee05d80fb017e038c1b040fb81f6279440e88a12c4a038c4f288210af24e7491a86c92e025a4c7e040fb81c6006438883d10d925c049ce8fce81c7006407d980709ee15cc0cc801913ca2074940882310b2038c9fc980709de13dc0ac80fb07660ea20d2c6c52962126c97c415983a627849bc947d2302496c92b924d0a9a52c2091c6c50cb903ee4f2881d25024a2c00c921d01c7279440e928128e6072c51e9833145e0bd49a0803b01c61a0c90d40e3898a279441288ff095e3eac90c91670906131c2a9827b01462a942d486a30c3a1a12061c5b10a76074c3a68677294902f641685791565003e157801901c6003c05e83450186545c40e928101f64ed491540fb855e038c00780bd068a030ca8b88210af200ec00c8ab10751030e00c803b24be15cc15580c2817b003c00c80fb2456048c05e80fb01c60064157803b098606949268ba102b2076e0c58459046d0566261935d014e163c0ac881c834b0abc00c80fb024602f4bb8835d24f6130c0cf951726ba207441188a1255e069492d87df2a2906962d79847163206948c940fb81f60bdc15784c52a2e20744108579033e4d740e58827001e006401d920f24f614ec0ed916505f21eac9408ec11d8a131455e935d0396015c1049745034a117409b8075075a106433892110d8a309a17cd2150b5e1e3c0d287970f4230e217bc2af098a545c40e9281157a0bac4108579104a16ac0cf935d0396048c02b803b2ee2137435182f70c3e116411c813700ea0a6450f834705964c4ca5785d923c90bde091835d2ee20abca8b881d1142067c00781dd24f648c42d78a0f22d9077649b925081f7038c091846b06ba488c15780e3024613743519771001e187c913922113c6485a007c355068a048c007835d017b038c1b0400f8b4a003c2d280e3017a0d1491f40bd8b4a0abc02b9517103a4a049509210801f13142638587055e015c104803b0136294c30f8479033e545c27b93e1001e02f4bf0935d103a208407d85d50bba4a0443d8abd0a7e14f417c82f71dd222b445887ff108a077223cc2af0076015c529846b81c648321b0d39d24190d560718019024602ec1b0835507a34e74920436181c600649128b43055d038e1b080e307a2482c128920e87a3038c00c8345073e0ece128922a873f006490e4361824602ec1aa40e3824602ec071835586ba02fa071c3610e320e7c1aa84ad06c2534427e84ef0a9a069c0718dad0b0e006409182af134648543c783b30d9a251c59243b3abd6571402b95ef1a7e35546a288950b1227321cfc35507070064909435586c20d141aa4361855e49ec00c8361068a45ba1b0c2af24f6048c1b0835d22c90d860918019055e49ec1b080532a2220744508b99055e014ca88881d114249f441384c326ba048c00c927b06c2161c07481290832164cad48c0286c345ec1ae812923250d561b08d8306a90d862568dad0b0e00641578a0b05a22074940968103964b14a98938f00460fac6254355803248ba1a2c71f055d09be30f86a513c5048e09182af013602ec00c80bf04de12b41a29213098a0d549f78b8724710d560c58b0e868b0e0c157426f817602fc9ce801904de2c5c930426f8176) (ReplayFast.packedGroup 6 0x4fc5268013011638ec060400f8026022c0608e3b0026022c07d80c3098a024c40e92811ffa072cb55803300ae20842bc8077028204b406080cb001e45947628025251d0506009808b0126507c0c58057146a204c44b95ef09de0db406184c5103e00cc67181cb025a03ec06084c72d5604fc71d920c827f5f1c953916481f703ec096c09300662e3406140fb8182004c04584c7254e0f42049c01306aa030c096809309de03eca799624825b004c5ba808a812704b409f80c300263eb40498faa827f004c7c6412d8182004c04584c7254e5c0c00980c3025a3edcc078f9c825b018406180132c4a4dac4548f9b10664a82060c0c1027e04b2012c18f004904fe00982470115030606185a5027e015c01981412682294c41685790e1204b4009808b0186169409f81410066015c52993411056207ca6497c7235e52fc0604141827e16940a992110186131404d8ec11d8a05020a9c5a5241904b62d2812c82834fbc0fc819d034104fe09f80c300260d647d8413f80260a5a07dc0131f55030e00c921d028218dc05d80bf027e0504b4580130116030c09f803327ee131c007912d22f60aec2a980fb24810506009808b001e09440a981412279054e061813f00664fdc009808b04a2015cb7081411e32498478b9189095e028c55293cb2752141c74c91fa8283030c135813f8186004c04584c7007e3f1c9fb82511f0e3f3c2a980fbaffa550a061c01304fa004c04584c70176030c95380be8187003c89080130116030c07d8141237a52fc09f414181f6004c0459225028245bca5f8be68283065c5c340fb8026022c07d924d247652fc1559765230104fe76d92411dee0d748bd40c38026022c12881b901f5024e446954280270564009405da80223641d94027a8c60eca012c03f1575004e00c800f0026009402e83d12242003c01382cd220d0176012800f0126017488b4093804a0064007913480bb0094009800f301e441a012c15b00260514746805d003200940308093018651b48ec40c3807e00648b093f72345024e9b593d12425009600c91db2416603c90e40138026003c1e891190032003ca3691208027030c02582e300320dd496f878502b6120c257813f2dc209ecabb8083012613bc2838141004a004cbe8818b1475024e0ad893b046214dc2f18417012504fe09f84830186056c171814502a613bc11880230a5d054e0ad939b06ea4c3c0a997d10b9e07f49bb8f0301c1054e0ad802902a6557a09fc0c302b64e6c9878145051e04fca06893a828312bc26386a1091504fe0ad930f028a4e6c2e7828f27d9030e096815b028a083c11b80c3028204fc9cd91a7241a45941ee920a827f04b410780c302820b4c11b8145007e455c8cd93f7027d05060ad930f2e59030e11b8145028204b401f91bb05023acc91f80c32a86490c40e85532502076a140c145046e46ec01f917927ee48e211bc20f028a0504096815b014a0b440708a3d22da4c3c0b0420f890605140a0812d02b6006405d823705ea009cac98825103a21b494092a128e601549798299076a0cac8e1820f04260c3c5f94237a42223c40a041db973e0c0a0a0c14502820e0c00c8a5a828300648d882372b262084967801903b6050211bd593103a4a0400c8bb1294a0ea491d41db898e564c40e803f00322a7c92b93f73096464a0a0d74924cd04b60079117007e003c0a0812d007e003c0308a53223d050600c82ae825b1a0c89940d79d1a120c282973709ba285499082f681170a0416e8237025a0d84045866d05da076c176828106c2022c06b861f028208dc15d920d0e9a5b8a176c2dd0502035c0a08237025a0d848dc91770576574c91e42dd81ae04a411b812d05da459206bc0d7046e0a04908414181ae05041bd812905b90dee11b812d06c2022c262800f050243ac89490fb140a074c9ae9127031612b42a6858101fa1e0490a428181ae16920a0c00f223d035e0a0828101ae0bb616e823706c2015c40593a923b10a0606b82dd057608dc1b0808b05020bb491e826b23710bb68d3866d140a074cb87850e85bb08dc1e841a18066015c0078813105657020a0c0d701960d8401980570116131400786c90282082495382dd102620ac4518b7700f201dc99581a11c824a3a0a0c2ed06c20dec50280d7001e05046c1911a82830d8404584c505da0dec0e9935d0316281406b80bb0576050402b93a923b90dee06b836100ae02ec26681ab02824ea48cc42ed81ae0d8402b800f017644740d581412752477a16ec81f112e0dec52540d7846e04b406b916483b7003c875914f140a11f48ba40d7825a45ac16e86c906c200cc06b82ed1e520bac4d540d78d9204b41b0914f14b22814415881f112e0eb406b81da875b1b2472b812d22d1050606f805106ea202c0a083ac846f022c2168360825b0d84007812d103a4a04ad3911d046e0d84045812d103a4a044f595a72efa46b211bc361011604b440e92812b4e4d04907412d86c2022c262812d084211ac22c81bf046d11ae2358479099b003c87c447994ce0d82235c421025a27043c485a4884304b41b080332f8e1084ada977d235510861b080332f8e022c00791392b4e20b44528937225d076e1b0808b098a003ca8881db0c4104b61b080332f8e003c235911b01160d8401997c708d61334415889708f2055c1b08a4b025a)))) (q (q (ReplayFast.packedGroup 6 0x30b208cc00500ba025c2af82d7035204c4b4c811903af3d9ca1a910a8263001430f81a900ba025c16b855f02b2075c887813103f1075e0eb815912f207e60ac85b10352017404b82d70abe5af49b384e683af017404b82d723be06a60d4805d012e157c18b800502b2075c0fc96992f8a1a8c1079459027d083e1208fc483f3075c10781a900ba025c2af80052282010427b85db08ea2254450962524a1075e178820f00ba025c2af800502b217640eb911d0336084427b82dd26ce46420ebc05d2d32075c02e80970abe2bc400284c5013607e49b5881325563db20ebc05d2d320bc400284c502b2026c0cd804103f213dca2c88a303ae58947e442f18352017404b82d7000a1b2c2f485d70d4a2f22107c159041e1c84b4e420f8352017404b855f000a131404d820f05e20174b5e809685e314ecb258f72841f05640e6c19b05e106a602e809705be040402e8097003202ec0d441ab98b2316c3398c5683531b249f182df2a7e0b5c1fc8314812f025c002946d035207340d583030d8a083cb808fc28607001404b8ad30356001404b82f502b2073400c805d01763f0c92a960b2b8e10fc1fa830f16dd083e0028ad3012d06ae02e9699012e00145698faa8353025c0d581a9041e2b4c002420f80ba5a647d841a98356073491440b9809a06a420a80b88357025c18180050406017425881ab041e172c8ed420f841e00120d5c005268220b44528937000a05640d591668607025c181805d2d32001450b8faa8607056400281ab039a01748b581511f5d0bb636697c485cb04f407b42dd9432519a0e6c1590b62001400c80bb012e0bd4574409780ba12c404b92d7222d025e905806106b6001600c80052426017416b855f02b200640028097039a0b747ba91430eb2444cb0595c70692177c16582ec85bb01740ac8019000a025c0e682dd2ee20b92178c53b0b6220a2172c4f70086066ca378fd524d254fc0eb926685bb120ca378fd4839b156cb4c8fbf0abe38ecc168f752ea63f647ee819b1865025e04b8119a8b2056204bc09702b2006402e81190abe0b5c71d982d228e452c2f485d72dcd025e0e6815912f2001400c924500ba025c01a8057027a01d4409884710224a04a029367231d073616e81cc812f0a64002801902b2017404b82e51f7e5a64746924528de44b2172c097003201742af82e51eea1d64b0596992b8e0d242eb82cb22860bb60c58ad722950b9602e8097003205640cd804309ee0b94b4c8e3b305a3f640eb8fdc85cb00640ac946f24550b7602e82d70abe00643b641cd82b2001400c805d248a25e4098912d15a258f49234097812e04660028382812f00640ac805d0abe0b5ca2c95e0800b025c1558005039a0e7c04b81590032017401c96df09220464afb926724021bdc42b4005812e0e7c1558005098e006401c87d30aa645ba0e6c159073e025c0e68057097e5cc400c916f073e025c0e682dd003248ac0ac84c70aa6098a0e6c2dd073e025c00c9143098e0aac00290f30aa600e43e94005897e015c0ac81cd26b6001408c42dd82b2025c4bc801922410a0624482590b45025e00c8fb300ba120cae3818b2d3200640ac921d2456018404b42598aa21d3c255408b81164caa0acc25905020b74172815905da486c02b805d2c5e24dc454883326820d6c89582d726d64442176c15905ba1a9430f805d096206ecb8c80b682b30b7402e8019171e0562172d7af00b90566909805d302e13dc0ac42dd80ba58bc00c8fb31f56284c7b442afa53644d214bcf8f286a46d2140c25905f20a0414b84c5013607e44519625236a5b7c7c8429785f20a0430f84c500ba157c16b8ba9138e4d9c8a74281a35e0a5c17c805d050246d42af82d727c638ec16f8ba9233a062c8e085db0a760f4c251428185020a5c8d382f900ba157c16b8ba900ae0d6a14bc28115a60be2140c2591f1909ee262809b291e27cc7c5426ba42a46941018f9684b300640a291b104b20bc4279805d2a7e582c172814515862e9a12cc5d700ba0514b4c80192362187c02e960b0596026ca0488e9286246b202ec05d0127003c819405d818612fc02e809b012509460079038849b4b440dc405d801e017481c40fb8a82513cb0b405d80320172060c00f206d017600780fb206e0174060810d0906003c11b903081f70174007903101f605140608237801e2b4c79e420f8df64d0207dc00f01f616c480940fb818202ec02e830f00ba03ec02e800f158a14ec8098587098a003c04d983303a620ac417887f11aa166c17d866f0d8a34520fec521118d0176007805d003240ea02ec00f206601840fe9013098a38ec81b81d3041e3cf41a4805d2079083e37d969c83fb003c36484af028a4a9c79e957b2066127401c962526d6228c810889705b24ee20edc8f92ff106e62eb97848357150430f84c5049a1064003884d2b05068606f81ab0ffa197a0acc0572c5e5a54248914725aa444a0a9d39511364abc41c889524fa010c27b8258828344249b59124827f44ac899937d05ae4442096c899115503ee007903081870064060c00f2075024eb12808b83f2228a012c05705ea5862009c1a32a6e1bfa007c12d00e2004c04580fb2dc2024c01980c1095e131c061800f2a22062c01280a30aa62a94b558a452796072c9018376804b003c049812d00660304009808b098e) (q (ReplayFast.packedGroup 6 0xd409e969d105a15e403a82530e8616cc15391fc84a7062c5c44151818603bc0a88019000a5af47e74151ad7a030c0778021098600147e880e326ce3e02077c1510412030c0108037000a03bc17f8fb92c16075e1659449246903be0a88021306620b42bc80ef00ae58da0a8c01903ad03be0d580c3004200140a880ef1056211ca2d916881df001407742518c7a0082063c061012f010c04b40c3818e030a120c58b16e5069e06d8a08818f003c0638005206903f630f8240818f008400780fd0692031c0d38f3d006e187cb9084c3006e003c04d8155286a2a820d3c0fd0042031c00783492af6069c1299401041f20ac44b92b7006d069e07e800f06923cf2063c00f069200dc00c8f49006a41442568603203a5dc495b820f112a227c816928124fa206c06394b50316069c482900c81fb006400780fd2075031e00c800f006a180c80e8057026e149c03d94d1053240340ec80c705d6287a107c037256e227c40d803500ae0a9cbb0807a81fb008407e8251041e1e3c01b86a70c3e130c007827104823d02138c253098600dc04d81bf02a9094e01b800f286a405a107c00f1e9600d410740fd81fa0082128d7010d46051400c800f2076010c2618037001e187c107878f01fa405c120c5f511f219fa07ec04301fa083e01b800f20a6018404bd32b0bae521a010c25304a20064010809705ae18cc138912c812f008400c8097221209048964097aa720942010c2510032083c04b91030c6656840109112812f2b4c04b420f812e0944107969d087e20ac44b8ad3006e00648a59297038e1e04b929112812f094400c809703063dd204bc251012e082497f86332b423d9c010c2cb0041025e1288037012e3d949f389f4812f094404b82af04a200dc14a89b8855f060c7bb420f84a2083c1294271806e24947b5960b05965124892420fa52e441ca9c8587006e006431b80bb04e244b416780210412074c1078f7527ce2922138c271048309048924271806e0b3c13842958a72047a138c0370d525f94468886484a7003c7f64021806e00640109103028a0abc7ba402184a612d426180370136187c354820304e23d940de980b004109c612984c3006e026c97f93e7270a453a129c0370032003c6338ff91e6a4f0c7f84251800a446a107c0370032130c0e982af006e0bd4a53405d894a18b431786512eb500de02e803706c6083a0d5c0051f59017602e80051f5a00dc9a6820e80bb00640d582512d3a20b42bc805d00ae4aaa128c1d7006e017400288c104a238eca12924884a3509491a41ef800a00648e641ab800a46ac01b97af041d00de0029223006e083c7d88183838e571a01bd21b00ba00dc10780190356060c92382512486094c24d81ef2256180c8dd94fd09de176c23942538356083c00c924700ba5b3c56e41ef838607ba128c1ab041e006426394750202151c89582632375060e02e803704a216640c1425180ba08de01b973c8307017415084bf006e083c00c926719c6072c0ec8183232506ae0d59539041d01ae04a806b02ca0d145d6420f801e083c00c906300ba08dc82286ad052a413a11bc20f001e413c107800f0032418c002905700ba090c11b94251e8d08de256864b090605141a4905d203617a4bf890650b663502107c019001e40ec06186c92e02024c02e800f284a3cf20d4c005001e40d204bd83305ea06a202ec09700b9078e129814c83af00149124097877a025a0d5c005244506a635781a8812f025c12841a9905e235441888ff098a1e3c2d981d3291638ba04bc005001e40d404b80c3801e40c4061946d0125056637786db0bc22a7204bc097001e1b24b808f3c812f025c0614131935a0bda08cc73904e1025e0398019095e003c11b8dd91bae40c40f186c905b238ec81985f5207a1aac17d83d501ce35f430e96150cc90176007902100ba131c002809723f20064b4c94750a8e3e8c88881012342098c8f941018a8e12c426395af2f8a06f4c0a8a8b0a32149cb13834a812f001400c9699179a18e48f491fb15a63e7a02ec05d001e408202ec00500ba025c8f691f90032481408091a115a6216a080c05d012e006490291ff000a47e48f698331056211c0808fa327ce035c8af945b2221040602e8097119647fa04bc0050032025c080934d1f3d040600291fb15a647a204bc01923c6476404b810115a63e62080d2ff233a2b0c8cd4097a69a025c7d08ad323d5025e04b8d83023204045698f7882334b348844101b06620bc46a888f02022b4c7b341018386141415e91e4812f010c04b86031f39025e0e9863d28fa3e6c4158831108e235ca2d8f79156a1d6c3be87d71f4d01768f0800500ba025cbd7919e812f0174a62919880bb01749f1953f000a025c7d091f70362510c8ae4097841201749f1945300621b2416f953f003212c400280bb03a6180c7d28f9f07c606c495381011f4e0f540ff835f0b8a16cc0d5405d8d92157c0028e351c6618fc8864005813601742588159000a131404b855f05ae06a408c8131222254fc71d82df27c61b247b3910f03165a7429d85b1093d04c608c81a900ba025c00284c502b2026ca2c813105ae075ca9f91e083af066c16b84b11f423e8c29d85b105be1b24427413185ae5a6471d8fa2823306a402e809705ae157c00281590412156c0989699305a075c08c81f98bae) (ReplayFast.packedGroup 6 0x47a40cc8057048a48fa02bc00521820d4c7768889009647a42419751224e011c0a291b72646132c050866d095e6044ad784d913b648542ed923d09821e3c071917500ae05ec25586530c9e0bf467a4057800a43041a98eed1112011c8208145236e120cba89127033230ba01bc0050ed63eb2015c4cb03da5504ad78b810b761dbc18696f50a425492012cfad001e19b418b960d00ce132c6a1830d0526485c2fa84831749008625797c08033132c56e400fa16a001601280372dbe001400c800f00423f3c7e0946d00490086012802b001e008401b8019000a5a6492f8a17249100ae0d4800f80560064007903b00ae00dc05d802b0125015e0158021018100ae01b802500c21aa430f84c5096a4a5c01582cf038e07ba015c0572d3200ac7cc4061806e0094b6f801900ae5a647d9405780420064915802b096a00940108037098a187c35481c7252e571c7d082cf03dd00ae0a88025806e03c402b80210172009401584b50c3e131404d86a500c2030c894406181e2008402b802b006e031c91b4057804a00dc05e806100ae00aa05ec0bd01e30094a9c80b881df0a0425540bd81720094a3a80192d3204048da91251f6e18ec01b40bb80c2015a05cc021001e40dc01284ad005600dc007864b2af6024c02bd32b08da228a015c0250032003c0159051001e00dc00c802120be12b43258f49256e5bdc44a402b804a008400c802b248a51d42a384c72d3204048968fbf237a098c91d402baa7200960108019000a003c012924120b2497c16b969923f612447e7402583520014012802b241a001416b8b8f233e09447c94025804a00ae01080052d325af491e4025804a00149b3920c804b00dc00280251f0250d48be4025800a0094015805705ae3ee202bc03728f227aa015c00523d23e7c2af94432219009601b800504e227ac4158897255a00da010c02502a200ac0128021006e0064002800f00ae416497487e12039015e01b802500ae187ca4d80b9006e00ac0128637000a003c05d90192d3a20ac44b8276817700dc012802105761f848a740b980425df4015802500ae008401b8019000a003c82090470576187ca4d900280570084b17802b15aa06ac012402b8042157cb1784b1004a015c2618587006e0064002809b017649048db861f2d3a20aca4d887f22ea14e405c40258056009401080370032157c05e81c30576571c7df8f7d0c3e558ca4d40bd805600842af804d004a00dc00c80052482075c93b402b804a130c01b8019000a003c015904120b23d0c1a4905b0d4a1e3c07e904a8057008401b8019001e0aec0158f491e6e187cabd949a804b008401b8019001e00940d482bb017a3d243118f36817b06a4015c02102b6120cb24858700464d12012c0212c5e00940f280bb0b0e07fc18b80370032001405e80ef00563f3c2eb960b1d1a2cd41308b3281df009405e80210032070cae38fb2817b00dc25880210986026c30f86a9017a030e0e193dd0a0a0b2ca6d40bd85ea0084b178037000a02f40ed91be817b00dc010962f03ca12c400289b913fe1514b16915a804b008425896388043009407787190b0e02ec0108145090607fc0f28b2c8043030c07780f1098600dc00c809b034e008452795a10c6606f401882cb058602f40e9815522f5074e01b86370bd20064155871b169a177c8b040bd806e00645be8f868043069c06180ef006e00640f2914f03a600847c389ff252e3de2010c021006a015c09e80bd2d39074e0d380f1040600820d3c0c301de03c40128021098600dc00c81d303b2069c7df8f8f0c3e4c620d3c021018603bc012854503b200dc10782f5034e4a5c13d420f83a609f20ecc4b1037a060a0e9c1d90357083cb404183acca54a4ac685271429054602b9695006d03c607795390185009607780c32a720084021803702a203bc06184c30306187c0d58025242a1a9c0e981e5229e4decb91818b11d2225494b80f11559074e0c1802501de06ac01b815101864f9c14b4025835600dc0c1861f02a203bc06184c301361aa417a81d30f1e38bc01288f711d621fca1d8545229e4f9c56341d38356060c0a880ef018600dc94b81c72b8e09aa0d5c0370306006405d81ab05ea60cc4dc883111fe267c18782408357030c0d595c7242a16cc0c1878f03a605440778587003202ec1298ab513460afc61c89ed1342103469a821517fd094e06181ab2b8e00dc26180210306187c98c82038c7a3df20d5c0ef038e030a0c1c0ef018606ac10181830032008431e8fbe840706ac07780c3004200640e395c71f6617e491941ab85f205460a880c301de18cc0d5801923c505460a880ef0186293c01881bd098600dc97692ac83df00dc2ef809b03de536a0d5c1510136030c07781bd006e130c0aa415181de030cad082cb149e00c40d5815083df13bc32388ed28fd06ae5be803682a34bfc13e40ef835603bc0108005052a094c0f78151006e001410193c3246907be01b8019000a07bc92081452dbe3f3a14ac3bd0185094e00c800523d247ec8cf81450e3e3e7a0d5c0ef018600dc00c800505ae06ac12891fb286a47c2128c037000a2e3c0f793c3237d06ae077800502a31be40d540ef818603bc16b815104a2094c18b8037003200141a48fcf04e336c46da80651f81094e00283491f3d054606180ef05ae0084002815100ae))) (q (ReplayFast.packedGroup 6 0x60d4be286a30d8a4b8c0e79215046e0c6419985b506060982199d14f15c643ea18cd12515c645ca181c1411ed6054c7be42619cba44b20a0c05b06b6050211bd241246a47a49be8fb8839f02c496a98352f8a0b0c36286a30396068c0e7982f046e0984150c0251f9d098602d8b4b00f220644368333087e086c932901123f908de8978fc122fa04f4965927f26b1073e05897c525aa60d416186c5039e08dc7b68ae31efd08de1559389169616d489b41cf839e0aac02d938912922d3c5ab8b49169601e423b85b50af222ac33a914a839f073c2da8f7715c63e220e7d5231cba5d4c5088f668347072c96a914f2d86057a0cdd43d126d057e7c9919f239a08dc8df40b18162057c35d97c482bf02c417387692eae027c43a4151833613dc97888c90af220dc02040b1855e02c42af827101620b5c2af953f26ce54e4bdb815102be0f441ac83030bb608420afc0b126ce54e4bdb827b001e4b94a378e3b076505460d48315061e0ed49728150816302c413e80390556512c13b4105991a1ec464540b185ce582c0eb40938d8a5c02006c09303ae003405882a1062e024c12182c30c6e001407cc5e91699010602082a1027a520401a400d8162024c00584892786083a005c55f0162003403280930bbe002c0f2821126ce0f42005d36701f2157c00680650842066c00540f980ca003405885df0346157c1218637042203e423988ef0bd903e610487ab305a04140ff85e9039d002e2af80b1001a01940498421027a13dc07c800b02bd068e2d885b5020a08440afc3b3305a1312082c55f08e660b421640b181620d1425889d1001a0194049810507a2057c0f24105896227440068065020a4e242104105801a0194082815f8bae0842082c4b113a250d41cf40b18962172c1a2400b82be2314464927d001620dca0b83d1006a1082006c27b171e12c405881a3016e0b2cc0e804f002658bc032809304c2105c0f2850f085a0a8408285df098214ec006426184fa019425881a3016e0b2c30f86a908c502c605880d700ca02c41ee85410c3e0bec2af82d7083206a40ca84f72d72201c44a87632e460bfcc16826081af2e3c13e40b187ba0194049809d0a8202c406b830329ca080a06bc09301ae075a0e1d62d0376001416185e9181d035e032976f049a0b2c167844f0ec64b6422e81a6816302c40328541013a024c0f294e5073d02c6b17827a80cb003c0e381c301ae019430f831906ba1a94969804f059602c218cc1c306320b2cbb743198162013c18c41c38126075a06bc0650126035c2448a1106f5035e9e1820f059e5dba032d53905ae054406b8479062e01941b040938962024c96b82708127582c16580930c3e30ecb8040938bae01cc0128a710972571c0d881c309065af402b96992c160b2c049842d0842151404e887c812701ccb5e84830126582c165861f00864c0218cc3192d4e0552287c50f035107060e095c68a1f58bc18743198d52187c2fa850f2656263445388050bea1aa4a2485d70632185a287c0012661141e6a9874b1a9113f637795da87f31b74b6242f7895a15f41fc82f68017002cb76400d801a21f20e7c1cf18a913e6168827c88c31cdc23044f3919e390a273c0a10cb10886a2d81cf0b660882002c0052b11129e00284a689bf001471044d9800a388a266c0051c3d1316002908e898700147af44bf800a3d82251c00521a9127e00290cc89230014862448b800a426a244c0051ead11f60028e1288f3001470e4473800a41f2236c00520f111ae0028df6885b001483b4421800a41a220cc00520d5105e0029070882b00146fc43e3800a433a1eec00521010f56002908c87a7001484143d1800a3d3a1dac00520fd0ece0029088875b001470543a9800a383a1cfc00520e50e0e0028e1486f700147ac4361800a43221afc0051c2d0d7600290a286b300147ad4355800a364a1a2c00521410c560028f52861f00148364303800a3d4217fc005213d0bee002909485f3001479942f5800a422a178c0051fbd0b96002907a85bf001486e42bf800a431a15ec00521c50abe00290ba852b001484e4281800a435a13ec005216109ee002909284ef00148594271800a41ba135c0052195098e00290c284c3001484c4253800a42da128c0051eb9091600290da8483001486f420f800a42fa101c005212d07be00290d083cb00147a641d9800a42f20ebc0051ea9074e00290ac8357001485541a9800a42420d3c005215d055600290a482a300148534123800a4382090c0052171043e0028f628203001485440f1800a3642071c0051c09035e0028e18818f001470d40c3800a3892060c0051c0502f615186ad066902ee00e8011021d02e606883050d22172443b4035806a0b9204dc2d12e55024e356805680c31df40304057804a51ac02b86a309b9018624e849b102a0b2c0904057b04a015c90a80610f1a001486181450e32420c0ff8005028a42542608093218a187c98c80d720e1024e3628c5280c3001402b9215218613041a980050cda42fc2fa80fd218a1b14a11812280af001486184c1095a19b43d5878f028a42542d9805703fe420c0e780e318b641c42828aec80af00140a29095095a0aec9f390711fc2066401b89a31b0100de0d98c38804b00947d68037000a43047768353028a120c44491b72ea2011c02591272082) (q (ReplayFast.packedGroup 6 0x15720b1c2d12f12281a015c78317020e3c0b181ed06ae2ae4015445380724dca1c7c45300e20c5c1c7835782c607b426785bb06ad0a0e391828288a707b4b8684cf1702114c288879b086613d42d3451183da5c34ad184cf0e05143e155890089eb148450a416382c6124c0f684cf12165f04a9e8b812e1a020c3b7852109ea28c20b1c1ed0b5a0214518816309eb115c11c44f18e161e2a26fc4cb1cfd133608782510f1e12fa1c0c5650b1a0e0446d85b6898b544496092ca896f1d6c4ee4489894a0f7c0f0801d2d5d06260ce853b09ea13c404c89dd2a222074b4481890c4a21e44918766820b04143e587bf197d118e91e9249089a4152217c77d06150e4e7038fb48723115cbc64385899602842568c070a8e608cc1286310d12168c34592c30a3200749fd437d8b5e4f3a1b9c39b00da1fca1a9c12f085e20d219bc78f0b660c7e2fa8d60862707ec73d430bac360b2cac997551042129496787610cc10be605882f885031b1426d414d8f4607ec0a6425f83160b2452a8756845b05741b94029805208fc4e983a0840b4b0411e40c7807e031a078c03f01e20814063c0c7055d0816b4d86bb024103c6078977f055d042e155939f177622da078c03f018f5cf40eb40c3965e255c3b440c1a7a25a6c155805b14fe11349cf88b726fe204c16585cf09de207ca88818b06da0304a8980c3273a52fc13840c380a61084b8183b481830a043b484a2810b020c06084c709b601c425784b1010a030c178408587220e141a98317058e031c04286df095e1bc406085e5095a12c424984c70bf6097c04186b31862301428f93651306168c3c6810b01e20c4a085cded1bba12f407e40f185a20b2439d40c7895a12bc25883530182137c6f48dbb1e26097c03882ab1e0239bc13c92c12a25021636f84af0de2020c2f2835307220e141be8071062e0b1c04240c186a6368c0388391070a0c5c16386df0de2030425785e5095a08b4085807107220e3c1c283932d364f4474a8f131d6a4e24bd98e4881875a6c26f40c1845a042c03880c30992020c1858483040a133497c80f10182031c1c1959100660aaca63899b110908161c886f10bf608b408580a500e2030c26480830142243497c89c9040a145476b43139e263becb458db28617030c0419286845b042c03883170186132404186f1072208b4b4d84df0c560c2a116c391070a01c418b8145058e042c06184c901061bc437686df071e5f0424a84af09ba17942fd967f0f4a020c618852b0fca08ec0c58b791dad042e1c7810b07220e141c9963f01060062085c071062e030c264808307220e1417880b10216137c07882c70d662832102c6df0c6e2bd41028e811dc602ac7684205870a0c5c1c784670106373c6f08d3d1be1030e038808301865c0400c82051e0e36fc6f6968b00423c92102c391062e0e3c18686e701860c5c1c786ed0f52020c1c883852c1a0b1c102822d09120c7c68c86731a2508b66508c9f0ce6329a102c08301860064b0682051bca36dc2268efe840b030cb0686f30726145c1c786ed0f520e441c28317058e020c356822d1609030e18b838f0dda1ea4041839107261334061831308c6030410286e7096e1ab42d8833718a2317433d8c5e896f0c5c1c783910626030c04186e70d5a12266af8d670cf63452231c317071e0e4418980c30dda1ea40418385028a03c437382c70d5a0aac65c8cb10cf631ea1b0c09903d30674a8888272671002e24f800b07c506e624e83610996132423181b9091207640a28277055e075c05882f1007e24dca1288a3068a225c16c84710b9e07a2244c4cb04ee132c26482af028a132c0eb827d0162113417841b98996118c24484b705e206e40904477a66a07920dcc09908c61324265803f03720f8c15f931f098906e62eb84770a7612e451488e9112a06e42b28474898b051425f44b78992132c24bc121001a0aba247cb8f05e112265c78479817e0bc223bc4cb098e094a231c4cb098e094c26585b104f50f4617d80b117ce0bc21b0c4c70b5e132c12943598d860d3a130c1bf095a060c36641779be6379c6ef826f1b1d00bea3280c90ee61fcc0bb828d005d05fe21983a4813f027c31784b705ce1dd433492d502fd073e26786a0813f0d8c04f41a3a9c61ea40a6c4331501027e058814d0c561274bd795f32cbe06bc0088a3f013e1dcc953946482bf0a9c8fd409f829a1274058965f0022033caf981af147e596c6a1934d15a25ebc17392d50c56129425b809f02be38ec3f98a8f0712098420686c50ca216e424784050836073c0d182a5092e452cbcd8fdc839f49041b091bc82bf02c4b2f8011147e0534af981af2cb638ec058965f002228fc316862b0bfe12740678d432be606bc9a68ad12f5e0b9c96a84a5096e027c3f98a8f071210340e782610d461b1432885b9091e101420d815f06b20d842098fb507670aac0b54361a42a16d430943598396068c199415f804a60bc11b815f2f36182489f4261803202c20e7c64f2f89053605884b7013e132c25581cf0dba1bbc0a6855504c10c0e4c585e712dd098605884cb2f5e597c008877307360c0c364826086070b9c96a84b70bd61992130c4cb0d761fca0e7c4b7013e02c426584ab19ca14e405892d509965ebc568934d2be6597c0c581af002200c42ac8a3f019e0bac0e5859d0b3e) (ReplayFast.packedGroup 6 0x13c7a297c12a7a253440597030cae21cc0fe41338042004c01e8fa11b6e36e412880b31f9633947ea8fc306b6054c02a83df1f0502ce25780448043013c25780bd0042360c4dd84a50a92152c672810f2f461f9caff8d8f06aa370c6cd80b3032607446cb410f807a3e62010c0bd095e004c01e8021062a3e9c7cf80a1099633942d789db1f4a1e3c7d283152f823e740f5831e80433394087875b017a004c02782a1134604cc2d781d70042195c4a681eb134e2cdcba984f70f1e0c7c7b64133817a3ed2087c2e3017a12bc08787690cd2198c35e861d0d46075c2448fb515220a847d985af0a7613043c7887f11f6228c02a932b1f55043e0278f3d017a043c35d84af00261b2415081d70142132c4ed864f036a020c2f185e10b9e3ed409981e11b3a568c5408399061904ce2d7853b10e612847d9878f1ed206dc592410f85c602f4257813305425f04009810f099a12fc2d786ab0db102f6257803d0d8a1dfc5b882f9062a0b8c55381331d0a198c0f289bb0b9e4f84150404582b21dea01ec14b19ca3ea401e824305861b147d982a30d5a2d4201ec04f1e7a075c01e98351f5100f60c08013007a01147d6825f1f1a0b3405e8790830301140c08fa90cda090c16184cb095e02844ed8fb51f5e1e3c1518b568303132c022866d095e02844ed86c9051217f47d583931f5d01166728fb2807b090c02780451f1a33940a58fa9007a3d2415282cd03023f747758867103e564a0c0c04f19ca3d2416687191532254a01ec04f1e7a00f4098c6c503f100f60a58fa903ae132c0228f8d095e06040418211007a1294317862d0ca2369c098403d859a00f45e78a99015a02f6412886d06f202f20c0c2d9029760d40eb404583ae090c25789bb09364a9c1618ce51f525ed4277854b0f12004c0278b712d6e068c1bd852502963d247a282551e9601143c78cbf0f86262a0a5c243095e26ec24d92a7058633947d4818116e20dec25780a10026132c4ed82cd308605b44a98053071e052c7ba438f859a00fc04c82a30bb64dbc6348c7111ca4b3c32786750cf25a0c25541819f520b34672818107620a841c783a6876321cc4a943a79f52339416c865b059a06042bf84ef130e4ba40298f688303132c0f083df150216ec00e842b03020e3e0c5895286f71adc3568fdc86f310fc7da41898b62062216cc2d91f510c460ce82a085b312bcbe0837b01e20be2108c04f1e7907e6257842e836b028426584aa83631e3c18f41af83c61df409840b38f12132c43180a1095e004cb5b81bf13b607f4bda404f813e3ec40278fa90166075ca9c82a10996157c9b382db24ee3dec00880cf03962b8c7b440b383ae12c4027962d1f323ea42ef926d002212c496b804f016a02cc4e582db038e06bc7c68fb91ed608447be404f836a12d40fc9629037a3e340d88f7b009e02d416592d5259a3ec40eb8f690bae528c02184710c3a2254273927d28b63eba0fcc2d91f3106d618882d9077a3e8c0da84b125ae3d9c1bc8fa5121a07e21bcc04326623e720e1c6b509c906d60eb84b1036a28dc0e18fac86231b4416cc2d9013e3ec216cc2d9255a227440285df03ae027c18b84cb048617a416182cf06221e1c7da86b5054627ecb64861b09f61d6c43087ad1ab90c467d6809f1f62075c16785df255a5a9c44e85ab26ae3ed400c86bf1f650b66b538fb283fb14944c041c39ef6054c7b440f7895e0a0206bc2a70556466a051c27701ee60d426f80d7013e028c8198039053209dca64881d104249f42bc807900aa001c267893501aa1a5c0e5954f22cd03de04f903301ae028c07b9389033a4fb42e7868d223103de8ed8277306a028c060809f04ee60d44af88d281af004c8d440c1854e0aac8f340a384ee137c7d5402badc2021425784c70d920b6433194d30cca4f2425483790ef207f407740138056004c05882f10146051425780f104ed028e015831104f9004e060802b0026035c178401381820c4401584910146004c1e984f9032e1cec248401381460c4401580c1092252fc009841705e213dc02180f711ba4cd207bc02b00260bc418884f8818300ac060801305e252fc0518145071e0b4406d889f104e354423b40db8bae4adc99981e4802712c400940c1818200ac1ee40c18056036cb1782f101820b4405181970e75030601580db2c5e0bc40f680c1093d036e051802b038611b427b8043032a036c1d382f1272a2b8c44d81cb107206ec98180f6874f00ac0e180a3071f4e7423641c3871e0e9c051819500e60c4401582ab2d360bc425881c2874f00ac138438f80560e3c0a281e4871f028c2a0819509ee010c2eb84750942225444d927d10724abc1d343118056123c0158e3b017d028e18880a3095a21421abd39f093d0c46015800e814700ac007802b0a8e028c17894fd096a06f42c095a119ce0fdcb8940a38a8e00ac256838f304a028c609834b037e11640ec83110bdd0d2e25684c70a8e149428f834b0af5028e015835709f260941c780a3262a12b405285470412253c4b482e9037e29bc12193d5128214941f583fd07ee014c4ba895912aa25741d895f9081e1f444c9438f895a56bc1c784c7095a151c26185a30a0255021c7c4ad071d130e25695af098e151c077838f8a3229ba1abc02b262a04820f6c1450985078e2818085095a131c2a384ab03c6))))) (q (q (q (ReplayFast.packedGroup 6 0x184168812080c30b2c17d84912b4213e4178404584fa015c02280b105e212b4078404581620bc402b800b00c212b403582cd06be0e0c022815480d7015c005806101620bc4586956880c3000c1e8820280af051413d800b8016015c20b8061000600e4035846d178e0abcb9e839e80d7105c030800300cb4c7c1cf4061873e120c20b811b085a019423680b105e2018423989df1b061082032cc49082e156c172806505e200fc99840578016046c21684ad00ae120c1a497012d1a135c23986a30d920b9425c878f08da03f41cf40578006002c23584150312002c1cf80bf05e20b5c00288bb061d002e02b81d7001611e42568483142a5a34b8083492c160b5c1a085e900d62a12005c1d72eee015c0eb8003027a156c15780bf05e20b5c03281ab2022002a0ebc05703ae000c042811b03d2078c17881eb08fa1244131805f256e2a4c1e941eb827a02149658813108e225c95b824509b2516c02f82f483c704f40cc94b303c507a600182af03d20bc40cc94b3093e026c10741e98086156c032849f2e7a12420ebc0570236156c62481d703cb0bc415780650241075e0cc951110424b3cba481992a22207493e8c4909060914a2d84dd05ea1c6436640578ab62f1c0eb81e5090607a40398057057d07a60f2848309ba046c12980b105e20664a88881d24fa0794241806102362f1ca2d81e91b060f520f4c6a301620bc4a88882310b2209446b848303b208242d9843f0f1e089c3ec81370e5e14d429b84e30a2e0e5c4ec87a71a69079605882f10332000ca59813d03c7131410741d7978e02c417886c92e02058ca5980028237004c13d811b05e25a6408d801b000609dc1788bd50162048401c92b7113e206c558827c8237046c00184ad0c95069e9f78120823701cc00d81a70886046c0cc94b3124e4fb40f784ef0bae15ac24f411b80e612b41cf80f1082e046c05f41a780e6006cc128547095a5d7c45188130a1a148428c851f06da062c9f681a7073e016c4a28278834f4fb409e94b300fa13145668611041e1b0c6004193a42a07bc15e8a11034d018625686c500c213520b1c6c92e02006c13580b105e20f8c25681f9061607bc4d18d8682371b24284410d903e225c1f895ef0b9e13bc9c594e12635006e009802b055e000c00d82f10162019424584a328ea127ca26846c803700ac0078013055e000c2a3810d02c6046c00d8491089a127a00dc4c70a8e291407b8277089a006c0f1411b817e1b2400182af0a8e131c52284ad26925d7c18581e31146046c49b81ee82c712b410189372ebe228a086c2af0006053ca1a969b041d040630f81628057000c0c982f10056040408692b7029e227c13188270026532417d410d80560abc354819305e20b4430f80031aa220942d5864707521744157819305e2000c01582d10d522bcc0c982f10056000c6a8881d055e187c0eb80990a7a21ec16886a9104a0eb443681e9104215e44028033140e1d8c3b2810d087210f40f5867d063a0794440891d0e6218620f5c2d1271907a6177829b065d075e157819302020bc4001802b05a2187c3548d51104a0eb42d58647104215e447f886d0066281c3af8765115e23d449981d705e60bbc086803315e60c740f4410d8202043413d41e9887a200c0f2c13b2c75075e354861f06621a04197410d8026094a080c003055e064c178802b01325bb4b71402b80060abc0c982f1024200ac13b805b126e0d6c9b588a3030209c41a288970f6a09ea015c1210056028c129402b8006064c17882af0202000c0c982f1055e0434009805b006624dc451881f112e532407183d126de0d6c2378471035200ac20c4101806612bc226893704c6228c3648897254e12749b784710202173c94241a3816204820c9c2af0162003409041898d9218fa0c0c033298e0674c1e402b89de173c015410f8bbe08d2001c10f0422000c54f415983c228720a9c3911461022e22e978c807b14ec260861f013200fc99c96ed091a209c44a80ad0c8611d2010c38b2ae2279a001c03d0042210c7d84001897a4cc400080030115052e2658a968267132c243410f80423ec207dc75507b502ce04e80fa809f241c24a8908807b013c79e8021029e3ec2010c1d7306a00847c6804f1e7a04cc7da803d1f5e339405982a10a763ea40ce85b3087e043caa192c713be208c7b48f7b10b256fc98740b399ca3ecc01e8faf02663ed43c780211f1a16cc7d4804f1e7a369c6d181d7099602cc25789df1ef60f3c7b48199006d04ce0278f3d19ca04cc09882a0826700847c6803d1f5e33947d984c1009e3cf404c813305961dfc954861d03d104ce01e8faf0f5600847c6804f1e7a36946d08ce51f6618dc4fb81891f5502ce25781d701661d4405ec62f036902ce01e81d70996068a01ec03d1f32013c79e80211f1a339417180b30d8a1dfc33185cf26920c449f640b380423e340eb8ce5017a0a840ce80b2817b339405084c70a8e29140f140b385c63ed401080b31f523e340eb8ce5054216d409993c1017904ce0108f8d19ca3ecca88881d1046228442c89430396028c36989b6817b00847c684af036a19a429c84b681673394150983500423e3417c8355033a04349f68927273a173c277802b03c90086009802102663dc40db803d1f4236dc6dc82510142132c0598fcb017a12bc67289db245a) (ReplayFast.packedGroup 6 0x2712031c005060a1b0c34d4061829e475202bc14f238501165808afd06522be2021d7df000900f60ef8004807746bc00dc4e12025003e002812f112605f400281b32d8100360078013001a0b240a78005006602b441092cf099e0c4c14495550026465c9ca895308de11c488091a109de173c15b822c801f00140048013099e161c019855b0a8e006c256803100165ab4c1280ef029e475428c800f06da24dc0c593988063006c0028009095a139c31684cf0d42151c5228085035d002e0058031000a51ac0018039095a151c00991b1234e404c8d786a9020100c62a3811f05d900ae002946b0005003e00991c28017002c007801b800a13442a38a45010a0e12007d1ad000a134497c8083000a1344a6680d11daa2992005c00b244100360a791ca8017004c8d5400981420016005800f003618dc00282f1017e002c007801b001a18dc004802b0906156c36692150bae1d8c3588506801b0014178800900560514168800d008a5cac0ce82fe801b0014178804505790016004802b000a157c00696992b8e582c15e82bf05be062c16581c280370024007802b003600c4178401b8012003c0158483000a056c005801b007612bc01e82cb04fa1b2484396a9012a21c402b976d2716205415a8069007e173cb09875b0e26010c2f586ef2b8a14cc2778574807b09f4004800f0056120c002815b0092002c364809526a621c4bb682b524ea01a401e8043800a01240a28009010a067416480e3034100f601f8005015a2084967846f09de045413f88e304c900ee05f849080370024007802b003600f401f80cb0012003c0158145001609ec004819d015a2094411886d10b200ec21f81d880770764004819d005601cc00280e90d6e3bac4a1862705520cc414e811d028620ec1d480cc80370024007802b028a0b3407081210012550c41092cf007e032c18b8005001e00ac0ad8049001609dc23895ef0b9e174c277893b10be074c1da85f5097a064caa18821259e57bc41192af103a22840ce857113be018a007cce5024200ec02182f10036011435885d700121d8c01f800f05f6067427c94370c99003e02286b10bae00243b1803f000a004c0a28263000614ec2d792b70ada227427785ab2e06003c32640458d62175c004876313e100ee02182f10036339400580090246485401d82d11002000c0a295dd05fd010e672800b03b20484002804d00121d8c2eb86b10062000c95b889d0b56193416595b680373394002855f08f1002e00d80030016024c01ec03105e20514004848b033a069a018c1c10009006e005801b03460bc200dc00b001201cc015803902421afc257862b0efe222c954400b800a002c2af814f05e1002e00582f112320012007c2d105a60d72005c4f9153d0026007800525d2003c018800b0012011405f400b807a0abc00282bb0a0a12b400d804309220694576800a808700142828043034a0482021c009007a006c0218045018e127a022c1d10009010e20e80048037001428284ad098e006cb5a92f90092056c24197370fd209fc4be8b58807b002400282bb09922f1c24582f5017e124497c86bf0246277c12382448063003c0188a9f001100c631b8009000a0aec28282d12b16071412480bf242a0f4c17d82630b66063c58c400b83fe0f4c17d8263088e4852004c005259a0bc2002c009001e0014009800b083200c40019395113e206c00d8043273a0bc45ea82fb1562080a018c00b000a004c02284188017002c0189701000500c6002807300364e240188ce508d900c69c4800500e6006c06d889f104e53241788bd500ca105a005c0050016000c0098271271209ea005c00b04e202c401e400b800a004c01886cb0d7e018420c846d082e0b94005800d01360bc2018c03100c30014022d699007900ee2eb812280630014009841908da11ccb4c82f1017e00c2005c18b033a571c178400580c200ec00282f104a6002c001814509064a24138804500c2002c0018145000a0bc401e95dd083100f69ce82f0801700ec030800505e2339405f939d08da002c1cf400580c200ec002842d272a22742d580b1048a175c258890d03e60902002c271008612c40588005028a120caab803c800b13dc021846f11364abc00184b1016213244868add0d8601ac09185af12b6062cc2882c30bd2001464e82ab092101ae27b88e703b100f627b946f05fe3054245403b8012003c0158253007600f4172846d09820514006861f08320d84178403d8056051401e849705e100f627b819f008a00f46278294808b313c245403b84a609c40158483028a02c4178803b09ee0112030c009001d015e0dc84d6808b14ec27984192a9606e42d795d505fd00c6055841680175a2c20b40098012002c05886c905e200fc01892a7021a058c4518057000624dc1574031978e002e00497770012156c05f81e48013002c022806100620bec20b8491008601ac17892ff037a18cc001835d0bbe17a416192b7054e5234127889f181e002407693b680d7011401884910016018405284a68063002c02280312d360184245835703d900c602282f10242002c0228061095a003413d8a4f25fe06f4319803100060abc264890d25f2135c00285e905860aac3518c9d08e222742d596330eb615fc2928cad0f860762030c2cb00c201ac17895a109160b3c94b81a880d7)) (q (ReplayFast.packedGroup 6 0xadca9a83bb147e00740088519022a5d3c5dc875b2fe25dca088c00509960a2418980832aaa02cc2a38a4507421b2cc1286c3015b0d2c0048005095a132c2a380ef304a148428c974f06da0bdc05640b3800a1b0c0d281490006068400281a503221d8c26580b30626555436180830d4602fc0a4800302223734802900d278624dc2fa861f1ffe228c99382b111d60bac0a1961d2dad044600181110a3a4072088c7630221064600286c30d9602fc0a48003201e419c82d951b20a502ce00286c30d96069405f814900062ca40d481910166403c833809d0a8a5392059c0050976069405f8149000609bc806901d016641620d4c0050d8602fc0a480032012417c82a809d0a8253948264191a00a405c82590510322187c260932f118a611c82941a7a05240b4817826f204906960cf863705b600140b586c30d96020c93b8011147e0cfc0048005099602fc25892770022350c07d82d70abe0a240a4953900fa031420696b1034a14c420d843b08090696002893909fa4bdc31a81b4833f0064002415f947e0d3c540806d1ae10476be180048223093400140e7864a0012062c38b283502fe08e8005017e5adc9b3815f018a039c0d140bf800a03140af9367017e039c08887a7033e134c04284cb01c6036c14481490006068c5e78d810c3a1d2474f875b0c6a1b8c1d087db029e1a8cbf895df256d068e00281490006053c0d0d059286a412a0cfc00509960a242fe92f90326053c59c41438686050a0c9c14f20b506262f48c9482fb102c002415fa6ce057a0b5c0050996033c5408011067249da0b1c0050292000c0a785d7049a2c547fc415f823a039c06281410ec6055600281490006053c0914143800a132c144833f26762adc51f4141800a0524001814f027f414ca1a906682730f1c1e48530825f086c5884123849a40ea090cbd3304e2d52073c6c301cd0476002811d010a132c07180bf05121b2c09181210219048e22d8a94823b001426581f7025e20d45408753060a0474bfa40e7800a132c26d8495017e0a24182869d00c62a042fd81f71ab5031600280bf09960a2406286c3060a5e045408495024207dc09140c5800a002405f80db0996052400180e702da12b4a9c96ad001e15345e782bb25f20e9430e86a30202031402d925724a2470c08dc5b3279d0406832925923ae52cc8a440e781b6040491140c58236039c062904e81cf04e449b80e711461e3c40f889711fa417209cc84120c5046e8e191d513c64742080c101023a046c090c00509961b2c26d84950926021407180bf051249b41829565003a0e8422884610eee0d3208ec00500121b2c04284cb01c607dc0978173112620d4540817d07da004423083aa8237001408086cb010a132c07180db017e0a2476c810d8742114439b93928203001408e811b0202036c05f84cb021a001426582890292000c09086c3060a55d2091c69d275e018a090d4c9103a22843d3811f246216d45e2878f245d047e0ee9266823b001404280db017e132c14481e1127a3b640a3410d83ee043208dc0db235d04461a98004821b2a04182835282034d9c06d903881e32b6c82f40e3800a01b40f880ce805b00b46f140bd800a12bc2ab80bc804f13040138a628183413402d80c081b760d400240c1a09a417c9b59028817f0014265830103ea2a02056c3ff0799024e009807d056607242f48b1b16f6024c04dc5d72f1d024e002801300fa0acc0e484cf0126026c14486cb0bfa100c3008b1c8137004cc14809b0006120c589409b80e6026c1618b0881271afc3cc85e9002601f415981c9080626cc306407d802612c41de809f01b601f4484969917aa000c16185e901822d345bd85e916962d342da982880fb00140498149000660b400984cf062e027c06d83bd003202ac0c582db24ee0044afd81cb01c602b42a080b1017e04f49ac884924fa15e4462807d27d6585c153805b23e9038e001914f15c643f487b9425220503061558a5101370aac15380c128ae4422049c09f01b6026cb4c800305da0ef400980730586024c2f4982901ae2d32049c073077a17a404982ab054e143c060943523dd024e00283bd096254f4be282c3010655540098b4b01e2038c51f801100de024c93b83a108020fec1fa873716aa0f342b28527168d03c600284cf03f6109c59382131689038e18683890526059c57c821b168a1fbc0b5409b800a027c06d83bd2aaa133c00995472b8e004400195fb2586350c3f981cb151e0e240b397c50d4617a4071809b05562be458482171695038ec14833305562d3206dc4b101b6192c00140db8026036c8df912f249604f495b889f103601f496582a7246a0b5c8f840db800a12c400980db05ae04cc07185d7286a057c45b40e38e3a472a06dc05b0026488c066d2b72d2a227c8db96f1224d031e0028149018e47e48f881db23f5031e0019225284a485a055c005096202aa05fc5d7256e227444a889b0b5649f495795f10222001c8a5911526d644da058c6a315c604fc8a340ad815a02c48ac9161286a457a058c13d22de40448bf9183027213dc16e40ada1e6439c87893c321d902aeaa3869f016d01ae03580048143176c1538c0e8137000c11b8319028245ec571912c81270e340b38a3280d70c141ac40698bea015a032c00505120c1493686c300c60d3c008801f101e) (q (ReplayFast.packedGroup 6 0x60f40354069800a02fc0a48003231a047c69b806a80cb02fc032917f066e4652032c0050292000c035881d114224dc90d404f800a132c144800d0156036c027831700e205240018019006602b403280690d96029c4108579013a0c04086838b00da049c067812b029e00140e581490006006401980a71046216440e88a1001a5dc436587ab09960a2405f80ab0bfa0294914845b13f2149405881c901d208c4162835107d20fec2008121016613cc2d8870104462e2c0b48b7e81672e5493040b1963204bc57b406981b602b4032800d015602c403480050292000c00c951127da266c90d4069a4ce01a492840b1800a052400180190066029c41192af014a02fc0d181410b6a611c5d740ad81b6018c8d7409d800a132c00c814900064b0c0af80552a19019600c80bf15dd013e00298350032053c76c400d800a132c18b80710032013c71d800d148a151c0a78f2700d23c12006c005001a133c00c80bf0292000c71d98232aaa0c4c14483a100ca015c0a7917f1886492cadc892727da4b948f984ef0b9e02c48994065b04638ec00c814f235e001400c80bf029e310c0278149000600cca5980a7124e4fb441084ef0af209e414c80690b9e451c1168a42801b001402784cf003202fc0a480031c761b2caaa831305120e8404e805b029e0034a5980ad2326451c0c793a9124e4fb490284ef0b9e019411640ad800a00240a480030032133c03484ad0a8e5d7c07788a31b1101a60028149000600640a78033017e310cb68400d800a05240018019029e133c18995550d9638ec351804f017e47548eb800d097a509449b806905964684453806511fe20140a183470c2a0bac1b78686813b018c90d406bab6a0062032c005099e0c4c1584063829e0062027c005060a133c00c80bf02920214361804f2aaa0c4c1449781029604b43ce849900ca11a4249849507b6547c2d18063059617ec22a86db00d62b245558139080e13bc0c589868033001404e9835003240e2055c6c3035100660028019016649b200cc005306a00140558019013a132c1448149000637a48318deb20ba5554189904f0742016c01c89371146225c0568ff726d611c4237902b0b9e13bc058c2b1045902b6002814900060274831904f126e22a440d803900b6132c1448de91bd60c4caaa83a10026406c05f900b027a4b9403d905705325ab405696b68157006404e809f0156004c91440ab800a027c2af8019013a02fc0a480032a7201f492e9141231a4b948e840198156027c00280ab05ae157c04e814900060c5c00c86a302d6072c05c80b10166001416b8a3f05d654e406340b9800a02fc0a480032326457c9be917e8167004448840aba06640ec04e80ab095e40e2055c17d000a132c14485fd207a002400285f50b0e027426587ab0f1e1aac4ed8d7d0d9240e204ec09d171e0014055809d01662ca417580c101721b2c0098149000604fc95b889d112a23fc088904d2ff2417a055c005013a030405c86cb0c6e02cc18b80710026132c1448149000628fc00e801100da05540558133068249dc09181470562069c0788bed0476062c0df819102ee1d8c2d78162815700142658a810d96027406080b3062e01c400982890292117c11581470156048a099c09d068e0b2c5c78155013a08ec0c58a39000a0524001809d018202e405980130d4606440bb876309ca04ca0bbc09d0166068a0aac00509962a0404e8013018202cc05c86cb062e01c41448149045202aca61812382ee37ba060c00509962a1a05cc0052f82001404e80b3062e01c426582890292000c25880b9028e377ca1a8dee8173001404e845f096202cc0098149000603041a883c9272602e2060c00509620274c2184cb2b9e40d431b80b3071a0a2418b80710716004c0a4800305961f5408680c103165fc456b813e81731e9c307813e81671194002409d800a132c14481a501660214091875b013a0c1424c81a9062602e4234845500d60f243e0903c813b00140aa81230eb602cc042809d034a18dc26582890292000cbf885e90bfa4be406095550626136c52383a108c204fc35887631ade412c2fa905882ab00140d280b300ca132c0a492f90006068400280bf0166132c0a4806525f2048c3ad81a500061d8c09f845b05aa1fd4757837f09d5048e05981a5024601940aa4133849a417a032c00524da01b41828499010a132c14481a902660c4c234849505620192091c005016602140d2863709960a240a48123060a1264936801d0022052ca8f81a9026604b41658313017211a43ce849508aa018c03585fb079204e436d84ef09fa1e2c3fe87c10316064c520902e825b00142658305150206a409985a1092a04b2091c005034a05240918002825b04b4002415f800a132c05f815e825b0c1434e409d800a02cc2c381a9034a02fc0a48003013a4014a1a900c813b00142a2809d016605240d285870352000c81d861f098204b20d4c00509960a2405f830524da2a040368698816700140d2814900061b0c05981a92076187c08896e28353001436186cb034a052409f8002816700140d280b30d86417c0a48003286a4132088c005017e05240018111200a09bc80641119b0a5c8c82840b38012001405984ad0d861b2c04186a3034a18dc26582890292000cc1284e72aaa0c4c2a38a450c3a03bc1d08111067a) (ReplayFast.packedGroup 6 0x3c8a7409783ca0d8c08f404f83c205b40fb400d80fa05ac0028169001e07c4c1186a3095a151c0da861d0026058c01c803103d64adc2eb889d113616ac41c8645083e5a42002c155001a01f406d8005049e0a2402781c30f0e0222027c005049e013c144800d00b601f403880f903a607b404b9749054622540e5812324fa0a54a8781a681f30014127804f0512036c129878704c1013e002804f049d0226086943503dd013e006807d009e01f403980db00e252cc0fc81bd095a04c40f3829727de06bc6328052809f016c07781c327d65134409810d108e225ca2d82bf054e068a002c7ab001a161c03e80db00e2001402780ef0386076c2d984ad00ca022467282bf112a49f4a2d8c650345022606081b10219013ea59817c800b003403e8071009e034467280f90386074c0f6824b2e920e2c44f8827144a0014044833a809f12ec02d80db020a04cc175817f0f1e1aac027932a820b05fc00681110246072c0d4854503364e9207ed59b2cc204ca06bc27b1569003625d805b0b0e036c07e80d727d6204445095e5001a4be402d93eb1026211ca2d84b12c5a04140ac8719289a06920acc09f0151041603981490962243435d824f0bd216cc5de8b4b0bae02c2006c4b100b601f40748073001a08acb1681ed054a24340a4825112ae5a8207ec05b00fa03f4bd7809704c2094a04bc1ed012e071207ec1df01f3080c06880db00e2026415b40d7896201ccb16813f01ae052402b85db19ca03e203ec0fd02b203f403e938902c501f62ad80e9273a515c07781e10087010c03e40fd89ee00e4039801301fa05a402d939d08de047c44f881b00f2582416940fd84ca089c07e81f1032a113c4ad845d049d03f61328227096214ec27b80db00b612ec229810512b63974127858f0b1a0a2456e890d15c606ac35180fd034909969ce811082b34e5444d92af25e205f2082c1950351040e204840706ea0062056c0db015604bc1638249053a0e741c480ad02060992066c10512dd00f62e38b82801b0034066403b801a00f2017c00d0075002e006800a800b05640024009801a0014004802e81f7002407d414d829a0012169c00d0ac50b261c28004858f00343f98004836b06d40024261801a09820a9c15300090b16be080048587139c00241cf8012073c00242c1801a118a12cc00904b104660068118852f003414b42bf801a13fa105c20b00090af60048c06857300345d142b794ca001215ac009001a15ba158c00913b50abe27d800485531dcc00242a792a20012152c00d0e2d0a8e3878004851f0034147422f801a08ba150c00d0851006e006801a853b00345474295801a24c2149c00d10950a265b8800484fb00344ec4161801a058213dc00d14bd09de00485b884eb1f540024271884e0012137c0090b7d09ae004843084cb00242de4263801a0ae2043c08700090226006808884bf003417e425b87be001212ac5150009094ec21800484a30034c17424f801a48520b6c16d0009093694f8004849728c40024127824e0012124cd4300090916aaa800484835814002417382e6001211fd3ff000908ee1258004846f509c0024235860e0012115c00d2e1d04d609a800484534d1c0024227946e0012111d53d0009087e47d8004842300242a1420f94aa0012101d4cd00090346068800481a7034c00241ff912600120fed2c3000907d60fa800483f7003492340d581aa00120fcc00d1d0d07de006917680df01bc002406d80da00120f9c4d1000907c6006917283df003482241ed801a48fa0f5c00d247107a6006921083cf00348dd41e5801a490a0f1c00d2479078600691b883bf003490641dd801a397a0edc00d1bb507660068ef483af003477741d3801a3bb20e2c00d2481070e00690408383003489341bd801a46da07fc00901fd06e6006912c835f00348de41ab801a45e20d4c00d22c9069e0069174834b00348bd41a3801a400a0d0c309000903260648004832700342334191801a483a0bfc00d242505f600691a682ef003488b416b801a48d20b4c00d246d058e00691b482bf00348924155801a482a0a7c00d0581052e00682c680cf019c0024149801a0b0a0a3c00d23d9050e00691ea828300348f7413f801a466a099ca810009033e0678004825f28fc002412d83ee0012094c1fb0009048e0f080048243079c002411f801a410a088c00d20610436006904681e300347f740ef801a405206dc4cb000902a600686cc814f00340198299055646f48da893700b6228c454881f1036029c054807703160b2c09b96ea81af003456c91bc818f0b2cb2c40c1800a5cec12d85fc817f2bac49b40b9993232bc2c68c9c8163003428740ad800a003413a9411047e1fca055c005001a0dca04ec00500de0a1c51f4099801a3b1a035c00d07120e542334069801a48548299259141644da032c009000a26240bf8a8080c7003410f921480c300149718a3e80af003406b401985d200360028019062e01c400684cb01824a9c14481291db25df45329223223e13dc5468005001a006409484cb254e02fc8b6404f8bea2882006c00d0032036c02784ad2f02018c02b806100ca053c8e84065800a052400180bf229e006404c854529ca46ba031c009000a132c14480bf009e12b4bc085fd02925ab400689db01b60064001806300d2019492b9193031e)))) (q (q (ReplayFast.packedGroup 6 0xbc2f48039055601f40e395470022005c09782eb010a047435192e301322c245a5832f042e01fa04cc9bf0c3a17347418ade808700dc00e83bd123217a402180990962036c0338047019e0924aa380b500e2453204cc0050556018603e826c806f0ef40a280050962067c0428013003a036c2f482ab00fa00dc0e3814d04c20194095872d1daa01362eb80b8806f089c25880db1396004412480fb025e0bac0a2807d000a0aac2f48039033e1a8c00e802f0bae11c46348c9d113a02bc2d5886d181e58cc196875b0ad210dc20391dd06ca26ba00ec037037608a40e5822722da272c0238919223e00745719222806f12c401b801d032900de8d78919223e0ef48f0922300860734914401d800a0ef425880db023a071c03e82ab2a8e0044067803701ae0b1c0548261003a297201bc11d038e551c0088061025e005c1de85e9010a12c4157868b057a173456f872d1e3e052c75b402f805e0b2c258927725b202dc023804d000a00dc16781bb038e441c8cc91dd28ae476a01bc02f059649dc0238005009a12c405b92d923c2447c0dd81c7235e488c0218151245100be0d581a902c2026401b9223010a3b640d280ab047a20849678579005e0b2c9c4911f06ea486c01f82792bfa11c2055c1a902c2026401b9223010a3b6405581530fe102ae0d48161013200dc91180851db2036c16580ab273a447c0ab81b72f1a5bac04e8a24806f05840d480991db2021401b802f04a604ac1304037895a05840d4809903563b6404281af245206c4918803713be057c8b641b18352058401f8099035e48a438c979722da313488f41af82c202140d480991db20694123911f2966486a01bc161035202640d59231245e12b406d9229056216cc4ef878f22da00dc15d8199223d06ae0b081a9013202140ec81aa813302141688099035700140d241a9a07240cc0b08dd71bb2030c0d241a7818640ca0d2c0db00ce05c40b5804b02ce033a0cdc0db00ce05c40b5804b058e0a1c03d419582d6088a095c0db0406034415b412585160f240a44071871604ac092826f00e2095c15a41918f1e17d40d887d11afd060e07180d107410606b4d87fa82ff2fbc5f5832917c905c606d806703f905b60338049019e07f40b3c07b09da000a0a5c5db017101ce0398166829301cc0a5407d80e60522001c07d000501ee03d800280e301c40014095812a000a0b5c4830005056e0ad800282cb05940014145828a000a023c0470005012602480028097012c001406780ce000a0b4c7ab0605058e3d581d482bf07cc632415987660012085c10b00090556160802480bb125402e414d895a060a05fc04f017d051e0c68220827f1314002413ba71a001209acbe7000904c69bf800482332bcc00241119402001206fd6870009003606f800c8017002c1584105898e053207cd39f000903deb4a800481bb4b2c00240c3a63e001205ec04f2895029ea4a80048143013c94c403d8caa00f204bc7dd13ad024626380f6811f01b4148408d889a0012045ca7f0009022626385a280fb019c047407b80ce0242038c0670119017e2638a44809f0aac00240298782064a00ec1c70f022a2a007c293057206640e0400d803a0374154400b84b20532002c00b12320012005c00b022100160028176801700140bb800b0026064400681df0016003c67280db0512093c00984af00ca0df40bf401b82ae06dcbc683770226179c1f98980801f003400581570036003c0ef401b824608ca007c1e90a76055c06d8071001e062c0cb88b52a520774225824f02a609d42d781a500de187c353878f043d003eba4889b255e611c045824e801b4ba4005c01b0016003c0b1400b8036156c002805b02fa00a40d4818f2b6a270c49393ed103a208438288a10af209e4aca800b02760032014c2bb00370554052801b02aa016c0028073005201f414c807b2a22249c9f6881d10421c144cd8605114215e423f93512b2900a60aa805b007201cc02781f9275204fc1718029018606bc053944a80530dd417184af00e209140e796e1011257fc08c8927120613bc014404fa99220842bc8279033a12bc06d805f0502093a00dc01b0e7a07b200dc04f03ce025c00d8920812f175c0f340898316083c147404f8302532441085792b2a04ec13c8299033a4fb42e7892709de208c95792cf103a228402d89c300e25d24302932b009e02c40f281d908fe07ec2b8822d026a143411a890f049d01f617088b70596173c3b480392896071203dc28f017a01c40e982510d1a25ec74c405faa2220842bc959510464abc06585710276013ea88881d11424fb4493805b0ba618144cd89b508fd003e002815f057607c4ada8821259e4adc0e881ea801b22fc4a2400ba4fa1c1425d8d8502e211ec2e087450e49001603e8005001a002c07481e3002606f4a5980430385002e002807d001e0644018800a801f0014006800f095a016c039813d29660634027805f006207bcb168149028e17a40e380a080bf0014006805b027a52cc0278637095a0b0c30e98230d46036c2a38a45296601c402f82c90111017e256803901f1013e2568039023e58b4117807b1026027c44b92b703c9003e038804f2966003c0eb81f7023e025c02f811d0c6e1c64054400f895a00e4c11800f05861a8c0d1861d006206ac07cc9bf05965b92027c04f0026) (q (ReplayFast.packedGroup 6 0x1402e80bf006200ac1de805316f602c2065c02b000a01749669797017f032c05f40d7a61a3fdc0c6900a817f00c48328199031e452415d919480bb017401880bf01ae034c00b906481af00ac01c9511104215e4050802b0062039489940d380625da40668017209d0336018802b007202f400b9062817f01749669797005600c4832925900c603e202ec05d259a020c05f80cb8056030cb4d9052817f5e5c02e4083800a00aa02ec02b000a00ac9f7805d00c304f406f405d8056014c02bc0c31fe1014e018802b077a0aac2f48060807b05ac1264031817e12cc0ca86c500621ca43938399071a027c06580bf0d76022c0c989a51e1a023479840318062027c06580bf0d761a8c25980d309361b140ca82b1007a062c2bb808b00a600140709511104a208443692cf00ba01f402b8335086e03345da405d817e034c2a4854b010601743f5405381a602fc25981950a92152c041805d000a1fac01e80bf0d8a1aec04f80cb0062034c25981950aee062ca888821259e014c06b83f500fa126c15882ab019a270489180e5827a04fa06bc9d51709014e1658761170900f62598195017e034c2a685390936027c06586a30116035c02980052a222074410927d0af20374493813d01d603848a7816f039600f206bc4b3032a00142598195017e1aec01880d309361b1415885490a96020c02e878913822b7c3f5857f22461b6c03e82ab02c603340b487c30bce324a069c0bf0106017425981b4819712cc0658194818b214c0628003012a012c41e40cb8072001405f86bb09661b1405580cb0062414482980db0562046c82640cb815602fc36286bb017a419c21f80cb03a23fe2065c0ab027a02fc35d8def0d8a419c06d8083096600c402e905f179e051c80640c18556182205fc4b3058902e603e8ae0815f0a1c0a4407780de019ca81885507760522038c4ad014a01c401b819480e3022c8d6406981963a4a004c0db025e033c023954724ee0024038825502f60aa201ec04f022228d4175805501a9007e25680170116036cbb48223058a023c00f8137024e06542908527007202bc01e854d0552015403b8813102e207c42c8068807b12b4162857b036a15f4345803d07fe04bc200950280d30014045802f2b26404c81b85970396089407b9064803f036c2569769058a023c1118017011602149cd802b017e007c277851900d202bc4d2827d04e201341c6802f02be55a41008448803f02fc25682c501164e6c042801f01ca14c405c82c32d6a144c318848481730e2c28b84e9017102fe00b802b095a0b14111808b2736036cbb4808f0d46149428f801f07160e1c05780b90a9a00bc10081330b2e0bac08890368173034c2be81b3018902be2a38088811f019434482c280d300e4237889f104e206c0508068809b09c40c9401f895a0b14bb480d1002e022c04280db032a039400e801f049204bc067808f03260a8411b853108760f84386804d009e0332026c101245a013c026401f895a065400e80e52ed2034404280db0022007c0368235074204cc09480af0a6209fc76f83e0815f145c27483f92d9615f2047c08501b60924b5880ce805309c4014408b828a006c045836301b6006c256801301160a240328ce504120014055804f27a202bc03e8b57011e477c3c791e4815f013c06d84ad00260a240328253015e02dc5a58b570f621edc5aa8b530cb6195c3de40b7803a0f041e489a4815f0a24009922d018206fc07d408f80260304900408b8412001400d82530d46005c055802f14962094410886d0af2013c057401b8036051405b8013011e01f400e80fb002e062c05f89272a2213bc41081390af2008c04589d324964e74899408f803605140278005016e036c05c8017017e4f449f695110b9e20842bc808b01ba28d49258f0523e604dc02a808f019e45fc0e589648173006c0a28209017205140278b4b003602dc06b924b005e0b8206bc567005e55a200dc1450026339404f801b01ae062c07d80c102aa497a060c145009e2d2c06d84af00260a240328b5719ca030416282230b1a16445a48b270a3e04840ac85170c9e13a40da40fb803a0f1c87240d78036051404f80bf2a2220842bc808b242d006e0a2809f017e12bc06d8013051201949ce80fb124e544406b84ef104248b42bc801b011644c207dc145095e0b1404f80bf009e03ec02a88850262173c277856716762d2c32d807d003a0eeca8140fb832e33940a2825b22ce02348b740d7828a001404f80bf273a4f4402780db27da54442e78821133615e451a8055019e096c0e5896722b2253487640b18bd201f40588b4c817f08240558144816f18dc1048145016e02e600b80aa816f0514b4d8004811f036c12d8123282204cc0478238815f0cbc51a82eb00aa04ba055c037000a404c0558039015e00bc5be9038815f02ac356866d0182036c14480fd207a40cc05f872f206e17d4027878f032232d469d83c1003902ae81d80ab206a3764042812a815740ec6ec80d104060214a61808504960e2c0688153144a08fc7f6844f2001028e1f28254806f004c01b90128087001421288210af2010a04cc08b014501fe00280e12ad204d48df84f721f9010eb4d808b238500de0098005084a20842bc808b2351007604e8148802f010c00b8047038e551a00bc3bd000a010c01b801d0962) (ReplayFast.packedGroup 6 0x3e00f800f001a009c12f808b005616d401880db0f5605ac0118010801f007c045800d004e00ac017803104be1d6c009800f02d64a22009c5b5001a00bc0ce803701b6019c06781cb095e05ac02692892b5e004c0a140378bb62c540268176805700ac0be4031804e022c00680050056007c0138005001a097c2da807d05562d2a013c00d013e00ba00ac0db00ce0924067816b02e212bcad780c50499004e29d8027037220a40a04011887e2e4a007c01f01161d6c06d8005021a03bc0e18067009a16d4067800f01e2072c0139527023e00ec0d1400d8f56020c006801100260fdc00a4013810a036c22b8012802b00443d5800d002a055c02681b706ee179c07d803080230054bc6800d8106003425780110cb60b12008c0110f560034257800b017d00463d5800d095e002c00a804d000a020c06d802900a60fdc060400d80220054026808301b61eac006802907ee014c00287ab0062002c269808e8063013c304400d80ca004400a80830f56005c006809708022694292852b0225003600a8011002e019404180db006e14942958031001a01b2018c0110f5600540268017006e02fc00584d30a4a019429581130316020c07580308017036c00540658022020c3d5827f07de0ff401bc0db0f561f0420984d30015004600880b10105004600f80150106036c3d5807100a600dc032800d00fe049c29480bf09ba1c2c20083fd0cb6265408b8011055101fe03f84dc80db01b408a407f802a036c026800500e21eac029803700ca00340418b91087e404c05f801f0d461d6c385840107fa196c4ca8b132abe310c087817480cb005404180bf142a10041fe80890a36148c08940378f56036c0388053002a01340418065000a00dc5c840658e4e021406d800d00ca03f425780d1019a502c3d280190462146c26e8971076e1a4c11d81fc80e30054041808501b61eac03f8729012e01c4006806501fa12bc06880cd28161e9400c86eb06ea557c1fa87c10d2614d4103813280e301fc39480150106021406d87ab00e20fd4138806b07de502c05d85350b42033a038c0150f5601fc038824109ba020c04b80db04ce040c04385a10a6a04242964087810e0a84099409781b6035c065407f81061f141fb89a480db014400c404d82d6029a011c04d00520f0c04a4015803e008c00a808b01b61eac036807f00ca03f406687a50dd624e404b87c109a6247a04bc0db04fa01341e1974080ff01b400a808b01b61eac209804d00520f0c304804f00e705ac04a406d802a022c06d87ab00a602fc00f809700fe1eac06d808b00a61c9c0118015010602c4042806501fa12bc06880cd0032060c1d081c900da01cc09780cf04d209741354097803e01fc3938023010602c4045808501b61eac159809701fa03340c1409781b6022c3d58053002a02fa03fc7ab01b6022c0298015017e0efc39a83c9070e1eac06d808b00a61c9c0118015010602c404280650f4a12bc37480190bca0694a08812f003e001405880f7087e01fc05540738f56101c34780b680a70f140264023803e005404180b10116036c3d5805303fe0acc4ce8b19009a0f143674015803e020c058808b0f560fdc200801503fe0acc5888b190f7e1f445928b2100e2025a00ac01f01060fac20083f70162022c06d87ab019603cc24984af01a600540028023053e183c15984f101c606140fa8073011f013c4b64073813a0f241eb4023803e1eac06d80cb092612bc0698015110e134c4d28023024e0f2c0394023962614bc01180a8802b021406d806702e205ac067824902ce005405481870f72214c047809481e7007c06d82110f56020c1fb80cb058a196c27889a48027004c39480f281ef036c3d58b93017e2e6c07e86930f8e2e5a079c24b01f903ae00280eb006f10fc01b40eb97361f1c5c940d7803e0ff42008245010a1ca40388747020a1e2c068879f0e2a1c4c1d0801902260f1c2b040d3803e1b5c370878a819b10d40d08132819759544b98132817f02fc5ce8b9b0f622e4a05fc0bf17be1f2c5e240bf8f661efc5e140b7964a2c443d98b2281630b9c00b40a9803e062c07940a782b60124001408f813a021439383c9003a06940a7408381062db40478b5b0f7e2d8a047c08316da022c06d87ab009a0f145b487b716c5020e06d87ab0106002e00580648107020c5b384d316b9020e00f84af01062d6c3e787c916d2025c5b540838116098c5b487cd16c5002e06d800b0f3e0b1413b86930b3e04ca038c0db095e3394005405d813e005a029c01f0026082a018cb97035a1f2c5df402b81c2404a00fc02b000a023c0298031005e00ac04180a9010601c40418031011600bcac988250b56235c00f805d0eb6207425691af0c3e5c8c6c0914e80bb00c4aa991af00ba014c01887d72451007e0418031005e022c047801f00a600ac05391d5015310fc08c40a7810600c4017959310424b3c95b802a811f1adc02940838062005c015802f003e020c0668b29014d020e018801720650176018801f00a61eac0549822803f00c400b82530056020c018802f095a07cc02987ab011e007c05b80191679014e018801700a600c404591af0056001404580ab283a1092029c02b000a02c402e80a500a6034a02ec0b1019600c402e80bf0e32035a05fc0cb0056001406f80c32d3604f47f840b18056))) (q (ReplayFast.packedGroup 6 0x4600e8007009a013c00d82eb00221b1400286a31232280c009803b10d1007600d82eb000e013400886bf0d8a1a8c00e802f0221007648c804d0072007200dc001000e013400886bf0d8a001400d80df003e00e406e80171026204440f88a10166531c00ed063017a413a00dc01b0002086c003804d16e60074595401b826e001c21b873700360dc41e6401b8e6e0eec003804d0002086c07480288023001c026800500360ca4193843700221cdc3fc815d000203a401b803d04322c0c01f8be1080205fa01fc3bb008a2bea01ec037000e057402680e900822ff41dd804517f100de0008007009a03a410d8041077600a65e0804516fd006e003801102ba0004580821b177d0046003804d000a10dc54a808501b600041048037003600a402187f7024a00440a4807d00de0e6c142891b01ce161c01f803d0636014c023821b042a33ac2008c36808f00040238bfb04322f8a029c5230a565db4044404781fe10045f7403d8002345410c821b007900fe1218001087210f407483270642014c10c821b00ae00fc02380ff17d100fe1908243000210e421e80e907fa01641b3803f01fe2fc202cc00b10de24bc356879480af308c07f8bf680a7002c68c8cc71a260ff433983e71a01010e003801b005200dc026800501d21f740218053064e0c8402b8d17198e01141fe8d0080af001c02680e90002086c2008ccf17d201140838cc080a7001c074804d00860004029821b0802015c18d8d1f17ea01140838d0280af03a467d8bef008a041c66a40539ac63454022831b1a460ff467540438002010c1fe804700a6086468a831b19d5014e60f831b1831011e00083270642305c10c8cc6808700040218321007e011468b8219184100fe01f80008087000402180451a460864612404380860002022c00b02f2090c03e4043988a08646b1403f9a02086460d4029815e013200dc037000e01340028437152a021400080430fee006c21980410432086c0148047019200fc02240478002084c21b83d8807f03fc146940a805310dc320401b8002001c0268005086e00fc10c8991080200a4191801a8087001c0268005000210dc0214037800e01340028037015e10dc3fc80010087010410d84dd0a560112020cb4b06522efa01fc03f06520c8463a403f9a2a0c74650403d983e03fc5fa403782e2007401b403ba59e00ec95b904e807715e401c80a0806f10dc0b889170009006e18d832718f5001e01d801f000e0a2400d800500ba000401e803700c2415a01ec01f2d360604072913a8077001c1448001003600141049389009e00dc013969b226500de00d80070512017402b8ff6803700041048067003600dc0048016806f001c01b84af007500de00580310036036c03380cf049205c40038001041210dc0b584dd018a008401b85230a52106c3f487e3018e00645b18b6116da2d7c1c08b6a806f05c406d816b000208240338249019e006c26e80c501c60214018802102ca108c41e8188804305ac26e817100e620f41e480210a6d00c600f808502d6069436b86e50a16020200dc007003e002c0338173012205ac04984810335001e00f800b010a000410480070036019c0188df3006a00540b981a5012500d600f800b20b63feca37922c8037002c003801b00ba3fea00dc001000e00d400b801f0016006a01ac00b003e027c00dd38920b5001e0058001049e10e421e8209007e006c9168037033a550c4108579106e00f400a80070016028489b401580ce05cc00a400789ee04f400380350646520201ec00b0002093c00d922d006e550c41192af10424b3c41b881d24fa06740528439087a018c01e8007256e4522003c00b049e550c41088370af2067401f80f509ee220c09e94b3008200d4106800701b21c1c03a8369053621bc7858440807b007c005922d010a0824033817303922c2c00c803d137a39e40d2403d8016021472881a4806f007c0058085227e3c6c92794b300ce00940d2816b02e6499494480928037000400d8c4f0016448a00dc00b003e489a000c01f0036000402e9012800300040be80e11002173c021803d01f200dc8e2404381c225aa01ec00b01f2010c8e386b9233900de005817d01c2564c4108579104a2014019976f009e04ec06e86ad00d255a403c8411075e01642228891117a0a0cb3940018016021406d817d00ce05c4067803701c20004257816b2512093402386c51d3a059c0b6804b220a0ab48d2403b8d8a00f2000c16b003e00dc0be80e101b6019c0678171010a000474b91cb02ce05b40258c4722010006005801f006e05f407080db00ce033c0b880850076014c02581670e561b5c37187271d3a3a2c74785e5000232f435f8e9a80a7007c04280db233e39f40b68c4721ed00ee01b817d01c2177c01d4047803e00948e6403b803e46ac441808501b63a0c0b690f8806f404c018c4b1008e02c405a402b8016019c0048091236500a601489fd065217da014cc6b18c20c846314027840a09e2009c02f065d00461ca83870291003e01780f8801b0f140c9400b801a00bc2578195000a1eac006802f095e002c007808b01b600440148053018100463d5800d005e12bc00580bf001f1eac00783890876022c035800d005e12bc00589a4801f007c006802f095e036c10887ab0596003c00889a9058900463b48077058d) (q (ReplayFast.packedGroup 5 0x1b52004c01f1ba1000e1448001800a022c000800300ca00ac00b4003800a001c000808b02d6013400184af2b5e002401a40038002005c0144001800a0034000802d00aa4e740234001801a022c037800100ae0384019803880030014052808b02d6008c0009289002a000c03c4001803200bc0004003800a05ac00680a5004a000c6278036801b00140264003800a000c024802500de0b340098137012a0a6400e806f001a564a012c005004a0162009c06f059a022c0098033855a014a009c0272b2606744cc80448007003c0088005003a009c045806f00fe01ec00180330026015414c8137059a0674021886b0089009e0e58010803b0bac007401b800e01aa008c0070039003e0028170800f019c002c005000e5a6c0038637002e069c003400da576010a003c081001a003c144804f002200fc03080ab00b64e24098888500a213bc2e780068023003c144808b001a001400d803b0022010200dc04f01160234085802700b1004600d938900790036007807d000a0aac144808101160044038800d03260f0c1dc8b5307462be45a080690dfa244c34a836906d604f407695b90155020604f800e8047036c011407f810a059a016c0850349007e00f802c8017002c00f809280f3002c9164025803e009203bc085084501d604284ec80e7007c04d407181b609c2037c00b049d01b606d812680d7036c124406980165722032c00b203d00060008b5a80c700046954061803e002c82d40598016007c93240578016007c8e74055803e002c78d405380164412028c00b1ff5011e0058e50808b000410e404380020caa020c00b238d00fe0059052807b002c89b403b8016007c92740398016469201bc00b222900ce0058e9c803b036c0674013801637ca007c013011602940074013802e07bc827804f116e00bc00580010072419402d804f014202f440c881120c621b44508914801f007c00080db009e004c0028033001e492c11e93d127120674412882123e644cc09f886d0af204dc03c8055005e0cac17580d50396259455f4013a02604d48e14011800202e2003c2e306ea0144042950314e61da405640018016001c0088919207a001c0008011003a004c0268033006e531c41085790142006e005804d0066531c4118859104215e440e927d06ea01440428f0d24b2006c171922d0146026201bc01f0016001c026803300260044931924f021602f4932401d800e00040088919003a00a6005903c803b002c00e819d2b72479200ec00b003e093c02689cf23f9006e00f800b249e16c427984ef125209cc8c140138016001c0088919009a004c06190528027002c008969b049d) (ReplayFast.packedGroup 3 0xe000c0058001002226640024007801e001c004400380060034039400b8116000c00698288003550c00040098012002c66f4011833a0002002c027000a0112007c00d0006017400c4005826e0012004c00d000617a2002c00d000a0024010400d801a0014018400b800a05aa004c009025a0042004c01b000a003c008800302d601340a284dd0062002c0624007800600ba000c007000a000c00081730012012c024800a80130014000816b001e0014008807f142a017a000c05d000a01340028011001e006c0008003011600240b5803109ba00842f497f100da059403a806300ee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38662 : (runProg 6 (evenMask 217) (s38662,get4 s38662 0) p38662).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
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
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3938 := (m.poolC true [41] [4, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 19] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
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
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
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
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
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
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5882 := (m.poolC false [6] [24, 58] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5902 := (m.poolC false [20] [24, 58] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 20] [58] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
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
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 20] [58] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6147 := (m.poolC false [6, 45] [58] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [58] 0 0 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6229 := (m.poolC false [9, 63] [24] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6287 := (m.poolC false [12, 54] [58] 0 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 20] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [24] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6403 := (m.poolC false [20, 23] [58] 0 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6413 := (m.poolC false [20, 34] [24] 0 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6445 := (m.poolC false [20, 63] [24] 0 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6683 := (m.poolC false [46, 54] [58] 0 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6705 := (m.poolC false [53, 63] [24] 0 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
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
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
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
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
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
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h34 h36 h38 h52 h72 h85 h94 h98 h99 h104 h108 h112
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s38662 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3322,(R (R Z6919 u21 21) u85 85),(R u1 Z3 1)⟩,⟨Z773,Z4310,Z7559,Z773⟩,⟨(R u94 Z1546 94),Z5051,(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u52 Z2648 52),Z6109,(R u52 Z2648 52),(R u52 Z2648 52)⟩⟩,⟨⟨Z175,Z3579,(R (R Z7055 u21 21) u85 85),Z175⟩,⟨(R u27 Z951 27),(R Z4554 u36 36),(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R Z1791 u33 33),Z5346,(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨Z2828,(R (R Z6298 u21 21) u85 85),Z2828,Z2828⟩⟩,⟨⟨Z488,Z3830,Z7199,Z488⟩,⟨Z1182,(R (R Z4747 u8 8) u72 72),Z1182,Z1182⟩,⟨Z2150,(R Z5514 u112 112),Z2150,Z2150⟩,⟨(R u57 Z2952 57),(R Z6590 u99 99),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z665,Z4052,(R Z7368 u99 99),Z665⟩,⟨(R u27 Z1372 27),(R (R Z4833 u8 8) u72 72),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R Z2379 u112 112),Z5874,(R Z2379 u112 112),(R Z2379 u112 112)⟩,⟨(R u94 Z3200 94),Z6773,(R u94 Z3200 94),(R u94 Z3200 94)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3375,(R (R Z6946 u21 21) u85 85),(R u65 Z27 65)⟩,⟨Z800,Z4368,(R (R Z7618 u21 21) u85 85),Z800⟩,⟨(R u27 Z1572 27),Z5112,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u37 Z2706 37),Z6158,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3642,(R (R Z7082 u21 21) u85 85),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1001,Z4608,Z1001,Z1001⟩,⟨(R u101 Z1898 101),(R Z5399 u112 112),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2858,(R (R Z6350 u21 21) u85 85),Z2858,Z2858⟩⟩,⟨⟨(R u27 Z531 27),Z3868,(R (R Z7225 u21 21) u85 85),(R u27 Z531 27)⟩,⟨Z1210,(R (R Z4765 u8 8) u72 72),Z1210,Z1210⟩,⟨(R u108 Z2258 108),(R Z5632 u112 112),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6683,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z698,Z4102,Z7408,Z698⟩,⟨(R u91 Z1393 91),(R (R (R (R Z4861 u8 8) u36 36) u72 72) u112 112),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2427,(R (R Z5977 u21 21) u85 85),Z2427,Z2427⟩,⟨Z3258,Z6801,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3437,Z6976,(R u1 Z43 1)⟩,⟨(R u65 Z866 65),(R Z4444 u112 112),Z7676,(R u65 Z866 65)⟩,⟨(R Z1627 u30 30),Z5183,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨Z2768,(R Z6199 u99 99),Z2768,Z2768⟩⟩,⟨⟨(R Z322 u8 8),Z3719,Z7112,(R Z322 u8 8)⟩,⟨(R Z1037 u116 116),(R Z4654 u112 112),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u37 Z1972 37),Z5418,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2894,(R (R Z6401 u21 21) u85 85),Z2894,Z2894⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z3978 u8 8) u72 72),Z7284,(R Z588 u44 44)⟩,⟨Z1240,(R (R Z4786 u8 8) u72 72),Z1240,Z1240⟩,⟨(R u37 Z2285 37),(R (R Z5768 u36 36) u112 112),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z3112 57),(R Z6722 u99 99),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u94 Z714 94),(R Z4150 u36 36),(R Z7456 u99 99),(R u94 Z714 94)⟩,⟨(R u91 Z1425 91),(R (R (R Z4886 u8 8) u72 72) u112 112),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u57 Z2493 57),Z6026,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3275,(R Z6850 u99 99),Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3512,Z7030,(R u1 Z101 1)⟩,⟨Z922,Z4506,Z7840,Z922⟩,⟨Z1650,Z5313,Z1650,Z1650⟩,⟨Z2800,(R Z6257 u99 99),Z2800,Z2800⟩⟩,⟨⟨(R u65 Z441 65),Z3762,Z7171,(R u65 Z441 65)⟩,⟨(R u94 Z1138 94),Z4702,(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨(R u57 Z2067 57),(R Z5474 u112 112),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2935 121),(R (R Z6445 u21 21) u85 85),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u108 Z609 108),(R (R (R Z4010 u8 8) u36 36) u72 72),Z7318,(R u108 Z609 108)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z4805 u8 8) u72 72),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2336,(R Z5846 u112 112),Z2336,Z2336⟩,⟨Z3170,Z6746,Z3170,Z3170⟩⟩,⟨⟨Z752,Z4210,(R (R Z7498 u21 21) u85 85),Z752⟩,⟨(R u94 Z1529 94),Z4905,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2574,Z6078,Z2574,Z2574⟩,⟨Z3294,Z6889,Z3294,Z3294⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3331,Z6927,(R u1 Z10 1)⟩,⟨Z777,(R Z4332 u36 36),Z7566,Z777⟩,⟨(R u94 Z1550 94),Z5074,(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R u52 Z2654 52),Z6114,(R u52 Z2654 52),(R u52 Z2654 52)⟩⟩,⟨⟨Z182,Z3596,Z7063,Z182⟩,⟨(R u91 Z970 91),(R Z4566 u36 36),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 Z1881 37),Z5370,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2834,(R Z6313 u99 99),Z2834,Z2834⟩⟩,⟨⟨Z498,Z3839,Z7203,Z498⟩,⟨Z1194,(R (R Z4752 u8 8) u72 72),Z1194,Z1194⟩,⟨Z2162,(R Z5545 u36 36),Z2162,Z2162⟩,⟨(R u57 Z2956 57),(R Z6598 u99 99),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z670,Z4068,Z7386,Z670⟩,⟨(R u91 Z1380 91),(R (R Z4840 u8 8) u72 72),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2383,(R Z5918 u99 99),Z2383,Z2383⟩,⟨(R u94 Z3204 94),Z6778,(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3382,Z6954,(R u65 Z31 65)⟩,⟨Z804,Z4390,(R (R Z7624 u21 21) u85 85),Z804⟩,⟨(R u91 Z1586 91),(R (R Z5150 u36 36) u112 112),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2722 u21 21),Z6168,(R Z2722 u21 21),(R Z2722 u21 21)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3651,Z7090,(R (R Z270 u8 8) u38 38)⟩,⟨(R u52 Z1007 52),Z4620,(R u52 Z1007 52),(R u52 Z1007 52)⟩,⟨(R u101 Z1903 101),Z5403,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2863,(R Z6365 u99 99),Z2863,Z2863⟩⟩,⟨⟨(R u91 Z548 91),Z3876,Z7233,(R u91 Z548 91)⟩,⟨Z1219,(R (R Z4769 u8 8) u72 72),Z1219,Z1219⟩,⟨(R u108 Z2265 108),Z5642,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6705,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z702,Z4114,(R (R (R Z7414 u21 21) u85 85) u99 99),Z702⟩,⟨(R u27 Z1397 27),(R (R (R Z4866 u8 8) u36 36) u72 72),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2432 u112 112),Z5982,(R Z2432 u112 112),(R Z2432 u112 112)⟩,⟨Z3263,(R (R Z6806 u21 21) u85 85),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3445,Z6981,(R u65 Z63 65)⟩,⟨Z896,Z4456,(R Z7782 u99 99),Z896⟩,⟨(R u94 Z1634 94),Z5191,(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨(R Z2777 u38 38),Z6224,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z343,Z3745,(R Z7139 u99 99),Z343⟩,⟨(R Z1041 u116 116),(R Z4662 u112 112),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u104 (R u101 Z1987 101) 104),Z5425,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨(R u104 Z2901 104),(R (R (R Z6413 u21 21) u85 85) u99 99),(R u104 Z2901 104),(R u104 Z2901 104)⟩⟩,⟨⟨Z593,(R (R Z3985 u8 8) u72 72),Z7291,Z593⟩,⟨Z1249,(R (R Z4791 u8 8) u72 72),Z1249,Z1249⟩,⟨(R u101 Z2307 101),(R Z5775 u36 36),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z3136 121),Z6729,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z719,Z4160,Z7474,Z719⟩,⟨(R u91 Z1429 91),(R (R Z4890 u8 8) u72 72),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u121 Z2525 121),Z6036,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3279,(R Z6855 u99 99),Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3547,Z7037,(R u65 Z116 65)⟩,⟨Z926,Z4520,Z7848,Z926⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5321,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2804,Z6272,Z2804,Z2804⟩⟩,⟨⟨Z459,Z3810,(R (R Z7175 u21 21) u85 85),Z459⟩,⟨(R Z1144 u85 85),Z4716,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u121 Z2102 121),(R Z5489 u112 112),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2939 121),(R Z6459 u99 99),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z618,(R (R (R Z4022 u8 8) u72 72) u112 112),(R (R Z7326 u21 21) u85 85),Z618⟩,⟨(R Z1329 u30 30),(R (R Z4810 u8 8) u72 72),(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨Z2345,(R Z5850 u112 112),Z2345,Z2345⟩,⟨(R Z3181 u30 30),(R (R Z6751 u21 21) u85 85),(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩,⟨⟨Z757,(R Z4226 u112 112),Z7506,Z757⟩,⟨(R u94 Z1534 94),Z4952,(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨(R (R Z2590 u98 98) u116 116),Z6090,(R (R Z2590 u98 98) u116 116),(R (R Z2590 u98 98) u116 116)⟩,⟨Z3301,Z6902,Z3301,Z3301⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3351,Z6932,(R u65 Z19 65)⟩,⟨Z784,Z4346,(R (R Z7575 u21 21) u85 85),Z784⟩,⟨(R u27 Z1558 27),Z5083,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u52 Z2662 52),(R (R Z6120 u21 21) u85 85),(R u52 Z2662 52),(R u52 Z2662 52)⟩⟩,⟨⟨(R Z190 u72 72),Z3616,Z7068,(R Z190 u72 72)⟩,⟨(R u91 Z979 91),(R Z4584 u36 36),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1890 101),(R Z5377 u36 36),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2840,Z6332,Z2840,Z2840⟩⟩,⟨⟨Z507,Z3858,Z7212,Z507⟩,⟨(R Z1198 u85 85),(R (R Z4757 u8 8) u72 72),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R Z2193 u44 44),(R Z5550 u36 36),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2976 121),Z6656,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z675,Z4080,Z7391,Z675⟩,⟨(R u91 Z1384 91),(R (R (R Z4849 u8 8) u36 36) u72 72),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2392,Z5958,Z2392,Z2392⟩,⟨Z3233,(R Z6784 u99 99),Z3233,Z3233⟩⟩⟩,⟨⟨⟨Z35,Z3388,(R (R Z6959 u21 21) u85 85),Z35⟩,⟨(R Z824 u72 72),Z4406,(R (R Z7631 u21 21) u85 85),(R Z824 u72 72)⟩,⟨(R u91 Z1596 91),(R Z5165 u112 112),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u101 Z2738 101),Z6176,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R Z294 u72 72),Z3666,(R (R Z7095 u21 21) u85 85),(R Z294 u72 72)⟩,⟨Z1016,Z4630,Z1016,Z1016⟩,⟨(R u104 (R u101 Z1935 101) 104),Z5408,(R u104 (R u101 Z1935 101) 104),(R u104 (R u101 Z1935 101) 104)⟩,⟨(R u52 Z2870 52),Z6382,(R u52 Z2870 52),(R u52 Z2870 52)⟩⟩,⟨⟨(R u91 Z557 91),Z3882,(R Z7260 u99 99),(R u91 Z557 91)⟩,⟨(R Z1225 u8 8),(R (R (R Z4777 u8 8) u72 72) u112 112),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R (R u108 Z2272 108) u112 112),(R Z5735 u112 112),(R (R u108 Z2272 108) u112 112),(R (R u108 Z2272 108) u112 112)⟩,⟨(R Z3075 u44 44),Z6712,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z706,Z4126,(R (R Z7421 u21 21) u85 85),Z706⟩,⟨(R u27 Z1401 27),(R (R Z4874 u8 8) u72 72),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2439,Z6005,Z2439,Z2439⟩,⟨Z3267,(R (R Z6815 u21 21) u85 85),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3463,(R Z7007 u99 99),(R u65 Z69 65)⟩,⟨Z907,Z4468,(R Z7788 u99 99),Z907⟩,⟨Z1641,Z5231,Z1641,Z1641⟩,⟨Z2781,Z6232,Z2781,Z2781⟩⟩,⟨⟨(R Z349 u72 72),Z3750,(R Z7144 u99 99),(R Z349 u72 72)⟩,⟨Z1111,(R Z4670 u112 112),Z1111,Z1111⟩,⟨(R u101 Z2000 101),Z5434,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u57 Z2917 57),(R (R Z6426 u21 21) u85 85),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u108 Z600 108),(R (R Z3992 u8 8) u72 72),Z7301,(R u108 Z600 108)⟩,⟨(R Z1253 u72 72),(R (R Z4795 u8 8) u72 72),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u101 Z2316 101),(R Z5783 u36 36),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z3143 121),Z6733,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z729,Z4170,Z7480,Z729⟩,⟨(R (R Z1469 u21 21) u30 30),(R (R Z4895 u8 8) u72 72),(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,⟨(R u52 Z2542 52),Z6044,(R u52 Z2542 52),(R u52 Z2542 52)⟩,⟨Z3283,Z6873,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3564,Z7041,(R Z139 u99 99)⟩,⟨Z931,Z4530,Z931,Z931⟩,⟨(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),Z5326,(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38)⟩,⟨Z2810,Z6284,Z2810,Z2810⟩⟩,⟨⟨Z475,Z3816,Z7185,Z475⟩,⟨Z1156,Z4728,Z1156,Z1156⟩,⟨(R u34 Z2122 34),Z5494,(R u34 Z2122 34),(R u34 Z2122 34)⟩,⟨(R u121 Z2943 121),Z6482,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z642,(R (R Z4034 u8 8) u72 72),(R (R Z7331 u21 21) u85 85),Z642⟩,⟨(R u94 Z1345 94),(R (R (R Z4816 u8 8) u36 36) u72 72),(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨(R Z2353 u38 38),Z5854,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u94 Z3188 94),Z6759,(R u94 Z3188 94),(R u94 Z3188 94)⟩⟩,⟨⟨Z761,Z4254,(R Z7533 u99 99),Z761⟩,⟨(R u94 Z1538 94),Z4966,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨Z2594,Z6098,Z2594,Z2594⟩,⟨(R Z3311 u112 112),(R Z6908 u99 99),(R Z3311 u112 112),(R Z3311 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3357,Z6940,(R u65 Z23 65)⟩,⟨Z793,Z4354,(R (R (R Z7600 u21 21) u85 85) u99 99),Z793⟩,⟨(R u27 Z1565 27),Z5098,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u52 (R Z2672 u36 36) 52),Z6145,(R u52 (R Z2672 u36 36) 52),(R u52 (R Z2672 u36 36) 52)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3635,Z7077,(R u37 (R u1 Z201 1) 37)⟩,⟨Z989,(R Z4596 u112 112),Z989,Z989⟩,⟨(R u101 Z1894 101),Z5391,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2854,Z6341,Z2854,Z2854⟩⟩,⟨⟨Z511,Z3862,(R (R (R Z7218 u21 21) u85 85) u99 99),Z511⟩,⟨Z1202,(R (R (R Z4761 u8 8) u72 72) u112 112),Z1202,Z1202⟩,⟨(R u108 Z2251 108),(R Z5571 u112 112),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z2980 121),Z6668,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z682,Z4090,(R (R Z7398 u21 21) u85 85),Z682⟩,⟨(R u91 Z1389 91),(R (R Z4856 u8 8) u72 72),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2404,Z5965,Z2404,Z2404⟩,⟨Z3245,(R (R Z6793 u21 21) u85 85),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3417,(R (R Z6968 u21 21) u85 85),(R u34 (R u1 Z39 1) 34)⟩,⟨(R (R Z828 u72 72) u112 112),(R Z4430 u36 36),(R Z7657 u99 99),(R (R Z828 u72 72) u112 112)⟩,⟨Z1614,(R Z5177 u112 112),Z1614,Z1614⟩,⟨Z2758,(R (R Z6182 u21 21) u85 85),Z2758,Z2758⟩⟩,⟨⟨Z298,Z3710,(R (R Z7104 u21 21) u85 85),Z298⟩,⟨Z1027,Z4644,Z1027,Z1027⟩,⟨Z1958,Z5414,Z1958,Z1958⟩,⟨Z2887,Z6394,Z2887,Z2887⟩⟩,⟨⟨Z567,Z3891,Z7278,Z567⟩,⟨Z1231,(R (R Z4782 u8 8) u72 72),Z1231,Z1231⟩,⟨Z2276,Z5741,Z2276,Z2276⟩,⟨(R Z3100 u116 116),Z6716,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z710,Z4140,Z7429,Z710⟩,⟨(R u91 Z1421 91),(R (R Z4881 u8 8) u72 72),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R (R Z2457 u40 40) u44 44),Z6012,(R (R Z2457 u40 40) u44 44),(R (R Z2457 u40 40) u44 44)⟩,⟨Z3271,Z6823,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3472,Z7025,(R u1 Z90 1)⟩,⟨Z911,Z4480,(R Z7795 u99 99),Z911⟩,⟨(R u94 Z1646 94),(R Z5294 u112 112),(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨Z2792,(R (R Z6241 u21 21) u85 85),Z2792,Z2792⟩⟩,⟨⟨(R u1 Z408 1),Z3757,Z7162,(R u1 Z408 1)⟩,⟨Z1134,Z4680,Z1134,Z1134⟩,⟨(R u104 (R Z2060 u72 72) 104),(R Z5457 u112 112),(R u104 (R Z2060 u72 72) 104),(R u104 (R Z2060 u72 72) 104)⟩,⟨(R u121 Z2931 121),(R (R Z6440 u21 21) u85 85),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z605,(R (R Z4002 u8 8) u72 72),(R Z7311 u99 99),Z605⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z4801 u8 8) u72 72),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2325,(R Z5840 u112 112),Z2325,Z2325⟩,⟨Z3155,(R Z6739 u99 99),Z3155,Z3155⟩⟩,⟨⟨Z739,Z4186,(R (R Z7489 u21 21) u85 85),Z739⟩,⟨(R u94 Z1483 94),(R (R Z4900 u8 8) u72 72),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u52 Z2554 52),(R (R Z6052 u21 21) u85 85),(R u52 Z2554 52),(R u52 Z2554 52)⟩,⟨Z3289,Z6881,Z3289,Z3289⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3572,Z7050,(R (R Z164 u8 8) u36 36)⟩,⟨Z935,Z4544,Z935,Z935⟩,⟨(R (R Z1786 u33 33) u36 36),Z5335,(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨Z2823,Z6292,Z2823,Z2823⟩⟩,⟨⟨Z482,Z3821,(R (R Z7189 u21 21) u85 85),Z482⟩,⟨Z1168,(R (R Z4735 u8 8) u72 72),Z1168,Z1168⟩,⟨(R u34 Z2137 34),Z5502,(R u34 Z2137 34),(R u34 Z2137 34)⟩,⟨(R u57 Z2947 57),(R Z6577 u99 99),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z647,(R (R Z4042 u8 8) u72 72),Z7340,Z647⟩,⟨Z1353,(R (R Z4823 u8 8) u72 72),Z1353,Z1353⟩,⟨Z2374,Z5862,Z2374,Z2374⟩,⟨Z3195,Z6765,Z3195,Z3195⟩⟩,⟨⟨Z768,(R Z4286 u112 112),Z7554,Z768⟩,⟨(R u94 Z1542 94),(R Z4984 u112 112),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R Z2642 u116 116),Z6104,(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨(R Z3316 u112 112),Z6915,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3323,Z6920,(R u1 Z4 1)⟩,⟨Z774,Z4318,Z7560,Z774⟩,⟨(R u94 Z1547 94),Z5065,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨(R u52 Z2649 52),Z6110,(R u52 Z2649 52),(R u52 Z2649 52)⟩⟩,⟨⟨Z176,Z3589,Z7056,Z176⟩,⟨(R u27 Z954 27),(R Z4558 u36 36),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u108 (R u104 Z1862 104) 108),Z5357,(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨Z2829,(R (R Z6300 u21 21) u85 85),Z2829,Z2829⟩⟩,⟨⟨Z491,Z3833,Z7200,Z491⟩,⟨Z1183,(R (R Z4748 u8 8) u72 72),Z1183,Z1183⟩,⟨(R u108 Z2155 108),Z5517,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u57 Z2953 57),(R Z6591 u99 99),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z666,Z4058,(R Z7369 u99 99),Z666⟩,⟨(R u27 Z1377 27),(R (R Z4834 u8 8) u72 72),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2380,Z5882,Z2380,Z2380⟩,⟨Z3201,Z6774,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3376,Z6947,(R u65 Z28 65)⟩,⟨(R Z801 u8 8),(R Z4384 u36 36),(R (R Z7620 u21 21) u85 85),(R Z801 u8 8)⟩,⟨(R u91 Z1580 91),Z5114,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u37 Z2708 37),Z6160,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3644,Z7083,(R u101 (R u65 Z238 65) 101)⟩,⟨(R u52 Z1002 52),Z4614,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u101 Z1899 101),(R Z5400 u112 112),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2859,(R (R Z6352 u21 21) u85 85),Z2859,Z2859⟩⟩,⟨⟨(R u91 Z541 91),Z3873,(R (R Z7226 u21 21) u85 85),(R u91 Z541 91)⟩,⟨Z1212,(R (R Z4766 u8 8) u72 72),Z1212,Z1212⟩,⟨(R u108 Z2259 108),(R Z5634 u112 112),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6688,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z699,Z4106,Z7409,Z699⟩,⟨Z1394,(R (R (R Z4862 u8 8) u36 36) u72 72),Z1394,Z1394⟩,⟨(R Z2429 u112 112),(R (R Z5978 u21 21) u85 85),(R Z2429 u112 112),(R Z2429 u112 112)⟩,⟨Z3259,Z6803,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3439,Z6977,(R u34 (R u1 Z44 1) 34)⟩,⟨Z883,Z4446,Z7679,Z883⟩,⟨(R Z1628 u30 30),Z5184,(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨Z2771,Z6209,Z2771,Z2771⟩⟩,⟨⟨(R Z323 u8 8),Z3724,Z7113,(R Z323 u8 8)⟩,⟨(R Z1038 u116 116),(R Z4656 u112 112),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u37 Z1973 37),Z5420,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u104 Z2895 104),(R (R Z6402 u21 21) u85 85),(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z3980 u8 8) u72 72),Z7285,(R Z589 u44 44)⟩,⟨Z1242,(R (R Z4787 u8 8) u72 72),Z1242,Z1242⟩,⟨(R u37 Z2290 37),(R (R Z5770 u36 36) u112 112),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 Z3118 57),Z6725,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z715,(R Z4152 u36 36),(R Z7458 u99 99),Z715⟩,⟨(R u91 Z1426 91),(R (R (R Z4887 u8 8) u72 72) u112 112),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u57 Z2503 57),Z6028,(R u57 Z2503 57),(R u57 Z2503 57)⟩,⟨Z3276,(R Z6851 u99 99),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3539,Z7034,(R u1 Z103 1)⟩,⟨Z923,(R Z4514 u36 36),Z7841,Z923⟩,⟨Z1651,Z5316,Z1651,Z1651⟩,⟨Z2801,(R Z6260 u99 99),Z2801,Z2801⟩⟩,⟨⟨(R u65 Z443 65),Z3763,Z7172,(R u65 Z443 65)⟩,⟨(R u94 Z1139 94),Z4710,(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨(R u121 Z2093 121),Z5479,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2936 121),(R (R Z6446 u21 21) u85 85),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u108 Z610 108),(R (R (R Z4012 u8 8) u36 36) u72 72),Z7319,(R u108 Z610 108)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R (R Z4806 u8 8) u72 72) u112 112),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2339,(R Z5847 u112 112),Z2339,Z2339⟩,⟨Z3172,Z6747,Z3172,Z3172⟩⟩,⟨⟨Z753,(R Z4214 u36 36),(R (R Z7499 u21 21) u85 85),Z753⟩,⟨(R u94 Z1530 94),Z4917,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2585,Z6080,Z2585,Z2585⟩,⟨Z3295,Z6898,Z3295,Z3295⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3337,Z6929,(R u1 Z12 1)⟩,⟨Z778,Z4336,(R (R (R Z7569 u21 21) u85 85) u99 99),Z778⟩,⟨(R u94 Z1551 94),Z5077,(R u94 Z1551 94),(R u94 Z1551 94)⟩,⟨(R u52 Z2656 52),(R (R Z6117 u21 21) u85 85),(R u52 Z2656 52),(R u52 Z2656 52)⟩⟩,⟨⟨Z187,Z3613,Z7065,Z187⟩,⟨(R u91 Z971 91),(R Z4570 u36 36),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1885 37),Z5371,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2836,(R Z6316 u99 99),Z2836,Z2836⟩⟩,⟨⟨Z499,Z3840,(R Z7206 u99 99),Z499⟩,⟨(R Z1195 u85 85),(R (R Z4753 u8 8) u72 72),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R Z2168 u98 98),(R Z5546 u36 36),(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u121 Z2973 121),(R Z6599 u99 99),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z671,Z4070,Z7387,Z671⟩,⟨(R u91 Z1381 91),(R (R (R Z4842 u8 8) u72 72) u112 112),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2385,Z5946,Z2385,Z2385⟩,⟨Z3205,Z6779,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3384,Z6956,(R u65 Z32 65)⟩,⟨Z806,(R Z4394 u112 112),(R (R Z7625 u21 21) u85 85),Z806⟩,⟨(R u91 Z1590 91),(R Z5152 u36 36),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u101 Z2729 101),Z6170,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3661,Z7092,(R (R Z271 u8 8) u38 38)⟩,⟨(R u52 Z1008 52),(R Z4622 u112 112),(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u101 Z1904 101),Z5404,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u52 Z2864 52),(R Z6366 u99 99),(R u52 Z2864 52),(R u52 Z2864 52)⟩⟩,⟨⟨(R u91 Z550 91),Z3879,Z7235,(R u91 Z550 91)⟩,⟨(R Z1222 u8 8),(R (R Z4773 u8 8) u72 72),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u108 Z2269 108),(R Z5711 u36 36),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6706,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u94 Z703 94),Z4116,(R (R Z7417 u21 21) u85 85),(R u94 Z703 94)⟩,⟨(R u27 Z1398 27),(R (R (R Z4867 u8 8) u36 36) u72 72),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2433 u112 112),Z5984,(R Z2433 u112 112),(R Z2433 u112 112)⟩,⟨Z3264,(R (R (R Z6809 u21 21) u85 85) u99 99),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3446,(R Z7003 u99 99),(R u65 Z64 65)⟩,⟨Z898,Z4462,(R Z7784 u99 99),Z898⟩,⟨(R u94 Z1635 94),Z5214,(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨(R Z2778 u38 38),Z6226,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z346,Z3746,(R Z7140 u99 99),Z346⟩,⟨Z1095,(R Z4664 u112 112),Z1095,Z1095⟩,⟨(R u104 (R u101 Z1988 101) 104),Z5426,(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨(R u104 Z2905 104),(R (R (R Z6414 u21 21) u85 85) u99 99),(R u104 Z2905 104),(R u104 Z2905 104)⟩⟩,⟨⟨(R u108 Z595 108),(R (R Z3986 u8 8) u72 72),Z7292,(R u108 Z595 108)⟩,⟨(R Z1250 u72 72),(R (R (R Z4792 u8 8) u72 72) u112 112),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u101 Z2310 101),(R Z5776 u36 36),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z3137 121),Z6730,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z724,(R Z4162 u112 112),Z7476,Z724⟩,⟨(R u91 Z1430 91),(R (R Z4891 u8 8) u72 72),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u121 Z2529 121),Z6038,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3280,Z6869,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3548,Z7038,(R u65 Z117 65)⟩,⟨Z928,Z4522,Z7852,Z928⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5323,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2805,Z6274,Z2805,Z2805⟩⟩,⟨⟨Z463,Z3811,Z7176,Z463⟩,⟨Z1148,Z4720,Z1148,Z1148⟩,⟨(R u121 Z2106 121),(R Z5490 u112 112),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2940 121),Z6469,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z621,(R (R (R Z4024 u8 8) u72 72) u112 112),(R (R Z7327 u21 21) u85 85),Z621⟩,⟨(R Z1330 u30 30),(R (R Z4811 u8 8) u72 72),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2348,(R Z5851 u112 112),Z2348,Z2348⟩,⟨(R Z3182 u30 30),Z6752,(R Z3182 u30 30),(R Z3182 u30 30)⟩⟩,⟨⟨Z758,(R Z4228 u112 112),Z7507,Z758⟩,⟨(R u94 Z1535 94),Z4955,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R (R Z2591 u98 98) u116 116),Z6092,(R (R Z2591 u98 98) u116 116),(R (R Z2591 u98 98) u116 116)⟩,⟨Z3303,Z6903,Z3303,Z3303⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3352,(R (R Z6933 u21 21) u85 85),(R u65 Z20 65)⟩,⟨Z787,Z4348,(R (R Z7576 u21 21) u85 85),Z787⟩,⟨(R u27 Z1559 27),Z5084,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u52 Z2665 52),Z6124,(R u52 Z2665 52),(R u52 Z2665 52)⟩⟩,⟨⟨Z191,Z3620,(R (R Z7069 u21 21) u85 85),Z191⟩,⟨(R u91 Z980 91),(R Z4586 u36 36),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1891 101),(R Z5378 u36 36),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2841,Z6337,Z2841,Z2841⟩⟩,⟨⟨Z508,Z3859,Z7213,Z508⟩,⟨Z1199,(R (R (R Z4758 u8 8) u36 36) u72 72),Z1199,Z1199⟩,⟨(R u108 Z2197 108),(R Z5567 u112 112),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2977 121),Z6662,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z676,(R Z4082 u36 36),Z7395,Z676⟩,⟨(R u91 Z1385 91),(R (R (R Z4852 u8 8) u72 72) u112 112),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2395,Z5960,Z2395,Z2395⟩,⟨Z3234,Z6787,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3390,(R (R (R Z6962 u21 21) u85 85) u99 99),(R u1 Z36 1)⟩,⟨(R (R Z825 u72 72) u112 112),Z4414,(R (R Z7632 u21 21) u85 85),(R (R Z825 u72 72) u112 112)⟩,⟨(R u91 Z1597 91),Z5171,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u101 Z2740 101),Z6178,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R Z295 u72 72),Z3668,(R (R (R Z7098 u21 21) u85 85) u99 99),(R Z295 u72 72)⟩,⟨Z1018,Z4634,Z1018,Z1018⟩,⟨(R u101 Z1939 101),Z5409,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u52 Z2872 52),Z6389,(R u52 Z2872 52),(R u52 Z2872 52)⟩⟩,⟨⟨(R u91 Z558 91),Z3883,(R Z7262 u99 99),(R u91 Z558 91)⟩,⟨(R Z1226 u8 8),(R (R Z4778 u8 8) u72 72),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u108 Z2273 108),(R Z5736 u112 112),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u108 Z3090 108),Z6713,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R u94 Z707 94),Z4130,(R (R Z7422 u21 21) u85 85),(R u94 Z707 94)⟩,⟨(R u27 Z1402 27),(R (R Z4875 u8 8) u72 72),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2445,Z6006,Z2445,Z2445⟩,⟨Z3268,(R (R Z6816 u21 21) u85 85),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3465,(R Z7008 u99 99),(R Z87 u98 98)⟩,⟨Z908,Z4470,(R Z7789 u99 99),Z908⟩,⟨Z1642,(R Z5273 u36 36),Z1642,Z1642⟩,⟨Z2783,Z6233,Z2783,Z2783⟩⟩,⟨⟨(R Z350 u72 72),Z3752,Z7158,(R Z350 u72 72)⟩,⟨Z1114,(R Z4672 u112 112),Z1114,Z1114⟩,⟨(R u104 Z2049 104),(R Z5436 u112 112),(R u104 Z2049 104),(R u104 Z2049 104)⟩,⟨(R u57 Z2924 57),(R (R Z6430 u21 21) u85 85),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z602,(R (R Z3996 u8 8) u72 72),Z7304,Z602⟩,⟨Z1254,(R (R Z4796 u8 8) u72 72),Z1254,Z1254⟩,⟨(R u101 Z2317 101),(R Z5784 u36 36),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z3144 121),Z6734,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z733,Z4174,Z7481,Z733⟩,⟨(R Z1470 u30 30),(R (R Z4896 u8 8) u72 72),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u52 (R u34 Z2544 34) 52),Z6046,(R u52 (R u34 Z2544 34) 52),(R u52 (R u34 Z2544 34) 52)⟩,⟨Z3284,Z6875,Z3284,Z3284⟩⟩⟩,⟨⟨⟨Z141,Z3566,(R Z7044 u99 99),Z141⟩,⟨Z932,Z4534,Z932,Z932⟩,⟨(R (R u34 (R Z1736 u33 33) 34) u36 36),Z5327,(R (R u34 (R Z1736 u33 33) 34) u36 36),(R (R u34 (R Z1736 u33 33) 34) u36 36)⟩,⟨Z2811,Z6286,Z2811,Z2811⟩⟩,⟨⟨Z478,Z3817,Z7186,Z478⟩,⟨Z1157,Z4730,Z1157,Z1157⟩,⟨(R u34 Z2126 34),Z5496,(R u34 Z2126 34),(R u34 Z2126 34)⟩,⟨(R u121 Z2944 121),Z6483,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z643,(R (R Z4036 u8 8) u72 72),(R Z7334 u99 99),Z643⟩,⟨Z1347,(R (R (R Z4819 u8 8) u72 72) u112 112),Z1347,Z1347⟩,⟨(R Z2354 u38 38),Z5857,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3192,Z6761,Z3192,Z3192⟩⟩,⟨⟨Z763,Z4262,(R Z7536 u99 99),Z763⟩,⟨(R u94 Z1539 94),(R Z4972 u112 112),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R u52 Z2597 52),Z6100,(R u52 Z2597 52),(R u52 Z2597 52)⟩,⟨(R Z3313 u112 112),Z6911,(R Z3313 u112 112),(R Z3313 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3359,Z6943,(R u65 Z24 65)⟩,⟨Z796,Z4356,(R (R (R Z7602 u21 21) u85 85) u99 99),Z796⟩,⟨(R u27 Z1566 27),Z5102,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u52 (R Z2673 u36 36) 52),Z6146,(R u52 (R Z2673 u36 36) 52),(R u52 (R Z2673 u36 36) 52)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3637,Z7079,(R u37 (R u1 Z207 1) 37)⟩,⟨Z995,Z4598,Z995,Z995⟩,⟨(R u101 Z1895 101),Z5393,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2855,Z6344,Z2855,Z2855⟩⟩,⟨⟨Z512,Z3863,(R (R Z7221 u21 21) u85 85),Z512⟩,⟨Z1203,(R (R Z4762 u8 8) u72 72),Z1203,Z1203⟩,⟨(R u108 Z2252 108),Z5572,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z2981 121),Z6672,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z684,(R Z4094 u112 112),Z7399,Z684⟩,⟨(R u91 Z1390 91),(R (R Z4857 u8 8) u72 72),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2406,Z5968,Z2406,Z2406⟩,⟨Z3247,Z6794,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3432,(R (R Z6969 u21 21) u85 85),(R u1 Z40 1)⟩,⟨(R (R Z829 u72 72) u112 112),Z4436,(R Z7658 u99 99),(R (R Z829 u72 72) u112 112)⟩,⟨Z1616,Z5178,Z1616,Z1616⟩,⟨Z2760,Z6185,Z2760,Z2760⟩⟩,⟨⟨Z300,Z3713,(R (R Z7105 u21 21) u85 85),Z300⟩,⟨Z1029,Z4646,Z1029,Z1029⟩,⟨(R u37 Z1969 37),Z5415,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u104 Z2888 104),Z6397,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨Z570,Z3938,Z7280,Z570⟩,⟨Z1232,(R (R Z4783 u8 8) u72 72),Z1232,Z1232⟩,⟨(R u37 Z2278 37),Z5746,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3105,Z6717,Z3105,Z3105⟩⟩,⟨⟨(R u94 Z711 94),Z4142,Z7431,(R u94 Z711 94)⟩,⟨(R u91 Z1422 91),(R (R Z4882 u8 8) u72 72),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2458 u44 44),Z6018,(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨Z3272,Z6824,Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3483,Z7026,(R u1 Z92 1)⟩,⟨Z913,Z4482,(R Z7796 u99 99),Z913⟩,⟨(R u94 Z1647 94),(R Z5297 u112 112),(R u94 Z1647 94),(R u94 Z1647 94)⟩,⟨Z2794,(R (R Z6242 u21 21) u85 85),Z2794,Z2794⟩⟩,⟨⟨(R u1 Z411 1),Z3758,Z7164,(R u1 Z411 1)⟩,⟨(R u94 Z1135 94),Z4684,(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨(R (R u104 (R Z2061 u72 72) 104) u112 112),Z5458,(R (R u104 (R Z2061 u72 72) 104) u112 112),(R (R u104 (R Z2061 u72 72) 104) u112 112)⟩,⟨(R u121 Z2932 121),(R (R Z6441 u21 21) u85 85),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u108 Z606 108),(R (R Z4004 u8 8) u72 72),Z7314,(R u108 Z606 108)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z4802 u8 8) u72 72),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2329,(R Z5841 u112 112),Z2329,Z2329⟩,⟨Z3158,Z6742,Z3158,Z3158⟩⟩,⟨⟨Z742,Z4188,(R (R (R Z7492 u21 21) u85 85) u99 99),Z742⟩,⟨(R Z1499 u85 85),(R (R Z4901 u8 8) u72 72),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u52 (R u34 Z2557 34) 52),Z6056,(R u52 (R u34 Z2557 34) 52),(R u52 (R u34 Z2557 34) 52)⟩,⟨Z3290,Z6882,Z3290,Z3290⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3574,Z7051,(R Z165 u36 36)⟩,⟨Z936,Z4546,Z936,Z936⟩,⟨(R (R Z1787 u33 33) u36 36),Z5336,(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨Z2824,Z6293,Z2824,Z2824⟩⟩,⟨⟨Z484,Z3822,Z7190,Z484⟩,⟨(R Z1169 u21 21),(R (R Z4738 u8 8) u72 72),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R Z2140 u44 44),Z5503,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u57 Z2949 57),(R Z6578 u99 99),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z648,(R (R Z4044 u8 8) u72 72),Z7341,Z648⟩,⟨Z1357,(R (R Z4825 u8 8) u72 72),Z1357,Z1357⟩,⟨(R Z2376 u112 112),Z5863,(R Z2376 u112 112),(R Z2376 u112 112)⟩,⟨(R u94 Z3197 94),(R (R Z6766 u21 21) u85 85),(R u94 Z3197 94),(R u94 Z3197 94)⟩⟩,⟨⟨Z770,(R Z4288 u112 112),Z7555,Z770⟩,⟨(R u94 Z1543 94),(R Z5038 u112 112),(R u94 Z1543 94),(R u94 Z1543 94)⟩,⟨(R (R Z2644 u99 99) u116 116),Z6105,(R (R Z2644 u99 99) u116 116),(R (R Z2644 u99 99) u116 116)⟩,⟨Z3317,Z6916,Z3317,Z3317⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3326,(R Z6923 u99 99),(R u1 Z5 1)⟩,⟨Z775,Z4320,Z7564,Z775⟩,⟨(R u94 Z1548 94),(R Z5066 u112 112),(R u94 Z1548 94),(R u94 Z1548 94)⟩,⟨(R u52 Z2651 52),Z6112,(R u52 Z2651 52),(R u52 Z2651 52)⟩⟩,⟨⟨Z177,Z3591,(R Z7059 u99 99),Z177⟩,⟨(R u91 Z964 91),(R (R Z4562 u36 36) u112 112),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 Z1879 37),(R Z5366 u112 112),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2830,Z6301,Z2830,Z2830⟩⟩,⟨⟨Z496,Z3835,Z7201,Z496⟩,⟨Z1184,(R (R Z4750 u8 8) u72 72),Z1184,Z1184⟩,⟨(R u108 Z2156 108),(R Z5532 u36 36),(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u57 Z2954 57),(R Z6592 u99 99),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z668,Z4062,Z7383,Z668⟩,⟨(R u91 Z1378 91),(R (R Z4835 u8 8) u72 72),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2381 u112 112),Z5890,(R Z2381 u112 112),(R Z2381 u112 112)⟩,⟨(R u94 Z3202 94),Z6776,(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3378,(R Z6950 u99 99),(R u65 Z29 65)⟩,⟨(R Z802 u8 8),Z4386,(R (R Z7621 u21 21) u85 85),(R Z802 u8 8)⟩,⟨(R u91 Z1584 91),Z5123,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u37 Z2712 37),Z6162,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z247,Z3645,(R Z7086 u99 99),Z247⟩,⟨(R u52 Z1004 52),Z4616,(R u52 Z1004 52),(R u52 Z1004 52)⟩,⟨(R u101 Z1901 101),(R Z5401 u112 112),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u52 Z2860 52),Z6353,(R u52 Z2860 52),(R u52 Z2860 52)⟩⟩,⟨⟨(R u91 Z544 91),Z3874,(R Z7229 u99 99),(R u91 Z544 91)⟩,⟨Z1214,(R (R Z4767 u8 8) u72 72),Z1214,Z1214⟩,⟨(R u108 Z2263 108),Z5639,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6702,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u94 Z700 94),Z4108,Z7410,(R u94 Z700 94)⟩,⟨(R u27 Z1395 27),(R (R (R Z4863 u8 8) u36 36) u72 72),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2430 u112 112),(R (R Z5979 u21 21) u85 85),(R Z2430 u112 112),(R Z2430 u112 112)⟩,⟨Z3260,Z6804,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3441,Z6979,(R u34 (R u1 Z45 1) 34)⟩,⟨Z885,Z4450,Z7680,Z885⟩,⟨(R Z1629 u30 30),Z5187,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R Z2774 u38 38),Z6214,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R Z324 u8 8),Z3742,Z7115,(R Z324 u8 8)⟩,⟨(R Z1039 u116 116),(R Z4658 u112 112),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u37 Z1974 37),(R Z5421 u36 36),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u104 Z2899 104),(R (R Z6403 u21 21) u85 85),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z3982 u8 8) u72 72),Z7286,(R Z590 u44 44)⟩,⟨Z1245,(R (R Z4788 u8 8) u72 72),Z1245,Z1245⟩,⟨(R u37 Z2291 37),(R (R Z5773 u36 36) u112 112),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z3123 57),Z6726,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R u94 Z716 94),Z4154,(R Z7459 u99 99),(R u94 Z716 94)⟩,⟨(R u91 Z1427 91),(R (R (R Z4888 u8 8) u72 72) u112 112),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u121 Z2516 121),Z6030,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3277,(R Z6853 u99 99),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3545,Z7035,(R u1 Z104 1)⟩,⟨Z924,(R Z4516 u36 36),Z7842,Z924⟩,⟨Z1652,Z5319,Z1652,Z1652⟩,⟨Z2802,Z6269,Z2802,Z2802⟩⟩,⟨⟨(R u65 Z450 65),Z3799,Z7173,(R u65 Z450 65)⟩,⟨Z1140,Z4712,Z1140,Z1140⟩,⟨(R u121 Z2096 121),(R Z5481 u112 112),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2937 121),(R (R Z6448 u21 21) u85 85),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u108 Z611 108),(R (R Z4016 u8 8) u72 72),(R (R Z7320 u21 21) u85 85),(R u108 Z611 108)⟩,⟨Z1307,(R (R Z4807 u8 8) u72 72),Z1307,Z1307⟩,⟨Z2341,(R Z5848 u112 112),Z2341,Z2341⟩,⟨Z3175,Z6749,Z3175,Z3175⟩⟩,⟨⟨Z754,Z4218,(R (R Z7500 u21 21) u85 85),Z754⟩,⟨(R u94 Z1531 94),Z4937,(R u94 Z1531 94),(R u94 Z1531 94)⟩,⟨(R (R Z2588 u98 98) u116 116),Z6082,(R (R Z2588 u98 98) u116 116),(R (R Z2588 u98 98) u116 116)⟩,⟨Z3297,Z6900,Z3297,Z3297⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3339,Z6930,(R u1 Z13 1)⟩,⟨Z781,(R Z4342 u112 112),(R (R Z7572 u21 21) u85 85),Z781⟩,⟨(R u94 Z1552 94),(R Z5078 u36 36),(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨(R u52 Z2658 52),(R (R Z6118 u21 21) u85 85),(R u52 Z2658 52),(R u52 Z2658 52)⟩⟩,⟨⟨(R Z188 u72 72),Z3614,Z7066,(R Z188 u72 72)⟩,⟨(R u91 Z973 91),(R Z4576 u36 36),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R u37 (R Z1888 u33 33) 37) u38 38),Z5372,(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R u37 (R Z1888 u33 33) 37) u38 38)⟩,⟨Z2837,Z6325,Z2837,Z2837⟩⟩,⟨⟨Z501,Z3841,Z7209,Z501⟩,⟨(R Z1196 u85 85),(R (R Z4754 u8 8) u72 72),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2170,(R Z5548 u36 36),Z2170,Z2170⟩,⟨(R u121 Z2974 121),(R Z6600 u99 99),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z672,Z4072,Z7389,Z672⟩,⟨(R u91 Z1382 91),(R (R Z4846 u8 8) u72 72),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2388,Z5954,Z2388,Z2388⟩,⟨Z3211,(R (R Z6780 u21 21) u85 85),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3385,Z6957,(R u65 Z33 65)⟩,⟨Z809,(R Z4396 u112 112),(R (R Z7626 u21 21) u85 85),Z809⟩,⟨(R u91 Z1591 91),(R Z5154 u36 36),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u101 Z2732 101),Z6172,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R Z272 u38 38),Z3663,Z7093,(R Z272 u38 38)⟩,⟨(R u52 Z1009 52),(R Z4624 u112 112),(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R u104 (R u101 Z1933 101) 104),Z5405,(R u104 (R u101 Z1933 101) 104),(R u104 (R u101 Z1933 101) 104)⟩,⟨(R u52 Z2866 52),Z6377,(R u52 Z2866 52),(R u52 Z2866 52)⟩⟩,⟨⟨(R u91 Z554 91),Z3880,Z7236,(R u91 Z554 91)⟩,⟨Z1223,(R (R (R Z4774 u8 8) u36 36) u72 72),Z1223,Z1223⟩,⟨(R (R u108 Z2270 108) u112 112),(R Z5732 u112 112),(R (R u108 Z2270 108) u112 112),(R (R u108 Z2270 108) u112 112)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6708,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z704,Z4118,(R (R Z7418 u21 21) u85 85),Z704⟩,⟨(R u27 Z1399 27),(R (R (R Z4869 u8 8) u72 72) u112 112),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2434,(R Z5993 u99 99),Z2434,Z2434⟩,⟨Z3265,(R (R Z6812 u21 21) u85 85),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3449,(R Z7004 u99 99),(R u65 Z66 65)⟩,⟨Z901,Z4464,(R Z7785 u99 99),Z901⟩,⟨(R u94 Z1636 94),(R Z5215 u112 112),(R u94 Z1636 94),(R u94 Z1636 94)⟩,⟨(R Z2779 u38 38),Z6229,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R Z347 u72 72),Z3747,(R Z7142 u99 99),(R Z347 u72 72)⟩,⟨Z1107,(R Z4666 u112 112),Z1107,Z1107⟩,⟨(R u101 Z1998 101),Z5427,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R Z2907 u116 116),(R (R (R Z6416 u21 21) u85 85) u99 99),(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨Z596,(R (R Z3988 u8 8) u72 72),Z7293,Z596⟩,⟨(R Z1251 u72 72),(R (R Z4793 u8 8) u72 72),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u101 Z2311 101),(R Z5779 u36 36),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z3138 121),Z6731,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z726,(R Z4164 u112 112),Z7477,Z726⟩,⟨Z1446,(R (R Z4892 u8 8) u72 72),Z1446,Z1446⟩,⟨Z2537,Z6040,Z2537,Z2537⟩,⟨Z3281,Z6871,Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3550,Z7039,(R u65 Z125 65)⟩,⟨Z929,(R Z4526 u112 112),Z929,Z929⟩,⟨(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),Z5324,(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38)⟩,⟨Z2806,Z6276,Z2806,Z2806⟩⟩,⟨⟨Z471,Z3813,(R Z7179 u99 99),Z471⟩,⟨Z1154,Z4724,Z1154,Z1154⟩,⟨Z2112,(R Z5491 u112 112),Z2112,Z2112⟩,⟨(R u121 Z2941 121),Z6472,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z639,(R (R Z4028 u8 8) u72 72),(R (R Z7329 u21 21) u85 85),Z639⟩,⟨Z1331,(R (R Z4812 u8 8) u72 72),Z1331,Z1331⟩,⟨(R Z2350 u38 38),(R Z5852 u112 112),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R Z3183 u30 30),(R Z6755 u99 99),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨Z759,Z4246,Z7509,Z759⟩,⟨(R u94 Z1536 94),(R Z4959 u112 112),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R Z2592 u98 98),Z6094,(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3305,(R (R Z6904 u21 21) u85 85),Z3305,Z3305⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3353,Z6934,(R u65 Z21 65)⟩,⟨Z789,Z4350,(R (R Z7577 u21 21) u85 85),Z789⟩,⟨(R u27 Z1560 27),Z5085,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u52 (R Z2668 u36 36) 52),(R Z6134 u99 99),(R u52 (R Z2668 u36 36) 52),(R u52 (R Z2668 u36 36) 52)⟩⟩,⟨⟨(R Z192 u72 72),Z3632,Z7070,(R Z192 u72 72)⟩,⟨(R u91 Z982 91),Z4590,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1892 101),(R Z5379 u36 36),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2850,Z6338,Z2850,Z2850⟩⟩,⟨⟨Z509,Z3860,Z7214,Z509⟩,⟨(R Z1200 u85 85),(R (R Z4759 u8 8) u72 72),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u108 Z2203 108),(R Z5568 u112 112),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z2978 121),Z6664,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z678,(R Z4084 u36 36),Z7396,Z678⟩,⟨(R u91 Z1387 91),(R (R Z4853 u8 8) u72 72),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2398,Z5962,Z2398,Z2398⟩,⟨Z3236,Z6790,Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3412,(R (R Z6965 u21 21) u85 85),(R u1 Z37 1)⟩,⟨(R Z826 u112 112),Z4422,(R Z7654 u99 99),(R Z826 u112 112)⟩,⟨(R u91 Z1598 91),(R Z5172 u112 112),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2748 u85 85),Z6180,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R Z296 u72 72),Z3670,(R (R Z7101 u21 21) u85 85),(R Z296 u72 72)⟩,⟨Z1021,Z4636,Z1021,Z1021⟩,⟨(R u101 Z1940 101),Z5411,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2874,Z6390,Z2874,Z2874⟩⟩,⟨⟨Z560,Z3886,(R Z7263 u99 99),Z560⟩,⟨(R Z1227 u8 8),(R (R Z4780 u8 8) u72 72),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R (R u108 Z2274 108) u112 112),(R Z5737 u112 112),(R (R u108 Z2274 108) u112 112),(R (R u108 Z2274 108) u112 112)⟩,⟨(R u108 Z3094 108),Z6714,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z708,Z4136,(R Z7425 u99 99),Z708⟩,⟨(R u27 Z1403 27),(R (R (R Z4876 u8 8) u72 72) u112 112),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2451,Z6007,Z2451,Z2451⟩,⟨Z3269,(R (R Z6817 u21 21) u85 85),Z3269,Z3269⟩⟩⟩,⟨⟨⟨Z88,Z3469,Z7022,Z88⟩,⟨Z909,(R Z4474 u36 36),(R Z7790 u99 99),Z909⟩,⟨(R u94 Z1643 94),(R Z5292 u112 112),(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨Z2784,Z6236,Z2784,Z2784⟩⟩,⟨⟨Z352,Z3754,Z7160,Z352⟩,⟨(R u94 Z1132 94),Z4674,(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨(R (R u104 Z2058 104) u112 112),Z5439,(R (R u104 Z2058 104) u112 112),(R (R u104 Z2058 104) u112 112)⟩,⟨(R u57 Z2929 57),(R (R Z6432 u21 21) u85 85),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z603,(R (R Z3998 u8 8) u72 72),(R (R Z7307 u21 21) u85 85),Z603⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z4797 u8 8) u72 72),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2320 101),(R Z5785 u36 36),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z3149 121),(R (R Z6735 u21 21) u85 85),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z735,Z4176,Z7486,Z735⟩,⟨(R (R Z1472 u21 21) u30 30),(R (R Z4898 u8 8) u72 72),(R (R Z1472 u21 21) u30 30),(R (R Z1472 u21 21) u30 30)⟩,⟨(R u34 Z2547 34),Z6048,(R u34 Z2547 34),(R u34 Z2547 34)⟩,⟨Z3285,Z6876,Z3285,Z3285⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3569,Z7047,(R Z162 u8 8)⟩,⟨Z933,Z4538,Z933,Z933⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u38 38),(R Z5333 u112 112),(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u34 (R Z1737 u33 33) 34) u38 38)⟩,⟨Z2817,Z6287,Z2817,Z2817⟩⟩,⟨⟨Z480,Z3818,Z7187,Z480⟩,⟨Z1158,Z4732,Z1158,Z1158⟩,⟨(R u34 Z2134 34),Z5498,(R u34 Z2134 34),(R u34 Z2134 34)⟩,⟨(R u121 Z2945 121),Z6484,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z644,(R (R Z4038 u8 8) u72 72),Z7337,Z644⟩,⟨(R u94 Z1350 94),(R (R Z4821 u8 8) u72 72),(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨(R Z2355 u38 38),Z5860,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u94 Z3193 94),Z6762,(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩,⟨⟨Z764,Z4264,(R Z7538 u99 99),Z764⟩,⟨(R u94 Z1540 94),Z4975,(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨(R u52 Z2600 52),Z6101,(R u52 Z2600 52),(R u52 Z2600 52)⟩,⟨(R Z3314 u112 112),Z6912,(R Z3314 u112 112),(R Z3314 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3372,Z6944,(R u65 Z25 65)⟩,⟨(R Z798 u8 8),Z4360,(R (R (R Z7603 u21 21) u85 85) u99 99),(R Z798 u8 8)⟩,⟨(R u27 Z1570 27),Z5104,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2700,Z6147,Z2700,Z2700⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3639,Z7080,(R u37 (R u1 Z212 1) 37)⟩,⟨(R u52 Z996 52),Z4602,(R u52 Z996 52),(R u52 Z996 52)⟩,⟨(R u101 Z1896 101),(R Z5397 u112 112),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2856,Z6348,Z2856,Z2856⟩⟩,⟨⟨(R u27 Z518 27),Z3864,(R (R Z7222 u21 21) u85 85),(R u27 Z518 27)⟩,⟨Z1206,(R (R Z4763 u8 8) u72 72),Z1206,Z1206⟩,⟨(R u108 Z2253 108),Z5574,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z2982 121),Z6678,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z686,(R Z4096 u112 112),(R Z7402 u99 99),Z686⟩,⟨(R u91 Z1391 91),(R (R Z4858 u8 8) u72 72),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2421,Z5969,Z2421,Z2421⟩,⟨Z3251,(R Z6797 u99 99),Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3433,(R (R Z6970 u21 21) u85 85),(R u1 Z41 1)⟩,⟨(R Z852 u21 21),Z4438,Z7673,(R Z852 u21 21)⟩,⟨Z1623,Z5179,Z1623,Z1623⟩,⟨Z2762,Z6188,Z2762,Z2762⟩⟩,⟨⟨Z317,Z3716,(R (R Z7106 u21 21) u85 85),Z317⟩,⟨Z1032,(R Z4650 u112 112),Z1032,Z1032⟩,⟨(R u37 Z1970 37),Z5416,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2889,Z6398,Z2889,Z2889⟩⟩,⟨⟨Z576,(R (R Z3974 u8 8) u72 72),Z7281,Z576⟩,⟨Z1234,(R (R Z4784 u8 8) u72 72),Z1234,Z1234⟩,⟨(R u37 Z2281 37),Z5748,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 Z3106 57),(R (R Z6718 u21 21) u85 85),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z712,Z4144,Z7432,Z712⟩,⟨(R u91 Z1423 91),(R (R (R Z4883 u8 8) u72 72) u112 112),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R Z2460 u40 40) u44 44),Z6020,(R (R Z2460 u40 40) u44 44),(R (R Z2460 u40 40) u44 44)⟩,⟨Z3273,Z6826,Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3495,Z7028,(R u1 Z99 1)⟩,⟨Z914,(R Z4486 u112 112),Z7834,Z914⟩,⟨(R u94 Z1648 94),Z5303,(R u94 Z1648 94),(R u94 Z1648 94)⟩,⟨Z2796,Z6245,Z2796,Z2796⟩⟩,⟨⟨(R u65 Z434 65),Z3759,Z7165,(R u65 Z434 65)⟩,⟨(R u94 Z1136 94),Z4686,(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨(R (R u104 (R Z2062 u72 72) 104) u112 112),Z5460,(R (R u104 (R Z2062 u72 72) 104) u112 112),(R (R u104 (R Z2062 u72 72) 104) u112 112)⟩,⟨(R u121 Z2933 121),(R (R Z6442 u21 21) u85 85),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u108 Z607 108),(R (R Z4006 u8 8) u72 72),Z7315,(R u108 Z607 108)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R (R Z4803 u8 8) u36 36) u72 72),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2332,(R Z5842 u112 112),Z2332,Z2332⟩,⟨Z3161,Z6743,Z3161,Z3161⟩⟩,⟨⟨Z747,Z4196,(R (R Z7495 u21 21) u85 85),Z747⟩,⟨(R u94 Z1527 94),(R (R Z4902 u8 8) u72 72),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R u34 Z2558 34),(R Z6066 u99 99),(R u34 Z2558 34),(R u34 Z2558 34)⟩,⟨Z3291,Z6883,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3575,Z7052,(R (R Z166 u8 8) u36 36)⟩,⟨(R u27 Z941 27),Z4550,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R Z1788 u33 33) u36 36),Z5337,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨Z2825,Z6296,Z2825,Z2825⟩⟩,⟨⟨Z485,Z3823,(R Z7193 u99 99),Z485⟩,⟨Z1180,(R (R Z4740 u8 8) u72 72),Z1180,Z1180⟩,⟨(R u108 Z2144 108),Z5507,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u57 Z2950 57),(R Z6579 u99 99),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z650,(R (R Z4046 u8 8) u72 72),(R Z7364 u99 99),Z650⟩,⟨(R u27 Z1363 27),(R (R Z4826 u8 8) u72 72),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R Z2377 u112 112),Z5865,(R Z2377 u112 112),(R Z2377 u112 112)⟩,⟨Z3198,Z6767,Z3198,Z3198⟩⟩,⟨⟨Z771,Z4298,Z7556,Z771⟩,⟨(R u94 Z1544 94),(R Z5039 u112 112),(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨(R (R Z2645 u99 99) u116 116),Z6106,(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,⟨Z3319,Z6917,Z3319,Z3319⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3327,Z6926,(R u1 Z9 1)⟩,⟨Z776,Z4326,Z7565,Z776⟩,⟨(R u94 Z1549 94),Z5072,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u52 Z2652 52),Z6113,(R u52 Z2652 52),(R u52 Z2652 52)⟩⟩,⟨⟨Z181,Z3593,Z7062,Z181⟩,⟨(R u91 Z967 91),(R (R Z4564 u36 36) u112 112),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1880 37),Z5367,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2831,Z6304,Z2831,Z2831⟩⟩,⟨⟨Z497,Z3837,(R (R Z7202 u21 21) u85 85),Z497⟩,⟨Z1193,(R (R Z4751 u8 8) u72 72),Z1193,Z1193⟩,⟨(R u108 Z2159 108),(R (R Z5544 u36 36) u112 112),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u57 Z2955 57),(R Z6594 u99 99),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z669,Z4064,Z7385,Z669⟩,⟨(R u91 Z1379 91),(R (R (R Z4839 u8 8) u36 36) u72 72),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2382,(R (R Z5902 u21 21) u85 85),Z2382,Z2382⟩,⟨(R u94 Z3203 94),Z6777,(R u94 Z3203 94),(R u94 Z3203 94)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3380,Z6953,(R u65 Z30 65)⟩,⟨(R Z803 u8 8),Z4388,(R (R Z7622 u21 21) u85 85),(R Z803 u8 8)⟩,⟨(R u91 Z1585 91),Z5144,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u37 Z2714 37),Z6166,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3649,Z7089,(R (R Z269 u8 8) u38 38)⟩,⟨(R u52 Z1005 52),Z4618,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u101 Z1902 101),(R Z5402 u112 112),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2861,Z6354,Z2861,Z2861⟩⟩,⟨⟨(R u91 Z546 91),Z3875,Z7232,(R u91 Z546 91)⟩,⟨Z1216,(R (R Z4768 u8 8) u72 72),Z1216,Z1216⟩,⟨(R u108 Z2264 108),Z5640,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6704,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z701,Z4112,(R (R Z7411 u21 21) u85 85),Z701⟩,⟨(R u27 Z1396 27),(R (R (R Z4865 u8 8) u36 36) u72 72),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2431 u112 112),(R (R Z5980 u21 21) u85 85),(R Z2431 u112 112),(R Z2431 u112 112)⟩,⟨Z3262,Z6805,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3443,Z6980,(R u65 Z62 65)⟩,⟨Z894,Z4454,Z7685,Z894⟩,⟨Z1631,Z5189,Z1631,Z1631⟩,⟨(R Z2776 u38 38),Z6222,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z326,Z3743,Z7116,Z326⟩,⟨(R Z1040 u116 116),(R Z4660 u112 112),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u104 (R u101 Z1986 101) 104),(R Z5424 u112 112),(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨Z2900,(R (R Z6404 u21 21) u85 85),Z2900,Z2900⟩⟩,⟨⟨Z592,(R (R Z3984 u8 8) u72 72),Z7290,Z592⟩,⟨(R Z1248 u72 72),(R (R Z4790 u8 8) u72 72),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u101 Z2304 101),(R Z5774 u36 36),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z3132 121),Z6728,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u94 Z717 94),Z4156,(R Z7460 u99 99),(R u94 Z717 94)⟩,⟨(R u91 Z1428 91),(R (R Z4889 u8 8) u72 72),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u121 Z2519 121),Z6034,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3278,(R Z6854 u99 99),Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3546,Z7036,(R u65 Z115 65)⟩,⟨Z925,Z4518,Z7846,Z925⟩,⟨Z1657,(R Z5320 u112 112),Z1657,Z1657⟩,⟨Z2803,Z6270,Z2803,Z2803⟩⟩,⟨⟨Z455,Z3805,Z7174,Z455⟩,⟨(R u94 Z1141 94),Z4714,(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨(R u121 Z2100 121),Z5487,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2938 121),(R Z6457 u99 99),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z612,(R (R Z4020 u8 8) u72 72),(R (R (R Z7323 u21 21) u85 85) u99 99),Z612⟩,⟨(R Z1328 u30 30),(R (R Z4809 u8 8) u72 72),(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨Z2342,(R Z5849 u112 112),Z2342,Z2342⟩,⟨(R Z3180 u30 30),Z6750,(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩,⟨⟨Z755,Z4222,(R Z7503 u99 99),Z755⟩,⟨(R u94 Z1533 94),Z4946,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R Z2589 u116 116),Z6084,(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3299,Z6901,Z3299,Z3299⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3341,Z6931,(R (R u1 Z18 1) u33 33)⟩,⟨Z783,(R Z4344 u112 112),(R (R Z7573 u21 21) u85 85),Z783⟩,⟨(R u27 Z1554 27),Z5082,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u52 Z2660 52),(R (R Z6119 u21 21) u85 85),(R u52 Z2660 52),(R u52 Z2660 52)⟩⟩,⟨⟨(R Z189 u72 72),Z3615,Z7067,(R Z189 u72 72)⟩,⟨(R u91 Z977 91),(R Z4582 u36 36),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1889 101),(R Z5376 u36 36),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2839,Z6328,Z2839,Z2839⟩⟩,⟨⟨Z506,Z3854,Z7210,Z506⟩,⟨(R Z1197 u85 85),(R (R Z4756 u8 8) u72 72),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2181,(R Z5549 u36 36),Z2181,Z2181⟩,⟨(R u121 Z2975 121),Z6654,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z673,Z4078,Z7390,Z673⟩,⟨(R u91 Z1383 91),(R (R Z4847 u8 8) u72 72),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2389,Z5956,Z2389,Z2389⟩,⟨Z3219,Z6781,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3386,Z6958,(R u65 Z34 65)⟩,⟨Z815,Z4398,(R (R Z7630 u21 21) u85 85),Z815⟩,⟨(R u91 Z1592 91),(R Z5156 u36 36),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u101 Z2734 101),Z6173,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z290,Z3665,Z7094,Z290⟩,⟨Z1010,Z4626,Z1010,Z1010⟩,⟨(R u104 (R u101 Z1934 101) 104),Z5407,(R u104 (R u101 Z1934 101) 104),(R u104 (R u101 Z1934 101) 104)⟩,⟨Z2868,Z6381,Z2868,Z2868⟩⟩,⟨⟨(R u91 Z555 91),Z3881,(R Z7259 u99 99),(R u91 Z555 91)⟩,⟨(R Z1224 u8 8),(R (R Z4776 u8 8) u72 72),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R (R u108 Z2271 108) u112 112),(R Z5734 u112 112),(R (R u108 Z2271 108) u112 112),(R (R u108 Z2271 108) u112 112)⟩,⟨Z3052,Z6710,Z3052,Z3052⟩⟩,⟨⟨(R u94 Z705 94),Z4120,(R (R Z7420 u21 21) u85 85),(R u94 Z705 94)⟩,⟨(R u27 Z1400 27),(R (R Z4873 u8 8) u72 72),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2438,(R Z5994 u99 99),Z2438,Z2438⟩,⟨Z3266,(R (R Z6813 u21 21) u85 85),Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3462,(R Z7006 u99 99),(R u65 Z67 65)⟩,⟨Z906,Z4466,(R Z7786 u99 99),Z906⟩,⟨Z1640,Z5221,Z1640,Z1640⟩,⟨Z2780,Z6230,Z2780,Z2780⟩⟩,⟨⟨(R Z348 u72 72),Z3749,(R Z7143 u99 99),(R Z348 u72 72)⟩,⟨Z1108,(R Z4668 u112 112),Z1108,Z1108⟩,⟨(R u101 Z1999 101),Z5428,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u57 Z2915 57),(R (R Z6425 u21 21) u85 85),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u108 Z598 108),(R (R Z3990 u8 8) u72 72),(R (R Z7294 u21 21) u85 85),(R u108 Z598 108)⟩,⟨(R Z1252 u72 72),(R (R Z4794 u8 8) u72 72),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u101 Z2313 101),(R Z5780 u36 36),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z3142 121),Z6732,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z728,Z4166,Z7478,Z728⟩,⟨Z1447,(R (R Z4894 u8 8) u72 72),Z1447,Z1447⟩,⟨Z2541,Z6042,Z2541,Z2541⟩,⟨Z3282,Z6872,Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3563,(R (R Z7040 u21 21) u85 85),(R u65 Z126 65)⟩,⟨Z930,(R Z4528 u112 112),Z930,Z930⟩,⟨(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38),Z5325,(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38)⟩,⟨Z2808,Z6282,Z2808,Z2808⟩⟩,⟨⟨Z472,Z3814,Z7182,Z472⟩,⟨Z1155,Z4726,Z1155,Z1155⟩,⟨Z2117,(R Z5493 u112 112),Z2117,Z2117⟩,⟨(R u121 Z2942 121),Z6476,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z640,(R (R Z4032 u8 8) u72 72),(R (R Z7330 u21 21) u85 85),Z640⟩,⟨(R u94 Z1344 94),(R (R Z4815 u8 8) u72 72),(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨(R Z2351 u38 38),Z5853,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R Z3184 u30 30),Z6758,(R Z3184 u30 30),(R Z3184 u30 30)⟩⟩,⟨⟨Z760,Z4250,Z7510,Z760⟩,⟨(R u94 Z1537 94),Z4962,(R u94 Z1537 94),(R u94 Z1537 94)⟩,⟨(R (R Z2593 u98 98) u116 116),Z6096,(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,⟨Z3308,Z6905,Z3308,Z3308⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3355,(R Z6937 u99 99),(R u65 Z22 65)⟩,⟨Z790,Z4352,(R (R (R Z7599 u21 21) u85 85) u99 99),Z790⟩,⟨(R u27 Z1564 27),Z5088,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u52 (R Z2670 u36 36) 52),(R Z6136 u99 99),(R u52 (R Z2670 u36 36) 52),(R u52 (R Z2670 u36 36) 52)⟩⟩,⟨⟨(R Z193 u72 72),Z3633,(R Z7073 u99 99),(R Z193 u72 72)⟩,⟨Z985,(R Z4594 u112 112),Z985,Z985⟩,⟨(R u101 Z1893 101),Z5384,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2853,Z6340,Z2853,Z2853⟩⟩,⟨⟨Z510,Z3861,(R (R Z7215 u21 21) u85 85),Z510⟩,⟨Z1201,(R (R Z4760 u8 8) u72 72),Z1201,Z1201⟩,⟨(R Z2222 u99 99),(R Z5569 u112 112),(R Z2222 u99 99),(R Z2222 u99 99)⟩,⟨(R u121 Z2979 121),Z6666,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z680,Z4088,Z7397,Z680⟩,⟨(R u91 Z1388 91),(R (R Z4855 u8 8) u72 72),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2401,Z5964,Z2401,Z2401⟩,⟨Z3240,Z6792,Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3415,(R (R Z6966 u21 21) u85 85),(R u1 Z38 1)⟩,⟨(R (R Z827 u72 72) u112 112),Z4426,(R Z7655 u99 99),(R (R Z827 u72 72) u112 112)⟩,⟨Z1606,(R Z5174 u112 112),Z1606,Z1606⟩,⟨Z2753,(R (R Z6181 u21 21) u85 85),Z2753,Z2753⟩⟩,⟨⟨(R Z297 u72 72),Z3708,(R (R Z7102 u21 21) u85 85),(R Z297 u72 72)⟩,⟨Z1026,Z4642,Z1026,Z1026⟩,⟨(R u101 Z1941 101),Z5412,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u52 Z2877 52),Z6392,(R u52 Z2877 52),(R u52 Z2877 52)⟩⟩,⟨⟨Z565,Z3887,(R Z7264 u99 99),Z565⟩,⟨Z1228,(R (R Z4781 u8 8) u72 72),Z1228,Z1228⟩,⟨(R (R u108 Z2275 108) u112 112),Z5739,(R (R u108 Z2275 108) u112 112),(R (R u108 Z2275 108) u112 112)⟩,⟨(R u108 Z3097 108),Z6715,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R u94 Z709 94),Z4138,Z7428,(R u94 Z709 94)⟩,⟨(R u27 Z1404 27),(R (R Z4880 u8 8) u72 72),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R (R Z2456 u40 40) u44 44),Z6010,(R (R Z2456 u40 40) u44 44),(R (R Z2456 u40 40) u44 44)⟩,⟨Z3270,(R Z6820 u99 99),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3470,Z7024,(R u1 Z89 1)⟩,⟨Z910,Z4478,(R Z7794 u99 99),Z910⟩,⟨(R u94 Z1644 94),(R Z5293 u112 112),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨Z2790,Z6237,Z2790,Z2790⟩⟩,⟨⟨Z406,Z3756,Z7161,Z406⟩,⟨Z1133,Z4678,Z1133,Z1133⟩,⟨(R (R u104 (R Z2059 u72 72) 104) u112 112),Z5441,(R (R u104 (R Z2059 u72 72) 104) u112 112),(R (R u104 (R Z2059 u72 72) 104) u112 112)⟩,⟨(R u121 Z2930 121),(R (R Z6438 u21 21) u85 85),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u108 Z604 108),(R (R Z4000 u8 8) u72 72),Z7308,(R u108 Z604 108)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z4798 u8 8) u72 72),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2322 101),(R Z5839 u112 112),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z3150 121),Z6736,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z738,Z4182,Z7487,Z738⟩,⟨(R u94 Z1476 94),(R (R Z4899 u8 8) u72 72),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R u52 (R u34 Z2553 34) 52),(R (R Z6050 u21 21) u85 85),(R u52 (R u34 Z2553 34) 52),(R u52 (R u34 Z2553 34) 52)⟩,⟨Z3288,Z6877,Z3288,Z3288⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3570,Z7048,(R (R Z163 u8 8) u36 36)⟩,⟨Z934,Z4542,Z934,Z934⟩,⟨Z1782,Z5334,Z1782,Z1782⟩,⟨Z2821,Z6288,Z2821,Z2821⟩⟩,⟨⟨Z481,Z3820,Z7188,Z481⟩,⟨Z1167,(R (R Z4733 u8 8) u72 72),Z1167,Z1167⟩,⟨(R u34 Z2135 34),Z5500,(R u34 Z2135 34),(R u34 Z2135 34)⟩,⟨Z2946,Z6487,Z2946,Z2946⟩⟩,⟨⟨Z645,(R (R Z4040 u8 8) u72 72),Z7338,Z645⟩,⟨(R u94 Z1352 94),(R (R Z4822 u8 8) u72 72),(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨Z2365,Z5861,Z2365,Z2365⟩,⟨(R u94 Z3194 94),Z6763,(R u94 Z3194 94),(R u94 Z3194 94)⟩⟩,⟨⟨Z765,Z4270,Z7552,Z765⟩,⟨(R u94 Z1541 94),Z4978,(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨(R (R Z2641 u99 99) u116 116),Z6102,(R (R Z2641 u99 99) u116 116),(R (R Z2641 u99 99) u116 116)⟩,⟨(R Z3315 u112 112),Z6914,(R Z3315 u112 112),(R Z3315 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3373,Z6945,(R u65 Z26 65)⟩,⟨(R Z799 u8 8),Z4366,(R (R (R Z7604 u21 21) u85 85) u99 99),(R Z799 u8 8)⟩,⟨(R u27 Z1571 27),Z5111,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u37 Z2703 37),Z6150,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3641,Z7081,(R u101 (R u65 Z227 65) 101)⟩,⟨(R u52 Z999 52),Z4606,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u101 Z1897 101),(R Z5398 u112 112),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2857,(R (R Z6349 u21 21) u85 85),Z2857,Z2857⟩⟩,⟨⟨(R u27 Z522 27),Z3866,(R (R Z7224 u21 21) u85 85),(R u27 Z522 27)⟩,⟨Z1208,(R (R Z4764 u8 8) u72 72),Z1208,Z1208⟩,⟨(R u108 Z2257 108),Z5581,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6680,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z689,Z4098,Z7405,Z689⟩,⟨(R u91 Z1392 91),(R (R (R Z4860 u8 8) u36 36) u72 72),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2424,Z5974,Z2424,Z2424⟩,⟨Z3257,Z6800,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3434,(R Z6973 u99 99),(R u34 (R u1 Z42 1) 34)⟩,⟨(R u65 Z859 65),(R Z4442 u112 112),Z7675,(R u65 Z859 65)⟩,⟨Z1626,Z5180,Z1626,Z1626⟩,⟨Z2764,(R Z6197 u99 99),Z2764,Z2764⟩⟩,⟨⟨(R Z321 u8 8),Z3718,(R Z7109 u99 99),(R Z321 u8 8)⟩,⟨Z1036,(R Z4652 u112 112),Z1036,Z1036⟩,⟨(R u37 Z1971 37),Z5417,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u104 Z2893 104),Z6400,(R u104 Z2893 104),(R u104 Z2893 104)⟩⟩,⟨⟨Z579,(R (R Z3976 u8 8) u72 72),Z7282,Z579⟩,⟨Z1236,(R (R Z4785 u8 8) u72 72),Z1236,Z1236⟩,⟨(R u37 Z2284 37),(R Z5767 u36 36),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 Z3110 57),Z6719,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u94 Z713 94),Z4146,(R Z7455 u99 99),(R u94 Z713 94)⟩,⟨(R u91 Z1424 91),(R (R (R Z4885 u8 8) u72 72) u112 112),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R (R Z2461 u40 40) u44 44),Z6022,(R (R Z2461 u40 40) u44 44),(R (R Z2461 u40 40) u44 44)⟩,⟨Z3274,Z6827,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3496,Z7029,(R u1 Z100 1)⟩,⟨Z921,Z4498,Z7835,Z921⟩,⟨Z1649,Z5309,Z1649,Z1649⟩,⟨Z2797,Z6248,Z2797,Z2797⟩⟩,⟨⟨(R u65 Z437 65),Z3760,Z7166,(R u65 Z437 65)⟩,⟨Z1137,Z4690,Z1137,Z1137⟩,⟨(R (R u104 (R Z2063 u72 72) 104) u112 112),(R Z5467 u36 36),(R (R u104 (R Z2063 u72 72) 104) u112 112),(R (R u104 (R Z2063 u72 72) 104) u112 112)⟩,⟨(R u121 Z2934 121),(R (R Z6444 u21 21) u85 85),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z608,(R (R Z4008 u8 8) u72 72),Z7317,Z608⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z4804 u8 8) u72 72),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2335,(R Z5843 u112 112),Z2335,Z2335⟩,⟨Z3166,Z6745,Z3166,Z3166⟩⟩,⟨⟨Z751,Z4200,(R (R Z7496 u21 21) u85 85),Z751⟩,⟨(R u94 Z1528 94),(R (R Z4903 u8 8) u72 72),(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨(R u34 Z2560 34),(R Z6068 u99 99),(R u34 Z2560 34),(R u34 Z2560 34)⟩,⟨Z3292,(R (R Z6888 u21 21) u85 85),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3577,Z7054,(R (R Z167 u8 8) u36 36)⟩,⟨(R u27 Z945 27),Z4552,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R Z1789 u33 33) u36 36),Z5339,(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨Z2827,(R (R Z6297 u21 21) u85 85),Z2827,Z2827⟩⟩,⟨⟨Z486,Z3824,Z7196,Z486⟩,⟨Z1181,(R (R (R Z4741 u8 8) u36 36) u72 72),Z1181,Z1181⟩,⟨(R u108 Z2147 108),(R Z5511 u36 36),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u57 Z2951 57),(R Z6582 u99 99),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z656,(R (R Z4048 u8 8) u72 72),(R Z7367 u99 99),Z656⟩,⟨(R u27 Z1369 27),(R (R (R Z4831 u8 8) u72 72) u112 112),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R Z2378 u112 112),Z5867,(R Z2378 u112 112),(R Z2378 u112 112)⟩,⟨(R u94 Z3199 94),(R Z6770 u99 99),(R u94 Z3199 94),(R u94 Z3199 94)⟩⟩,⟨⟨Z772,Z4306,Z7558,Z772⟩,⟨(R u94 Z1545 94),(R Z5041 u112 112),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R Z2646 u99 99),Z6108,(R Z2646 u99 99),(R Z2646 u99 99)⟩,⟨Z3321,Z6918,Z3321,Z3321⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38662 ok38662)
