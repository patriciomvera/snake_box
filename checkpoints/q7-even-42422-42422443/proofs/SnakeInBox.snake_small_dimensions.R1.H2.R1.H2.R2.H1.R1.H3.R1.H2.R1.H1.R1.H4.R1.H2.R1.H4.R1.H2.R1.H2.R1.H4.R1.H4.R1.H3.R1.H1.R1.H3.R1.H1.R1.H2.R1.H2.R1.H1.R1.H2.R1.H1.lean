import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s42847 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326221) (lf 8707863083279293595668) (lf 57349)) (node (lf 55528894341157) (lf 878307492533633076) (lf 8781713156148537688168) (lf 55528894341157)) (node (lf 1695883) (lf 9298185928430976794668) (lf 1695883) (lf 1695883)) (node (lf 62129453998121) (lf 639588118269378572) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 9961593105864873598982) (lf 3211591) (lf 10737975328) (lf 9961593105864873598982)) (node (lf 91277957943850287122137102) (lf 1117010368419266646) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 122609976533143) (lf 9298185957018279116896) (lf 122609976533143) (lf 122609976533143)) (node (lf 1144045712696983726) (lf 8707655913298387664908) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 14429708439) (lf 3252619) (lf 8781541981979301953572) (lf 14429708439)) (node (lf 1466519) (lf 1035913683047612444) (lf 1466519) (lf 1466519)) (node (lf 139103322218709) (lf 12013699092) (lf 139103322218709) (lf 139103322218709)) (node (lf 16443547861) (lf 8707556835206096961550) (lf 16443547861) (lf 16443547861))) (node (node (lf 52231030431759) (lf 878296495940796446) (lf 130855172161606) (lf 52231030431759)) (node (lf 106115288670369) (lf 1035913683719208988) (lf 106115288670369) (lf 106115288670369)) (node (lf 106993846205060452603936802) (lf 1466448) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 115457138711704186634616894) (lf 8781650056275731136526) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1335435) (lf 3326235) (lf 8560027925209495666714) (lf 1335435)) (node (lf 6912598055) (lf 1026927929907249210) (lf 6912598055) (lf 6912598055)) (node (lf 7449731143) (lf 8265096210403906191418) (lf 7449731143) (lf 7449731143)) (node (lf 909419) (lf 8191020978444014092300) (lf 909419) (lf 909419))) (node (node (lf 5436219405) (lf 3342673) (lf 1153009474127560736) (lf 5436219405)) (node (lf 35737416622121) (lf 1035953271707844708) (lf 35737416622121) (lf 35737416622121)) (node (lf 6510256153) (lf 9372081032898448162936) (lf 6510256153) (lf 6510256153)) (node (lf 70926084186193) (lf 1044912086343778316) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 50031738724379) (lf 3408255) (lf 108863462883376) (lf 50031738724379)) (node (lf 3825541145) (lf 7822203199355556839452) (lf 3825541145) (lf 3825541145)) (node (lf 69825498701855) (lf 990890334647713818) (lf 69825498701855) (lf 69825498701855)) (node (lf 141303956185273) (lf 8117306060842591354894) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 122606218043535) (lf 107213926793256) (lf 140752387571806) (lf 122606218043535)) (node (lf 1859779) (lf 8412679154799943008286) (lf 1859779) (lf 1859779)) (node (lf 107598678076773038304034852) (lf 135802974158916) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 70927023841377) (lf 8117288049742616723476) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 1171591) (lf 3260715) (lf 129752707727386) (lf 1171591)) (node (lf 1342104577880981538) (lf 105560633008192) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 7584096337) (lf 9372062987713613070400) (lf 7584096337) (lf 7584096337)) (node (lf 13429788193594314408036) (lf 8781343810401557757964) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 29139004497941) (lf 3318163) (lf 8707863089876363362336) (lf 29139004497941)) (node (lf 105564995961004) (lf 136352529055856) (lf 105564995961004) (lf 105564995961004)) (node (lf 6376087635) (lf 76970377764876) (lf 6376087635) (lf 6376087635)) (node (lf 2007267) (lf 1152998479011381260) (lf 2007267) (lf 2007267))) (node (node (lf 18143888236565) (lf 1035935126880305176) (lf 8560181059691454447664) (lf 18143888236565)) (node (lf 1564735) (lf 8412553052910864777244) (lf 1564735) (lf 1564735)) (node (lf 9371954918370892693662) (lf 1112516662047604768) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 17114816747) (lf 108861181181966) (lf 17114816747) (lf 17114816747))) (node (node (lf 6509830173) (lf 13087146024) (lf 1062971565098647620) (lf 6509830173)) (node (lf 127008023044231) (lf 109958679560232) (lf 127008023044231) (lf 127008023044231)) (node (lf 108203214782563847118798886) (lf 1044943977214443590) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 70926620958785) (lf 792714902841458708) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 1171595) (lf 3391803) (lf 738678305187987488) (lf 1171595)) (node (lf 97318390243469) (lf 1008922874092453972) (lf 97318390243469) (lf 97318390243469)) (node (lf 7852433429) (lf 1008922872280514644) (lf 7852433429) (lf 7852433429)) (node (lf 62129856929895) (lf 738667309266403340) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 954848893111279762) (lf 3342701) (lf 11006410788) (lf 954848893111279762)) (node (lf 828761849185206420) (lf 9150593950447406153752) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 68725987057755) (lf 1153019920293822476) (lf 68725987057755) (lf 68725987057755)) (node (lf 8121131109) (lf 5903624714399380570126) (lf 8121131109) (lf 8121131109))) (node (node (lf 88521223348365) (lf 900805696709787676) (lf 8707908134668730171440) (lf 88521223348365)) (node (lf 17114325179) (lf 9298113862040845713436) (lf 17114325179) (lf 17114325179)) (node (lf 70925010313297) (lf 12013928496) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304224768237) (lf 8117459183229922230286) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 1008894837821505688) (lf 1135014320024813612) (lf 1153042459476590672) (lf 1008894837821505688)) (node (lf 7047094345) (lf 1117018059967332392) (lf 7047094345) (lf 7047094345)) (node (lf 66527500755045) (lf 1112519964609069148) (lf 66527500755045) (lf 66527500755045)) (node (lf 1157564758855778496) (lf 130851816718356) (lf 1157564758855778496) (lf 1157564758855778496))))) (node (node (node (node (lf 155655) (lf 3326223) (lf 8781695095570539806740) (lf 155655)) (node (lf 99517413499043) (lf 1026919680415924276) (lf 99517413499043) (lf 99517413499043)) (node (lf 1794187) (lf 9372062976718496792620) (lf 1794187) (lf 1794187)) (node (lf 136904835916005) (lf 8707502790911056789516) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 927828394254614662) (lf 3342663) (lf 122056528871456) (lf 927828394254614662)) (node (lf 131404458762415) (lf 1026943873429831776) (lf 131404458762415) (lf 131404458762415)) (node (lf 1108007568553853078) (lf 1135030259722092640) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 62129856946281) (lf 108861046964236) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 2214797333) (lf 3449251) (lf 1071946878650286116) (lf 2214797333)) (node (lf 1368215) (lf 1144000075715117084) (lf 1368215) (lf 1368215)) (node (lf 139103053717661) (lf 990890334245060628) (lf 139103053717661) (lf 139103053717661)) (node (lf 991351) (lf 720654010268516366) (lf 991351) (lf 991351))) (node (node (lf 105014166282395) (lf 837756401438113822) (lf 15570108496) (lf 105014166282395)) (node (lf 869299194036617376) (lf 1134992876326748188) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15772442787) (lf 16577691740) (lf 15772442787) (lf 15772442787)) (node (lf 141304358887615) (lf 6493947549655459119124) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1597603) (lf 3178789) (lf 7305703371390492999706) (lf 1597603)) (node (lf 15503581351) (lf 1135014320964337722) (lf 15503581351) (lf 15503581351)) (node (lf 7449731087) (lf 1116994970223247418) (lf 7449731087) (lf 7449731087)) (node (lf 15906726115) (lf 9445399575458545303564) (lf 15906726115) (lf 15906726115))) (node (node (lf 1543675923) (lf 3227993) (lf 990879885126402080) (lf 1543675923)) (node (lf 62126769446959) (lf 1117018065000661092) (lf 62126769446959) (lf 62126769446959)) (node (lf 8120967193) (lf 806225706555179020) (lf 8120967193) (lf 8120967193)) (node (lf 70926084153393) (lf 891789697402585100) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 10404368998033204142098) (lf 3309953) (lf 127555160834096) (lf 10404368998033204142098)) (node (lf 16711622837) (lf 8486285986010308657180) (lf 16711622837) (lf 16711622837)) (node (lf 105784551419033653416149022) (lf 1062947928685772826) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 1121531563521933496) (lf 8781388847497343172622) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 8191210140627843104918) (lf 107215269134376) (lf 140753327095916) (lf 8191210140627843104918)) (node (lf 11953940559313576148996) (lf 1116979577060458526) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 134706081112293) (lf 122057803939908) (lf 134706081112293) (lf 134706081112293)) (node (lf 70927023808577) (lf 8781370836397368541204) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 10134610055) (lf 3522863) (lf 990876586591420442) (lf 10134610055)) (node (lf 1342130966965370914) (lf 1135012668542779456) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 6107603027) (lf 1026930673720262728) (lf 6107603027) (lf 6107603027)) (node (lf 13429788193594314358828) (lf 87970325725196) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 83418980732527781374738436) (lf 3457381) (lf 8781695102167609573408) (lf 83418980732527781374738436)) (node (lf 483379) (lf 1135043454868357240) (lf 483379) (lf 483379)) (node (lf 14967087323) (lf 891811141905858572) (lf 14967087323) (lf 14967087323)) (node (lf 2023651) (lf 8781641047976964751372) (lf 2023651) (lf 2023651))) (node (node (lf 51129237069845) (lf 1144021517937393688) (lf 999895880608383024) (lf 51129237069845)) (node (lf 8523358271) (lf 7822284264148849655836) (lf 8523358271) (lf 8523358271)) (node (lf 53332690051153) (lf 806241101328810020) (lf 53332690051153) (lf 53332690051153)) (node (lf 16846119099) (lf 127552879132686) (lf 16846119099) (lf 16846119099))) (node (node (lf 87046201075363972919820312) (lf 139651063988264) (lf 1153049056546455620) (lf 87046201075363972919820312)) (node (lf 8486466154191170060422) (lf 1026937269984591912) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131407277777095) (lf 127555362160720) (lf 131407277777095) (lf 131407277777095)) (node (lf 141304359002337) (lf 8191147083631627206676) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1206988891270258692) (lf 3375425) (lf 8707601881097975398432) (lf 1206988891270258692)) (node (lf 96768634421388) (lf 1035944475614822484) (lf 96768634421388) (lf 96768634421388)) (node (lf 134155184283858) (lf 1135023662652325972) (lf 134155184283858) (lf 134155184283858)) (node (lf 69826572574767) (lf 8191093036038052151308) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1237015) (lf 3309935) (lf 122056797306916) (lf 1237015)) (node (lf 1098977826827436180) (lf 7895918118056491204636) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 68725987057749) (lf 12013649934) (lf 68725987057749) (lf 68725987057749)) (node (lf 8389566549) (lf 666610814739972110) (lf 8389566549) (lf 8389566549))) (node (node (lf 720662262378037388) (lf 963877533110681628) (lf 655428) (lf 720662262378037388)) (node (lf 1581121) (lf 9150548916650155622428) (lf 1581121) (lf 1581121)) (node (lf 6510223393) (lf 98418102501424) (lf 6510223393) (lf 6510223393)) (node (lf 141304224719069) (lf 8781541969884674048014) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1335331) (lf 878307492130979886) (lf 1062977062656868432) (lf 1335331)) (node (lf 745551) (lf 138546787516456) (lf 745551) (lf 745551)) (node (lf 62129454243881) (lf 1112519965414375528) (lf 62129454243881) (lf 62129454243881)) (node (lf 3227907) (lf 999880487445495828) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 548883) (lf 3277077) (lf 87971265249306) (lf 548883)) (node (lf 98967590576290) (lf 1116999922052169780) (lf 98967590576290) (lf 98967590576290)) (node (lf 14832738445) (lf 9298113871936450363438) (lf 14832738445) (lf 14832738445)) (node (lf 136355080093924) (lf 5903624713299868942348) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 2214715405) (lf 3260747) (lf 140748226822176) (lf 2214715405)) (node (lf 855780697969049742) (lf 123158389456992) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 8120885333) (lf 1035953266137808996) (lf 8120885333) (lf 8120885333)) (node (lf 70926084202601) (lf 127552744914956) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 10805780629) (lf 3219847) (lf 8781641061171104284708) (lf 10805780629)) (node (lf 1515577) (lf 8264916049926136627228) (lf 1515577) (lf 1515577)) (node (lf 9298167940976811278492) (lf 1112518860265586708) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 2040055) (lf 8560009904213916385294) (lf 2040055) (lf 2040055))) (node (node (lf 105014166282383) (lf 1008913529518686238) (lf 122060555403356) (lf 105014166282383)) (node (lf 9445602264933327044768) (lf 9372080982320913285148) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 59930430971973) (lf 15839158380) (lf 59930430971973) (lf 59930430971973)) (node (lf 9445881521099734106334) (lf 8117261028144852451348) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 4630618117) (lf 3375401) (lf 8707655920994969059354) (lf 4630618117)) (node (lf 10920724719606218145828) (lf 954870336271843392) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 16040845519) (lf 9150593972437638709312) (lf 16040845519) (lf 16040845519)) (node (lf 1941613) (lf 84671790792716) (lf 1941613) (lf 1941613))) (node (node (lf 10134659219) (lf 3195229) (lf 1071944679627030560) (lf 10134659219)) (node (lf 4362477609) (lf 1144039662764933220) (lf 4362477609) (lf 4362477609)) (node (lf 12691900401952093700120) (lf 806232303625043980) (lf 12691900401952093700120) (lf 12691900401952093700120)) (node (lf 111225898279995991999184944) (lf 8707754992490189996044) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 102815008776339) (lf 107212584583192) (lf 891809487940780080) (lf 102815008776339)) (node (lf 1116998273120764056) (lf 9371729701549977747484) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 123710025162911) (lf 10738393120) (lf 123710025162911) (lf 123710025162911)) (node (lf 8389615675) (lf 792711605111881742) (lf 8389615675) (lf 8389615675))) (node (node (lf 1318945) (lf 117660831105064) (lf 120952453726276) (lf 1318945)) (node (lf 56630687899719) (lf 1035922479140667432) (lf 56630687899719) (lf 56630687899719)) (node (lf 1099008067021611234) (lf 135805524607044) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 70926889590897) (lf 738671708118220820) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 13356032135) (lf 3473717) (lf 8707854079378573721626) (lf 13356032135)) (node (lf 7315267629) (lf 954873085252239432) (lf 7315267629) (lf 7315267629)) (node (lf 14698602707) (lf 1117002666804641864) (lf 14698602707) (lf 14698602707)) (node (lf 139104127393965) (lf 8117288045344570212364) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 86321931657363) (lf 3424615) (lf 792723698934480932) (lf 86321931657363)) (node (lf 1466515) (lf 1144052856904466556) (lf 1466515) (lf 1466515)) (node (lf 14967070931) (lf 990890333708189708) (lf 14967070931) (lf 14967070931)) (node (lf 2056403) (lf 8781650055176219508748) (lf 2056403) (lf 2056403))) (node (node (lf 51129505521677) (lf 85771235426332) (lf 1153018270220681264) (lf 51129505521677)) (node (lf 8523341871) (lf 7822320292945868685340) (lf 8523341871) (lf 8523341871)) (node (lf 8657838175) (lf 98417297096740) (lf 8657838175) (lf 8657838175)) (node (lf 68727732019293) (lf 891790796243107854) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 106113677910169) (lf 954870334929666092) (lf 1062958370958999622) (lf 106113677910169)) (node (lf 4899528773) (lf 117655261069352) (lf 4899528773) (lf 4899528773)) (node (lf 131407143297191) (lf 130853897093200) (lf 131407143297191) (lf 131407143297191)) (node (lf 141304358772929) (lf 9445525680646158417940) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 112161729912970) (lf 3547567) (lf 792721499911225376) (lf 112161729912970)) (node (lf 1433647) (lf 1135023663659057236) (lf 1433647) (lf 1433647)) (node (lf 134155184283796) (lf 1008923971792142422) (lf 134155184283796) (lf 134155184283796)) (node (lf 110620845065368920025317422) (lf 9445471633052583362572) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5838725143) (lf 3457393) (lf 140748495257636) (lf 5838725143)) (node (lf 93696104730989123072213014) (lf 9150296715071022415900) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 12839492374438441861204) (lf 1112497969141694478) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 7852433461) (lf 8707529813608332689422) (lf 7852433461) (lf 7852433461))) (node (node (lf 990879889489035404) (lf 1035935127148740636) (lf 15838576708) (lf 990879889489035404)) (node (lf 11806492703664705568816) (lf 9150593952646429409308) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 141302345490593) (lf 999897535378866224) (lf 141302345490593) (lf 141302345490593)) (node (lf 1153060609606975724) (lf 1044913185855504398) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 15235063971) (lf 1026916381881040942) (lf 8707863122861712195676) (lf 15235063971)) (node (lf 1695949) (lf 8265096202707324796972) (lf 1695949) (lf 1695949)) (node (lf 66528037642341) (lf 5460875833932270125068) (lf 66528037642341) (lf 66528037642341)) (node (lf 3547567) (lf 990873288056635412) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204359) (lf 3195163) (lf 6493992588950267789338) (lf 1204359)) (node (lf 1368103) (lf 954870335869190202) (lf 1368103) (lf 1368103)) (node (lf 6376005711) (lf 8265096207105371308084) (lf 6376005711) (lf 6376005711)) (node (lf 1925227) (lf 666609715228344332) (lf 1925227) (lf 1925227))) (node (node (lf 5436088335) (lf 3211601) (lf 999887084515262496) (lf 5436088335)) (node (lf 1071961176664227982) (lf 1135030264486920288) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8120885321) (lf 9298276032309361573990) (lf 8120885321) (lf 8120885321)) (node (lf 62129856716849) (lf 891789696731480076) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 828750302635278484) (lf 3441021) (lf 9445732855025110859812) (lf 828750302635278484)) (node (lf 8120639541) (lf 9297933718055750565916) (lf 8120639541) (lf 8120639541)) (node (lf 53332690034775) (lf 12013748250) (lf 53332690034775) (lf 53332690034775)) (node (lf 2039929) (lf 90169483231246) (lf 2039929) (lf 2039929))) (node (node (lf 122606218076311) (lf 1116999920575774750) (lf 140752253354076) (lf 122606218076311)) (node (lf 680003) (lf 1116979577059868702) (lf 680003) (lf 680003)) (node (lf 59930162274341) (lf 16577839214) (lf 59930162274341) (lf 59930162274341)) (node (lf 9408965512754617893054) (lf 6493974571253223391252) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1105927) (lf 3522857) (lf 10335420442) (lf 1105927)) (node (lf 10920940896786848227366) (lf 1026926277485690944) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 5436465225) (lf 1116998268758130752) (lf 5436465225) (lf 5436465225)) (node (lf 68727060930661) (lf 8117261023746805940236) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 14161240211) (lf 3162463) (lf 8707854082677108604960) (lf 14161240211)) (node (lf 106114751783085) (lf 1117019164512288870) (lf 106114751783085) (lf 106114751783085)) (node (lf 6376104027) (lf 806241099718197260) (lf 6376104027) (lf 6376104027)) (node (lf 958563) (lf 999876089399083020) (lf 958563) (lf 958563))) (node (node (lf 8043618172539944263818) (lf 954870333587488792) (lf 1044931877553078320) (lf 8043618172539944263818)) (node (lf 104466155454618) (lf 9150395794262824747036) (lf 104466155454618) (lf 104466155454618)) (node (lf 9371954918371161194702) (lf 135800424103968) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 17114833147) (lf 8707655914397899292686) (lf 17114833147) (lf 17114833147))) (node (node (lf 4362346527) (lf 125357412614184) (lf 130849266335812) (lf 4362346527)) (node (lf 98531217821735768159698950) (lf 1008908577555300392) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1099008067021611172) (lf 108863664291910) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 70926889525313) (lf 8707601874500905631764) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 1638534) (lf 3424567) (lf 6493992592248802672672) (lf 1638534)) (node (lf 26941055082509) (lf 109964249923656) (lf 26941055082509) (lf 26941055082509)) (node (lf 1744981) (lf 9150548947436481200212) (lf 1744981) (lf 1744981)) (node (lf 1135037413930401964) (lf 8781370831999322030092) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 99516339658901) (lf 3195245) (lf 8191147092427720228900) (lf 99516339658901)) (node (lf 11363716797751741530132) (lf 8265096191712208519192) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 16846119067) (lf 1112516660705427468) (lf 16846119067) (lf 16846119067)) (node (lf 1728691) (lf 9445777877827245113356) (lf 1728691) (lf 1728691))) (node (node (lf 121506840682651) (lf 878300893853155356) (lf 8781641067768174051376) (lf 121506840682651)) (node (lf 12953575583) (lf 8265096193911231774748) (lf 12953575583) (lf 12953575583)) (node (lf 70925010329633) (lf 999897534573559844) (lf 70925010329633) (lf 70925010329633)) (node (lf 14020102025499227619436) (lf 1044913185855406094) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 123705863938201) (lf 1026927928967725100) (lf 8781650087062056714310) (lf 123705863938201)) (node (lf 7047028807) (lf 1117015860944044072) (lf 7047028807) (lf 7047028807)) (node (lf 9076870068535266164902) (lf 1044956071842349148) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 141303956119745) (lf 120956211920916) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 3154239495) (lf 3260741) (lf 8191147090228696973344) (lf 3154239495)) (node (lf 3154436111) (lf 1026938372113596502) (lf 3154436111) (lf 3154436111)) (node (lf 6376054807) (lf 9150621006130030886998) (lf 6376054807) (lf 6376054807)) (node (lf 131407411994799) (lf 792710505600253964) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 14429659287) (lf 3391859) (lf 1044925280483311652) (lf 14429659287)) (node (lf 1515671) (lf 864776894657396764) (lf 1515671) (lf 1515671)) (node (lf 123709890978005) (lf 1112516660839645198) (lf 123709890978005) (lf 123709890978005)) (node (lf 16712114357) (lf 6493947546356924235790) (lf 16712114357) (lf 16712114357))) (node (node (lf 52229017165847) (lf 1116999920441557020) (lf 120959567364166) (lf 52229017165847)) (node (lf 11806492703664302850080) (lf 1026906484464451612) (lf 11806492703664302850080) (lf 11806492703664302850080)) (node (lf 1153045214564941984) (lf 1466436) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1153060609204256988) (lf 8707854072781503954958) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 29140078338083) (lf 1116999921649516590) (lf 8781713149551467921500) (lf 29140078338083)) (node (lf 1679499) (lf 9150593961442522431532) (lf 1679499) (lf 1679499)) (node (lf 66527500738601) (lf 6493893502061884063756) (lf 66527500738601) (lf 66527500738601)) (node (lf 3195149) (lf 8191345242015231868948) (lf 3195149) (lf 3195149)))))) (node (node (node (node (node (lf 155653) (lf 3162383) (lf 8781650059574266019860) (lf 155653)) (node (lf 88253503491431971867082756) (lf 954870335466537012) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1794243) (lf 1035922479812231212) (lf 1794243) (lf 1794243)) (node (lf 66527500509225) (lf 8117206980551277395980) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 113811198697607) (lf 3227975) (lf 108862389141536) (lf 113811198697607)) (node (lf 97318524477583) (lf 1135024766928781398) (lf 97318524477583) (lf 97318524477583)) (node (lf 1108007568553951430) (lf 1035951067114553440) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1076488969238724782) (lf 8781442889593360089100) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 14429642887) (lf 3375481) (lf 990882084149657636) (lf 14429642887)) (node (lf 1564839) (lf 85769423487004) (lf 1564839) (lf 1564839)) (node (lf 123709890928797) (lf 16577101844) (lf 123709890928797) (lf 123709890928797)) (node (lf 16443547829) (lf 6051252710184853962766) (lf 16443547829) (lf 16443547829))) (node (node (lf 86441664369572614550765582) (lf 783713205909569566) (lf 140750776959046) (lf 86441664369572614550765582)) (node (lf 141300197695665) (lf 9150620974244193681436) (lf 141300197695665) (lf 141300197695665)) (node (lf 15504023779) (lf 974928) (lf 15504023779) (lf 15504023779)) (node (lf 115457138711701987074490430) (lf 9445732842930482954254) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 1597579) (lf 3440927) (lf 8707601877799440515098) (lf 1597579)) (node (lf 11745419427) (lf 1035935129162006586) (lf 11745419427) (lf 11745419427)) (node (lf 5302181903) (lf 954865383100809274) (lf 5302181903) (lf 5302181903)) (node (lf 876643) (lf 8559955859918876213260) (lf 876643) (lf 876643))) (node (node (lf 5436219425) (lf 3408215) (lf 891800692518862880) (lf 5436219425)) (node (lf 3288719401) (lf 125353654616164) (lf 3288719401) (lf 3288719401)) (node (lf 8120868937) (lf 16576446515) (lf 8120868937) (lf 8120868937)) (node (lf 70926084186161) (lf 1062926485121695756) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 32437673615379) (lf 3441023) (lf 11811815472) (lf 32437673615379)) (node (lf 8120639529) (lf 7895990175650529263644) (lf 8120639529) (lf 8120639529)) (node (lf 69825364451415) (lf 1112510064575086618) (lf 69825364451415) (lf 69825364451415)) (node (lf 1153058410315284712) (lf 8191093037137563779086) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 122608365592719) (lf 107214061027368) (lf 129757942218856) (lf 122608365592719)) (node (lf 55531042054213) (lf 8412724190796216795166) (lf 55531042054213) (lf 55531042054213)) (node (lf 130307766132963) (lf 12013142084) (lf 130307766132963) (lf 130307766132963)) (node (lf 70927023841345) (lf 8191075026037589147668) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 1237127) (lf 3309867) (lf 130852219371546) (lf 1237127)) (node (lf 1342130966160048162) (lf 107215269527616) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 12396716473473078771784) (lf 9372081002112122585152) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 13429734148749317144620) (lf 9445426597056309575692) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 46731190542357) (lf 3514795) (lf 8781650066171335786528) (lf 46731190542357)) (node (lf 12886352046) (lf 138551552344176) (lf 12886352046) (lf 12886352046)) (node (lf 8255168603) (lf 98415686483980) (lf 8255168603) (lf 8255168603)) (node (lf 2007251) (lf 8191345237617185357836) (lf 2007251) (lf 2007251))) (node (node (lf 18143888236557) (lf 107212585173016) (lf 8707755012281399296048) (lf 18143888236557)) (node (lf 4362592315) (lf 837755300114546716) (lf 4362592315) (lf 4362592315)) (node (lf 9371950412022486253726) (lf 1062947929088426016) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 17114816731) (lf 9530114062) (lf 17114816731) (lf 17114816731))) (node (node (lf 4362346521) (lf 136348770959400) (lf 1153043558988234820) (lf 4362346521)) (node (lf 8486466157489772093634) (lf 1117002666804314152) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 108203214755541699262988326) (lf 1071965574978715718) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 70926084087873) (lf 7305703368091958116372) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 1269899) (lf 3440955) (lf 8117306070738196004896) (lf 1269899)) (node (lf 130304007577765) (lf 1008922877850550356) (lf 130304007577765) (lf 130304007577765)) (node (lf 51132995510293) (lf 9150593983432754987092) (lf 51132995510293) (lf 51132995510293)) (node (lf 69826572574827) (lf 7305649320498383061004) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 954862087250813074) (lf 3162479) (lf 108862657576996) (lf 954862087250813074)) (node (lf 1098979476296319140) (lf 6420178592157042720796) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 68725718605909) (lf 1153057303689166860) (lf 68725718605909) (lf 68725718605909)) (node (lf 8121131093) (lf 6051198666989325418510) (lf 8121131093) (lf 8121131093))) (node (node (lf 121506840682645) (lf 954848892238331932) (lf 8781695110963702595632) (lf 121506840682645)) (node (lf 12819226783) (lf 9371900838335818137628) (lf 12819226783) (lf 12819226783)) (node (lf 53332555735073) (lf 16577331248) (lf 53332555735073) (lf 53332555735073)) (node (lf 141304224768221) (lf 8191246159524894654478) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 1008911880453079196) (lf 1144021519279570988) (lf 1062971565098647632) (lf 1008911880453079196)) (node (lf 15638012103) (lf 126451354222632) (lf 15638012103) (lf 15638012103)) (node (lf 57731273498665) (lf 1044957171353976926) (lf 57731273498665) (lf 57731273498665)) (node (lf 1157563659344150720) (lf 140747421515796) (lf 1157563659344150720) (lf 1157563659344150720))))) (node (node (node (node (lf 286727) (lf 3457297) (lf 8781713109969049321492) (lf 286727)) (node (lf 125905692565667) (lf 1026927929504596020) (lf 125905692565667) (lf 125905692565667)) (node (lf 1925259) (lf 8265042160611307880494) (lf 1925259) (lf 1925259)) (node (lf 128108608659657) (lf 8781289767206029213708) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 927837190347636870) (lf 3162443) (lf 127554087092256) (lf 927837190347636870)) (node (lf 131403519221903) (lf 1035951072684589152) (lf 131403519221903) (lf 131403519221903)) (node (lf 9076798001593970114710) (lf 1144037459111051360) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 70926084202605) (lf 9395896332) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 88520954929301) (lf 3473785) (lf 1153011673150914596) (lf 88520954929301)) (node (lf 2023591) (lf 6420241642551826022428) (lf 2023591) (lf 2023591)) (node (lf 9298167940976811344076) (lf 1112510064172433428) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 1040503) (lf 720654011073822734) (lf 1040503) (lf 1040503))) (node (node (lf 122606352326811) (lf 878307491057238046) (lf 15838576720) (lf 122606352326811)) (node (lf 1153027620231119024) (lf 1144000075715706908) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 8634112179769926238370) (lf 14899634270) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 141304358756543) (lf 84672327663636) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 873787397950750854) (lf 3227941) (lf 8117360110635189665818) (lf 873787397950750854)) (node (lf 15503515783) (lf 1144021520219095098) (lf 15503515783) (lf 15503515783)) (node (lf 14966972615) (lf 954868681635692608) (lf 14966972615) (lf 14966972615)) (node (lf 16846266603) (lf 5903651734897633214476) (lf 16846266603) (lf 16846266603))) (node (node (lf 1812111379) (lf 3277145) (lf 999887084515360800) (lf 1812111379)) (node (lf 7583703087) (lf 1135032459752079460) (lf 7583703087) (lf 7583703087)) (node (lf 12691900407449786155080) (lf 1112470481216372748) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 62129454063665) (lf 8117459182130410602508) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 87421711769747) (lf 125353654517827) (lf 129754184122416) (lf 87421711769747)) (node (lf 12953526425) (lf 783712104586002460) (lf 12953526425) (lf 12953526425)) (node (lf 105785658228184424664121374) (lf 806234503990509600) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 1153058410315186360) (lf 96766553096206) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 8191210140627843104910) (lf 109960491499560) (lf 140753461313646) (lf 8191210140627843104910)) (node (lf 97926681115941660810297348) (lf 1144001175227334686) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 130307766132901) (lf 135804584968260) (lf 130307766132901) (lf 130307766132901)) (node (lf 70927023743073) (lf 6493992585651732906004) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 11208351879) (lf 3375413) (lf 1044919782925271066) (lf 11208351879)) (node (lf 1417261) (lf 1135014321366990912) (lf 1417261) (lf 1417261)) (node (lf 14430150867) (lf 9150611991234194735176) (lf 14430150867) (lf 14430150867)) (node (lf 139104127639725) (lf 720652910756888588) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 83418980840614172431630340) (lf 3539301) (lf 8781713116566119088160) (lf 83418980840614172431630340)) (node (lf 1482931) (lf 1135043458626453624) (lf 1482931) (lf 1482931)) (node (lf 14832853203) (lf 1112497969007476748) (lf 14832853203) (lf 14832853203)) (node (lf 2023635) (lf 9445723834631716569100) (lf 2023635) (lf 2023635))) (node (node (lf 51129237069837) (lf 711654512359882780) (lf 1044931877553176624) (lf 51129237069837)) (node (lf 4228341807) (lf 8265006121918684200988) (lf 4228341807) (lf 4228341807)) (node (lf 70925010329693) (lf 1112485875990003748) (lf 70925010329693) (lf 70925010329693)) (node (lf 9372081034554964132026) (lf 129751902421006) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 88521357631641) (lf 810742500255236140) (lf 1071986461069115460) (lf 88521357631641)) (node (lf 8486466157489704943750) (lf 1117009263874179112) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407277777063) (lf 135805256138832) (lf 131407277777063) (lf 131407277777063)) (node (lf 141304359002305) (lf 8560081965106489327636) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 112711552966797) (lf 3408193) (lf 8781388857392947822624) (lf 112711552966797)) (node (lf 129754184655012) (lf 116561319690324) (lf 129754184655012) (lf 129754184655012)) (node (lf 120960574963860) (lf 9298276022413756923988) (lf 120960574963860) (lf 120960574963860)) (node (lf 69826438324327) (lf 8560027917512914272268) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 2080579607) (lf 3342703) (lf 127554355527716) (lf 2080579607)) (node (lf 516153) (lf 8264852999531353325596) (lf 516153) (lf 516153)) (node (lf 53332555767837) (lf 16577052686) (lf 53332555767837) (lf 53332555767837)) (node (lf 8389566517) (lf 666610815545278478) (lf 8389566517) (lf 8389566517))) (node (node (lf 990879889489084564) (lf 1008892087766876188) (lf 14764703812) (lf 990879889489084564)) (node (lf 70922862534689) (lf 9371909845535072895004) (lf 70922862534689) (lf 70922862534689)) (node (lf 70925010214945) (lf 135801497845808) (lf 70925010214945) (lf 70925010214945)) (node (lf 141304224653533) (lf 9445624756539425865742) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 303139) (lf 954870335063883822) (lf 1071984262045827152) (lf 303139)) (node (lf 876623) (lf 139646433361960) (lf 876623) (lf 876623)) (node (lf 66527500755017) (lf 1071986465699643500) (lf 66527500755017) (lf 66527500755017)) (node (lf 3293443) (lf 1071938082557165588) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 548899) (lf 3293461) (lf 7305631313796454940698) (lf 548899)) (node (lf 125355869642914) (lf 1135014320561684532) (lf 125355869642914) (lf 125355869642914)) (node (lf 15906480269) (lf 1008901981559586862) (lf 15906480269) (lf 15906480269)) (node (lf 128108541542600) (lf 6051198665889813790732) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 3288457229) (lf 3293515) (lf 891800691847757856) (lf 3288457229)) (node (lf 1071961176731410598) (lf 1117015862219309152) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 5839167513) (lf 9150621013826612281444) (lf 5839167513) (lf 5839167513)) (node (lf 62129856913489) (lf 129751768203276) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 101715631349909) (lf 3375485) (lf 8560289139485441769508) (lf 101715631349909)) (node (lf 4362543157) (lf 8412490002516081475612) (lf 4362543157) (lf 4362543157)) (node (lf 9298154428528259072156) (lf 1071955127537877012) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 2089207) (lf 8707583856803861233678) (lf 2089207) (lf 2089207))) (node (node (lf 122606352326799) (lf 1026907585788018718) (lf 127558113624156) (lf 122606352326799)) (node (lf 1153027619828400288) (lf 954849988058611742) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 59930430971941) (lf 16577822828) (lf 59930430971941) (lf 59930430971941)) (node (lf 9445881521099734106302) (lf 8191048004439824875540) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 2483200005) (lf 3408169) (lf 8781442897289941483546) (lf 2483200005)) (node (lf 89464347826477860678582308) (lf 963877535526600768) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 14966972559) (lf 9298167925027583557696) (lf 14966972559) (lf 14966972559)) (node (lf 62129722712165) (lf 693631312992616460) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 10403094675) (lf 3244381) (lf 1153009474127659040) (lf 10403094675)) (node (lf 62126769446953) (lf 126453166243942) (lf 62126769446953) (lf 62126769446953)) (node (lf 12691900407449786056728) (lf 1112477078286237708) (lf 12691900407449786056728) (lf 12691900407449786056728)) (node (lf 111225344864161882050265136) (lf 8781541968785162420236) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 120409073901723) (lf 878297595049787416) (lf 96762392510512) (lf 120409073901723)) (node (lf 1531963) (lf 7822230220953321111580) (lf 1531963) (lf 1531963)) (node (lf 140202833862815) (lf 16577200160) (lf 140202833862815) (lf 140202833862815)) (node (lf 8523833435) (lf 8117360104038119899150) (lf 8523833435) (lf 8523833435))) (node (node (lf 2214846493) (lf 123154631229480) (lf 122052099571780) (lf 2214846493)) (node (lf 98531217821735768226848834) (lf 94565516541992) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1062977070778040484) (lf 130853897093188) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 70926889590881) (lf 8117306064141126238228) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 13490135175) (lf 3522869) (lf 8707863086577828479002) (lf 13490135175)) (node (lf 3020201997) (lf 1008916277022687304) (lf 3020201997) (lf 3020201997)) (node (lf 14430134419) (lf 8265105231896812109908) (lf 14430134419) (lf 14430134419)) (node (lf 1135037413930598604) (lf 8191075021639542636556) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 99516071190675) (lf 3539303) (lf 7305703376888051138596) (lf 99516071190675)) (node (lf 1482805) (lf 8264843990133075312664) (lf 1482805) (lf 1482805)) (node (lf 16846151899) (lf 999897532962947084) (lf 16846151899) (lf 16846151899)) (node (lf 2056371) (lf 9445732841830971326476) (lf 2056371) (lf 2056371))) (node (node (lf 51129237020685) (lf 107212853018652) (lf 8191345257408394657840) (lf 51129237020685)) (node (lf 8523341855) (lf 8265042150715703230492) (lf 8523341855) (lf 8523341855)) (node (lf 6510338081) (lf 891811143516471332) (lf 6510338081) (lf 6510338081)) (node (lf 70926889492573) (lf 78070694838286) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 123705863954585) (lf 963877534184423468) (lf 1071965570347958342) (lf 123705863954585)) (node (lf 57729259987013) (lf 1117010363385823272) (lf 57729259987013) (lf 57729259987013)) (node (lf 9076870068535266394310) (lf 135805658841168) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 141304224751841) (lf 9932668948) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 918828892453707914) (lf 3178821) (lf 7305703374689027883040) (lf 918828892453707914)) (node (lf 3288719375) (lf 1135023667417153620) (lf 3288719375) (lf 3288719375)) (node (lf 1761367) (lf 9150593984532266614870) (lf 1761367) (lf 1761367)) (node (lf 110621361578709332567638062) (lf 96766418878476) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 10268893331) (lf 3482023) (lf 891802890871013412) (lf 10268893331)) (node (lf 1515699) (lf 9371657643955939688476) (lf 1515699) (lf 1515699)) (node (lf 12839366271999406669852) (lf 98415820800014) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16980582645) (lf 8781316789903305113614) (lf 16980582645) (lf 16980582645))) (node (node (lf 1302559) (lf 85771236016156) (lf 15972810820) (lf 1302559)) (node (lf 11806492703664705568800) (lf 9298167905236374257692) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 141302345474209) (lf 1112511165563125808) (lf 141302345474209) (lf 141302345474209)) (node (lf 1153060609606975708) (lf 1062927584633421838) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 15235080355) (lf 1026927929101942830) (lf 8781650099156684619868) (lf 15235080355)) (node (lf 1679555) (lf 963864885774172204) (lf 1679555) (lf 1679555)) (node (lf 62129454227529) (lf 5682236762817187397644) (lf 62129454227529) (lf 62129454227529)) (node (lf 3358983) (lf 999880487445594132) (lf 3358983) (lf 3358983))))) (node (node (node (node (lf 1335431) (lf 3244315) (lf 90170288537626) (lf 1335431)) (node (lf 3154452519) (lf 963877535123947578) (lf 3154452519) (lf 3154452519)) (node (lf 7449747535) (lf 8412670159695316156468) (lf 7449747535) (lf 7449747535)) (node (lf 7449976939) (lf 7305577262904345001996) (lf 7449976939) (lf 7449976939))) (node (node (lf 5436219407) (lf 3244369) (lf 1044923081460056096) (lf 5436219407)) (node (lf 1450033) (lf 1144037459983581280) (lf 1450033) (lf 1450033)) (node (lf 8120885273) (lf 1135043453861691504) (lf 8120885273) (lf 8120885273)) (node (lf 70926084186217) (lf 76971183210508) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1269787) (lf 3539325) (lf 8781713118765142343716) (lf 1269787)) (node (lf 4362543145) (lf 9371720694350722990108) (lf 4362543145) (lf 4362543145)) (node (lf 69825498701915) (lf 16577151002) (lf 69825498701915) (lf 69825498701915)) (node (lf 8658034793) (lf 738668408778031118) (lf 8658034793) (lf 8658034793))) (node (node (lf 105014032031887) (lf 1135014319085289502) (lf 127558247841886) (lf 105014032031887)) (node (lf 811075) (lf 8265096195010743402526) (lf 811075) (lf 811075)) (node (lf 64328208785445) (lf 17181335680) (lf 64328208785445) (lf 64328208785445)) (node (lf 2105473) (lf 87970862596116) (lf 2105473) (lf 2105473)))) (node (node (node (lf 4764852231) (lf 3162411) (lf 120956614574106) (lf 4764852231)) (node (lf 10920940896786848227364) (lf 1026927930309902400) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 7583965263) (lf 1135012667536048192) (lf 7583965263) (lf 7583965263)) (node (lf 62129722662957) (lf 8191048000041778364428) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 7748434236364146507923) (lf 3211615) (lf 8781641058972081029152) (lf 7748434236364146507923)) (node (lf 105564995961004) (lf 1135033563021803622) (lf 105564995961004) (lf 105564995961004)) (node (lf 6241869907) (lf 1112485874379390988) (lf 6241869907) (lf 6241869907)) (node (lf 111830139851395718072385586) (lf 1044912086343876620) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 8043618171440365453450) (lf 963877532842246168) (lf 1071953475719954480) (lf 8043618171440365453450)) (node (lf 137451705688242) (lf 9297969746852769595420) (lf 137451705688242) (lf 137451705688242)) (node (lf 8265145767599913156766) (lf 990879885126164512) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 16980599019) (lf 8781442890692871716878) (lf 16980599019) (lf 16980599019))) (node (node (lf 6509830175) (lf 126453166161960) (lf 140746078945348) (lf 6509830175)) (node (lf 127007486189767) (lf 1116994970222805032) (lf 127007486189767) (lf 127007486189767)) (node (lf 1892455) (lf 135802974240838) (lf 1892455) (lf 1892455)) (node (lf 70926889394241) (lf 8781388850795878055956) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 13423018118) (lf 3473719) (lf 90170691190816) (lf 13423018118)) (node (lf 59926672416805) (lf 1117002668079775816) (lf 59926672416805) (lf 59926672416805)) (node (lf 6241820741) (lf 9298122900026426048596) (lf 6241820741) (lf 6241820741)) (node (lf 9298226494919463764140) (lf 9445453618654073847820) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 117108525703317) (lf 3244397) (lf 8560081973902582349860) (lf 117108525703317)) (node (lf 93091568007182266614972436) (lf 9150539907251877609496) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 9224371956933029675162) (lf 1062947927746248716) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9224480056518695862450) (lf 8781713105571002810380) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 86322065875085) (lf 864776899690758172) (lf 8560289146082511536176) (lf 86322065875085)) (node (lf 17114341567) (lf 8412670146501176623132) (lf 17114341567) (lf 17114341567)) (node (lf 6510321745) (lf 1112511164757819428) (lf 6510321745) (lf 6510321745)) (node (lf 14020102025499227619420) (lf 1062927584633323534) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 123708011454621) (lf 1035935128222482476) (lf 8781713137456840015942) (lf 123708011454621)) (node (lf 5436416069) (lf 1135030259721961512) (lf 5436416069) (lf 5436416069)) (node (lf 9076870067985174806694) (lf 1062970470351863900) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 1157564759124410592) (lf 122055723565076) (lf 1157564759124410592) (lf 1157564759124410592)))) (node (node (node (lf 3154370575) (lf 3293509) (lf 8560081971703559094304) (lf 3154370575)) (node (lf 4228243471) (lf 1026938375871692886) (lf 4228243471) (lf 4228243471)) (node (lf 103367511432038389123694614) (lf 9371981935014948159574) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 140203773452463) (lf 8117360102938608271372) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10671546515) (lf 3473779) (lf 1062939679261229092) (lf 10671546515)) (node (lf 2023609) (lf 954848888546983964) (lf 2023609) (lf 2023609)) (node (lf 139103322218715) (lf 1062947927880466446) (lf 139103322218715) (lf 139103322218715)) (node (lf 16980549861) (lf 84671925010446) (lf 16980549861) (lf 16980549861))) (node (node (lf 52229017165839) (lf 1134992877333479452) (lf 122059079008326) (lf 52229017165839)) (node (lf 106115691323553) (lf 9150611967044938924060) (lf 106115691323553) (lf 106115691323553)) (node (lf 140752589668512) (lf 2023492) (lf 140752589668512) (lf 140752589668512)) (node (lf 2089087) (lf 8781641049076476379150) (lf 2089087) (lf 2089087))) (node (node (lf 29140078370853) (lf 1135014320159031342) (lf 8707908159957497610334) (lf 29140078370853)) (node (lf 1695939) (lf 9371954890327439704108) (lf 1695939) (lf 1695939)) (node (lf 57731139051561) (lf 78074720927756) (lf 57731139051561) (lf 57731139051561)) (node (lf 3244301) (lf 8707854076080038838292) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 286725) (lf 3211535) (lf 9445732846229017837588) (lf 286725)) (node (lf 88255274378863047984037892) (lf 963877534721294388) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1925315) (lf 1116987273641852972) (lf 1925315) (lf 1925315)) (node (lf 108807456308923179341512744) (lf 8190993956846249820172) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 113811198828687) (lf 3260743) (lf 10738073632) (lf 113811198828687)) (node (lf 131403519221927) (lf 1144031966183538774) (lf 131403519221927) (lf 131403519221927)) (node (lf 1108007568553951382) (lf 9298194964217533874272) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1144045712696787118) (lf 9445525676248111906828) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 7895918115861830975622) (lf 3408249) (lf 999889283538616356) (lf 7895918115861830975622)) (node (lf 1564823) (lf 1116978477548240924) (lf 1564823) (lf 1564823)) (node (lf 139103322218701) (lf 135799618699284) (lf 139103322218701) (lf 139103322218701)) (node (lf 16443416757) (lf 6493974567954688507918) (lf 16443416757) (lf 16443416757))) (node (node (lf 88521357615255) (lf 878297595452440606) (lf 14764703824) (lf 88521357615255)) (node (lf 141300197695649) (lf 9298194926834138529820) (lf 141300197695649) (lf 141300197695649)) (node (lf 15772475619) (lf 2023504) (lf 15772475619) (lf 15772475619)) (node (lf 141304358985951) (lf 8707908115977032499214) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 1335443) (lf 3277089) (lf 96767358402586) (lf 1335443)) (node (lf 15503515811) (lf 107214866874426) (lf 15503515811) (lf 15503515811)) (node (lf 7449862223) (lf 9150539925943575281722) (lf 7449862223) (lf 7449862223)) (node (lf 1007723) (lf 8707529812508821061644) (lf 1007723) (lf 1007723))) (node (node (lf 1225023082331373580) (lf 3178841) (lf 8707755003485306273824) (lf 1225023082331373580)) (node (lf 62125695688745) (lf 125357412712548) (lf 62125695688745) (lf 62125695688745)) (node (lf 8120868889) (lf 806222408020246540) (lf 8120868889) (lf 8120868889)) (node (lf 62129722499121) (lf 1071933684510654476) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 50031738707987) (lf 3473791) (lf 120958090969136) (lf 50031738707987)) (node (lf 12953526453) (lf 8264925057125391384604) (lf 12953526453) (lf 12953526453)) (node (lf 69825364418591) (lf 999897533902471194) (lf 69825364418591) (lf 69825364418591)) (node (lf 9445854497302812360888) (lf 8560027918612425900046) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 7010483411371519295630) (lf 107214463729704) (lf 140753058660456) (lf 7010483411371519295630)) (node (lf 11953940565910847266882) (lf 1008893185466564638) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 128108474425509) (lf 16576544836) (lf 128108474425509) (lf 128108474425509)) (node (lf 70927023808625) (lf 8560009907512451268628) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 1368199) (lf 3326251) (lf 140747824168986) (lf 1368199)) (node (lf 1342130966965370924) (lf 1116998270033264704) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1728595) (lf 954873079682203720) (lf 1728595) (lf 1728595)) (node (lf 13429788193594314407980) (lf 6051252709085342334988) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 46732801155093) (lf 3309923) (lf 9445732852826087604256) (lf 46732801155093)) (node (lf 12886352044) (lf 139647305891952) (lf 12886352044) (lf 12886352044)) (node (lf 6376087579) (lf 76973800456204) (lf 6376087579) (lf 6376087579)) (node (lf 2007219) (lf 8560280119092047478796) (lf 2007219) (lf 2007219))) (node (node (lf 51129505521691) (lf 1116999920173121560) (lf 8781541988576371720240) (lf 51129505521691)) (node (lf 4362592303) (lf 9150422815860589019164) (lf 4362592303) (lf 4362592303)) (node (lf 1843297) (lf 1112518861070893088) (lf 1843297) (lf 1843297)) (node (lf 17114816699) (lf 120955809267726) (lf 17114816699) (lf 17114816699))) (node (node (lf 6509830169) (lf 136352529055784) (lf 1062977062656868420) (lf 6509830169)) (node (lf 7896134315035445444742) (lf 963886874261880872) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 131407277777123) (lf 120958292295760) (lf 131407277777123) (lf 131407277777123)) (node (lf 116061638510497148659695712) (lf 792714903646765076) (lf 116061638510497148659695712) (lf 116061638510497148659695712)))) (node (node (node (lf 1155085) (lf 3522875) (lf 8191093047033168429088) (lf 1155085)) (node (lf 130304007577741) (lf 1026937272601968724) (lf 130304007577741) (lf 130304007577741)) (node (lf 121510330785941) (lf 1026937270790029396) (lf 121510330785941) (lf 121510330785941)) (node (lf 69826572574823) (lf 738667310071709708) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 954862087519248530) (lf 3211631) (lf 11006509092) (lf 954862087519248530)) (node (lf 1098979476296319124) (lf 7379409283991684235292) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 51133398294557) (lf 806241099852414990) (lf 51133398294557) (lf 51133398294557)) (node (lf 8121131061) (lf 6493920524759159963662) (lf 8121131061) (lf 8121131061))) (node (node (lf 121506840682637) (lf 954870333855924252) (lf 8781713125362212110384) (lf 121506840682637)) (node (lf 17114325167) (lf 8265105201110486532124) (lf 17114325167) (lf 17114325167)) (node (lf 70925010313249) (lf 98418102403120) (lf 70925010313249) (lf 70925010313249)) (node (lf 139105067180253) (lf 8560181040999756775438) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1008911880453079192) (lf 878300895061114926) (lf 1071978764487606352) (lf 1008911880453079192)) (node (lf 15570903238) (lf 1117019159478976552) (lf 15570903238) (lf 15570903238)) (node (lf 66528037642343) (lf 1112518865231642718) (lf 66528037642343) (lf 66528037642343)) (node (lf 3162371) (lf 81369229721620) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 548871) (lf 3178773) (lf 6051252716781923729434) (lf 548871)) (node (lf 125906229436579) (lf 1035935128759353396) (lf 125906229436579) (lf 125906229436579)) (node (lf 8634058124478226382986) (lf 8265096203806836424750) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 136904835915977) (lf 9445372553860781031436) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 927837191354310794) (lf 3195211) (lf 129753110380576) (lf 927837191354310794)) (node (lf 131403384938639) (lf 123154631360608) (lf 131403384938639) (lf 131403384938639)) (node (lf 6510272597) (lf 9298276029010826690656) (lf 6510272597) (lf 6510272597)) (node (lf 62129856946257) (lf 120955675049996) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10268893333) (lf 3539321) (lf 8191345250811324891172) (lf 10268893333)) (node (lf 2023575) (lf 6862963500321660567580) (lf 2023575) (lf 2023575)) (node (lf 8265136760400524181660) (lf 1044933529773604884) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 974951) (lf 8117288046444081840142) (lf 974951) (lf 974951))) (node (node (lf 88521357582479) (lf 954870333990141982) (lf 15972810832) (lf 88521357582479)) (node (lf 1153027620231119008) (lf 9298275991627431346204) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1876069) (lf 16577708126) (lf 1876069) (lf 1876069)) (node (lf 140204578824415) (lf 693635711039127572) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 1409392645) (lf 3309861) (lf 8191147086930162090010) (lf 1409392645)) (node (lf 1035923583015338118) (lf 900825487919087680) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16040714439) (lf 9298113881832055013440) (lf 16040714439) (lf 16040714439)) (node (lf 16040943843) (lf 6051225687487578062860) (lf 16040943843) (lf 16040943843))) (node (node (lf 5570207763) (lf 3490139) (lf 1044923081460154400) (lf 5570207763)) (node (lf 3288703017) (lf 1135032463510175844) (lf 3288703017) (lf 3288703017)) (node (lf 12691792315561036808216) (lf 806229005090111500) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 70926083956785) (lf 8191246158425383026700) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 102815008792731) (lf 702645114081869848) (lf 130853695766576) (lf 102815008792731)) (node (lf 16711688377) (lf 9150368772665060474908) (lf 16711688377) (lf 16711688377)) (node (lf 105785658228184424395685918) (lf 10737836064) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 2056315) (lf 792711604306575374) (lf 2056315) (lf 2056315))) (node (node (lf 8191210140627843072142) (lf 116557561364520) (lf 108857020432452) (lf 8191210140627843072142)) (node (lf 11953940565910645915652) (lf 9298275992726942973982) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 134705812644005) (lf 127555362160708) (lf 134705812644005) (lf 134705812644005)) (node (lf 70927023743041) (lf 90169885884436) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 13355835527) (lf 3391797) (lf 1062934181703188506) (lf 13355835527)) (node (lf 3288703013) (lf 1144019867797536832) (lf 3288703013) (lf 3288703013)) (node (lf 14698586323) (lf 1035937872975020104) (lf 14698586323) (lf 14698586323)) (node (lf 139104127590605) (lf 7305631306099873546252) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 83418980840616371454885892) (lf 3359079) (lf 9445804910420125663264) (lf 83418980840616371454885892)) (node (lf 1532083) (lf 1144050654123114616) (lf 1532083) (lf 1532083)) (node (lf 16846135515) (lf 98415686582284) (lf 16846135515) (lf 16846135515)) (node (lf 2023603) (lf 8560289126291302236172) (lf 2023603) (lf 2023603))) (node (node (lf 18143888187405) (lf 711654507528044572) (lf 1062946276331094064) (lf 18143888187405)) (node (lf 4228341791) (lf 864776897878818844) (lf 4228341791) (lf 4228341791)) (node (lf 53332690051105) (lf 12013830180) (lf 53332690051105) (lf 53332690051105)) (node (lf 2072701) (lf 130851414065166) (lf 2072701) (lf 2072701))) (node (node (lf 106113677910173) (lf 878300894926897196) (lf 999907975236288582) (lf 106113677910173)) (node (lf 1646665) (lf 1135023662652096552) (lf 1646665) (lf 1646665)) (node (lf 128108608413863) (lf 129754385449040) (lf 128108608413863) (lf 128108608413863)) (node (lf 141304358969569) (lf 8707655917696434176020) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 94568470126730) (lf 3440961) (lf 9445471644047699640352) (lf 94568470126730)) (node (lf 129754184654988) (lf 1117009265149542484) (lf 129754184654988) (lf 129754184654988)) (node (lf 134154714497172) (lf 9372081013107238862932) (lf 134154714497172) (lf 134154714497172)) (node (lf 69826438291503) (lf 8707601870102859120652) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 5838675991) (lf 3375473) (lf 129753378816036) (lf 5838675991)) (node (lf 466983) (lf 8412426952121298173980) (lf 466983) (lf 466983)) (node (lf 68725987057693) (lf 98415820701710) (lf 68725987057693) (lf 68725987057693)) (node (lf 7852564565) (lf 8117234003248553295886) (lf 7852564565) (lf 7852564565))) (node (node (lf 990879889489084556) (lf 1008913529384468508) (lf 14898937924) (lf 990879889489084556)) (node (lf 70922862469153) (lf 8412724189696705167388) (lf 70922862469153) (lf 70922862469153)) (node (lf 141302345490653) (lf 990890336124108848) (lf 141302345490653) (lf 141302345490653)) (node (lf 139104664527069) (lf 990869989521752078) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 811043) (lf 963877534318641198) (lf 1153049056546455632) (lf 811043)) (node (lf 876635) (lf 783720900679024684) (lf 876635) (lf 876635)) (node (lf 66527500754985) (lf 1112519965682810988) (lf 66527500754985) (lf 66527500754985)) (node (lf 3318163) (lf 8707754996888236507156) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 9518817198302440767492) (lf 3326229) (lf 8707583863400931000346) (lf 9518817198302440767492)) (node (lf 125356406513826) (lf 1144021519816441908) (lf 125356406513826) (lf 125356406513826)) (node (lf 1695823) (lf 1135002771931398190) (lf 1695823) (lf 1695823)) (node (lf 136355080093896) (lf 6493920523659648335884) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 5435940877) (lf 3342667) (lf 87966299488288) (lf 5435940877)) (node (lf 1071953480082833550) (lf 1117015865977405536) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 8120967255) (lf 1117018059967430756) (lf 8120967255) (lf 8120967255)) (node (lf 70926084202577) (lf 130851279847436) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 12416393365) (lf 3391869) (lf 8707863092075386617892) (lf 12416393365)) (node (lf 3825639465) (lf 774704905331245084) (lf 3825639465) (lf 3825639465)) (node (lf 9298167940976408625308) (lf 806241100657721370) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 2023655) (lf 8781370833098833657870) (lf 2023655) (lf 2023655))) (node (node (lf 122608365609119) (lf 86868935335966) (lf 129757136912476) (lf 122608365609119)) (node (lf 565315) (lf 1008893184392364062) (lf 565315) (lf 565315)) (node (lf 57731139018789) (lf 15972810803) (lf 57731139018789) (lf 57731139018789)) (node (lf 9445881521099733975230) (lf 8707556838504631844884) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 4630683653) (lf 3424553) (lf 9445525683944693301274) (lf 4630683653)) (node (lf 10920940892388331929636) (lf 1008911878976176192) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 16040714383) (lf 9371954901322555981888) (lf 16040714383) (lf 16040714383)) (node (lf 68727060930667) (lf 7305604284502109274124) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 14161191059) (lf 3277149) (lf 8191345248612301635616) (lf 14161191059)) (node (lf 7583703081) (lf 126456924340326) (lf 7583703081) (lf 7583703081)) (node (lf 12691900407449651839000) (lf 806234502648332300) (lf 12691900407449651839000) (lf 12691900407449651839000)) (node (lf 111225898279995991730552880) (lf 9445624755439914237964) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 6862900449933387776138) (lf 878300893584719896) (lf 990888681219326000) (lf 6862900449933387776138)) (node (lf 4228341787) (lf 8264952078723155656732) (lf 4228341787) (lf 4228341787)) (node (lf 122610245099679) (lf 135800424005664) (lf 122610245099679) (lf 122610245099679)) (node (lf 8523833403) (lf 8191147080333092323342) (lf 8523833403) (lf 8523833403))) (node (node (lf 2214846489) (lf 123158389325864) (lf 127550328799300) (lf 2214846489)) (node (lf 98530627489893313900199942) (lf 95665028186152) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1099005867797004452) (lf 135805658841156) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 70926889590849) (lf 8191093040436098662420) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 1245318) (lf 3359031) (lf 8707908122574102265882) (lf 1245318)) (node (lf 7315234853) (lf 1008916280780783688) (lf 7315234853) (lf 7315234853)) (node (lf 14698569875) (lf 8412679184486756958292) (lf 14698569875) (lf 14698569875)) (node (lf 1135037413930598572) (lf 8560009903114404757516) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 99516339626131) (lf 3309929) (lf 792723699739787300) (lf 99516339626131)) (node (lf 31339638464533) (lf 9371783742546483036184) (lf 31339638464533) (lf 31339638464533)) (node (lf 14967070875) (lf 1112511163147206668) (lf 14967070875) (lf 14967070875)) (node (lf 1859795) (lf 8707908114877520871436) (lf 1859795) (lf 1859795))) (node (node (lf 88521223397525) (lf 878296495806578716) (lf 8560280138883256778800) (lf 88521223397525)) (node (lf 12953575611) (lf 9298059818845317169180) (lf 12953575611) (lf 12953575611)) (node (lf 70925010329681) (lf 98417297195044) (lf 70925010329681) (lf 70925010329681)) (node (lf 68727329366109) (lf 990869989521653774) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 123708011454623) (lf 1008913530458210348) (lf 1153030364848586822) (lf 123708011454623)) (node (lf 5436416071) (lf 1026943867054456872) (lf 5436416071) (lf 5436416071)) (node (lf 9076870068535266394278) (lf 999920075568562268) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 141304224751809) (lf 108861583835156) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 1171471) (lf 3195205) (lf 792721500716531744) (lf 1171471)) (node (lf 7449485359) (lf 1144030866671910996) (lf 7449485359) (lf 7449485359)) (node (lf 5839151175) (lf 9298167937122211463254) (lf 5839151175) (lf 5839151175)) (node (lf 110621361578709332299202606) (lf 792710504794947596) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 10671562903) (lf 3539313) (lf 90165322743844) (lf 10671562903)) (node (lf 1564857) (lf 774704900767809564) (lf 1564857) (lf 1564857)) (node (lf 12839492372788973043740) (lf 135799216144398) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 16712114405) (lf 9445399576558056931342) (lf 16712114405) (lf 16712114405))) (node (node (lf 18144022454287) (lf 107212853608476) (lf 17180917828) (lf 18144022454287)) (node (lf 11806492703664705503264) (lf 9371954881531346681884) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 140752589668572) (lf 1062947930162167856) (lf 140752589668572) (lf 140752589668572)) (node (lf 1153060609606910172) (lf 8191345238716696985614) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1017911383462019235) (lf 1035935128356700206) (lf 9445732885811436437596) (lf 1017911383462019235)) (node (lf 1794253) (lf 8412724198492798189612) (lf 1794253) (lf 1794253)) (node (lf 62129454227497) (lf 5903597691702104670220) (lf 62129454227497) (lf 62129454227497)) (node (lf 3383707) (lf 1062930883168305172) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1597575) (lf 3277083) (lf 738675006653104154) (lf 1597575)) (node (lf 2751782919) (lf 1008913531397734458) (lf 2751782919) (lf 2751782919)) (node (lf 5436465167) (lf 1008905280094470196) (lf 5436465167) (lf 5436465167)) (node (lf 893035) (lf 666609716033650700) (lf 893035) (lf 893035))) (node (node (lf 3288604685) (lf 3260753) (lf 1062937480237973536) (lf 3288604685)) (node (lf 26941189365801) (lf 1144037463741677664) (lf 26941189365801) (lf 26941189365801)) (node (lf 6510256201) (lf 1144050653250650224) (lf 6510256201) (lf 6510256201)) (node (lf 62129722695761) (lf 990868890010025996) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 32437673631771) (lf 3359103) (lf 9445804912619148918820) (lf 32437673631771)) (node (lf 4362543129) (lf 6862972507520915324956) (lf 4362543129) (lf 4362543129)) (node (lf 69825498701911) (lf 135800021352474) (lf 69825498701911) (lf 69825498701911)) (node (lf 113643749955258445950943288) (lf 7305649321597894688782) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 122606218076303) (lf 1144001176099864606) (lf 129757271130206) (lf 122606218076303)) (node (lf 1630403) (lf 9150539910550412492830) (lf 1630403) (lf 1630403)) (node (lf 107598678076773038304280612) (lf 17181892736) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 70927023841401) (lf 7305631310497920057364) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 4765048839) (lf 3195179) (lf 122056126218266) (lf 4765048839)) (node (lf 3959808045) (lf 1035935129564659776) (lf 3959808045) (lf 3959808045)) (node (lf 6510223433) (lf 1144019866925006912) (lf 6510223433) (lf 6510223433)) (node (lf 68727060930605) (lf 8559982881516640485388) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1220629) (lf 3244383) (lf 9445723845626832846880) (lf 1220629)) (node (lf 105564995961004) (lf 1144040762276560998) (lf 105564995961004) (lf 105564995961004)) (node (lf 8255152219) (lf 12013633548) (lf 8255152219) (lf 8255152219)) (node (lf 2023669) (lf 1062926485121794060) (lf 2023669) (lf 2023669))) (node (node (lf 8043618172539877081226) (lf 1008913529116033048) (lf 891809488611885104) (lf 8043618172539877081226)) (node (lf 1126004372998078618) (lf 7822257242551085383708) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9371954918371161194654) (lf 1112510064977739808) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 16980599003) (lf 9445525677347623534606) (lf 16980599003) (lf 16980599003))) (node (node (lf 2214830105) (lf 126456924258344) (lf 999920069864292420) (lf 2214830105)) (node (lf 127008023060679) (lf 1026930672914726952) (lf 127008023060679) (lf 127008023060679)) (node (lf 61029942616135) (lf 999907980940656710) (lf 61029942616135) (lf 61029942616135)) (node (lf 70926621089889) (lf 9445471637450629873684) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 1638552) (lf 3522871) (lf 738678304382681120) (lf 1638552)) (node (lf 59926672416781) (lf 1135017070347386952) (lf 59926672416781) (lf 59926672416781)) (node (lf 6241820693) (lf 8412724220483030745172) (lf 6241820693) (lf 6241820693)) (node (lf 1135037413527748780) (lf 6493992581253686394892) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 117110136316053) (lf 3260781) (lf 8707655926492527198244) (lf 117110136316053)) (node (lf 101716973625493) (lf 8265105198911463276568) (lf 101716973625493) (lf 101716973625493)) (node (lf 1810525) (lf 1071955127001006092) (lf 1810525) (lf 1810525)) (node (lf 2007157) (lf 9445795892225754628108) (lf 2007157) (lf 2007157))) (node (node (lf 121506572230805) (lf 864776894858919964) (lf 8707863098672456384560) (lf 121506572230805)) (node (lf 12819325103) (lf 954848890426392604) (lf 12819325103) (lf 12819325103)) (node (lf 8657838173) (lf 1071955128611618852) (lf 8657838173) (lf 8657838173)) (node (lf 14020102025499227553884) (lf 1071934784022282254) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 123708011454617) (lf 107213927350316) (lf 999920069864292432) (lf 123708011454617)) (node (lf 57729796874309) (lf 1035953265466703912) (lf 57729796874309) (lf 57729796874309)) (node (lf 1908841) (lf 1112518865097424988) (lf 1908841) (lf 1908841)) (node (lf 1157564759124410560) (lf 127553281785876) (lf 1157564759124410560) (lf 1157564759124410560)))) (node (node (node (lf 5301854223) (lf 3342661) (lf 8707655924293503942688) (lf 5301854223)) (node (lf 7449600047) (lf 117660831318102) (lf 7449600047) (lf 7449600047)) (node (lf 122609976631495) (lf 1144031961552912470) (lf 122609976631495) (lf 122609976631495)) (node (lf 140203773255855) (lf 8191147079233580695564) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 14429642899) (lf 3506547) (lf 891802891542118436) (lf 14429642899)) (node (lf 1564851) (lf 1008892084880736284) (lf 1564851) (lf 1564851)) (node (lf 139103053766869) (lf 806241100255068180) (lf 139103053766869) (lf 139103053766869)) (node (lf 16980549845) (lf 693632412504244238) (lf 16980549845) (lf 16980549845))) (node (node (lf 52228882915351) (lf 1135014318951071772) (lf 127556637229126) (lf 52228882915351)) (node (lf 141300197744817) (lf 9298185919634883772444) (lf 141300197744817) (lf 141300197744817)) (node (lf 140752589652128) (lf 13289021510) (lf 140752589652128) (lf 140752589652128)) (node (lf 70927023726687) (lf 9445723835731228196878) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 55528357437477) (lf 1144021519413788718) (lf 8781695136252470034526) (lf 55528357437477)) (node (lf 1794255) (lf 8486529189186280128556) (lf 1794255) (lf 1794255)) (node (lf 66528037642313) (lf 639588117464072204) (lf 66528037642313) (lf 66528037642313)) (node (lf 3260685) (lf 8781641052375011262484) (lf 3260685) (lf 3260685)))))) (node (node (node (node (node (lf 548869) (lf 3244303) (lf 8707908119275567382548) (lf 548869)) (node (lf 88255274414894044026257412) (lf 1008913530995081268) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1925339) (lf 1144008871808729132) (lf 1925339) (lf 1925339)) (node (lf 108807751488355205353373736) (lf 8559928838321111941132) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 783713206178758790) (lf 3293511) (lf 120957017227296) (lf 783713206178758790)) (node (lf 105015240155279) (lf 1026943869671735392) (lf 105015240155279) (lf 105015240155279)) (node (lf 1108003719927611542) (lf 1117015860944175200) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1144045712428351662) (lf 9395798028) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1253401) (lf 3424633) (lf 1062939679261327396) (lf 1253401)) (node (lf 2023615) (lf 1134992876326158364) (lf 2023615) (lf 2023615)) (node (lf 139103322218653) (lf 98416223453204) (lf 139103322218653) (lf 139103322218653)) (node (lf 2023543) (lf 87970459942926) (lf 2023543) (lf 2023543))) (node (node (lf 88521357615247) (lf 878300893987373086) (lf 14898937936) (lf 88521357615247)) (node (lf 141300197630113) (lf 1116978477548830748) (lf 141300197630113) (lf 141300197630113)) (node (lf 15504007331) (lf 14765416540) (lf 15504007331) (lf 15504007331)) (node (lf 141304358887647) (lf 6051225691885624573972) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1597587) (lf 3326241) (lf 792718201376342042) (lf 1597587)) (node (lf 11745419399) (lf 1116999922454822970) (lf 11745419399) (lf 11745419399)) (node (lf 6375989263) (lf 1008908578629353530) (lf 6375989263) (lf 6375989263)) (node (lf 16040960235) (lf 8781316788803793485836) (lf 16040960235) (lf 16040960235))) (node (node (lf 1204243) (lf 3211609) (lf 8781541979780278698016) (lf 1204243)) (node (lf 4362477615) (lf 1117018061242564708) (lf 4362477615) (lf 4362477615)) (node (lf 6510157849) (lf 1112467182681440268) (lf 6510157849) (lf 6510157849)) (node (lf 70926084153425) (lf 1152998479011282956) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 10404224882845128286226) (lf 3539327) (lf 122057602613296) (lf 10404224882845128286226)) (node (lf 12416622745) (lf 8412499009715336232988) (lf 12416622745) (lf 12416622745)) (node (lf 105785658228184424664186958) (lf 1112511164086730778) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 1153058410315284664) (lf 8707601871202370748430) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 8191075032088930599054) (lf 107214866432040) (lf 130857722298476) (lf 8191075032088930599054)) (node (lf 11953868501719538221060) (lf 9298167906335885885470) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 130307497681061) (lf 135804450734148) (lf 130307497681061) (lf 130307497681061)) (node (lf 70927023808609) (lf 8707583860102396117012) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 1630343) (lf 3440943) (lf 891797393312874522) (lf 1630343)) (node (lf 1342130966965354530) (lf 1116999922857476160) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 5839167571) (lf 1008916275210747976) (lf 5839167571) (lf 5839167571)) (node (lf 13429788191944845590572) (lf 6493974566855176880140) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 46732801187861) (lf 3391845) (lf 8707908125872637149216) (lf 46732801187861)) (node (lf 434227) (lf 139651063988336) (lf 434227) (lf 434227)) (node (lf 104576584825608357357961242) (lf 135799081828364) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056439) (lf 8707854071681992327180) (lf 2056439) (lf 2056439))) (node (node (lf 15944730714125) (lf 1135014318682636312) (lf 990888681219424304) (lf 15944730714125)) (node (lf 4362592287) (lf 9297996768450533867548) (lf 4362592287) (lf 4362592287)) (node (lf 6510338141) (lf 1112519960582537248) (lf 6510338141) (lf 6510338141)) (node (lf 16846250171) (lf 122055320911886) (lf 16846250171) (lf 16846250171))) (node (node (lf 6510092321) (lf 138551552344104) (lf 1071984262045827140) (lf 6510092321)) (node (lf 8486430125394151096454) (lf 1008922871206674472) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108608643271) (lf 122057803939920) (lf 128108608643271) (lf 128108608643271)) (node (lf 141304359002361) (lf 8117360107336654782484) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 3020136461) (lf 3350935) (lf 8560027928508030550048) (lf 3020136461)) (node (lf 130303739076749) (lf 1026937276360065108) (lf 130303739076749) (lf 130303739076749)) (node (lf 134705007206549) (lf 9298185950421209350228) (lf 134705007206549) (lf 134705007206549)) (node (lf 62129856897071) (lf 8117306059743079727116) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 954862087519273109) (lf 3285391) (lf 120957285662756) (lf 954862087519273109)) (node (lf 9002839869819446395028) (lf 7822131141761518780444) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 68725718605853) (lf 1112485874513608718) (lf 68725718605853) (lf 68725718605853)) (node (lf 8389566565) (lf 81373390077966) (lf 8389566565) (lf 8389566565))) (node (node (lf 121506572181645) (lf 963856091493089308) (lf 13288128580) (lf 121506572181645)) (node (lf 17114325151) (lf 963856089681149980) (lf 17114325151) (lf 17114325151)) (node (lf 8657838161) (lf 135801497747504) (lf 8657838161) (lf 8657838161)) (node (lf 141304224719085) (lf 8707754993589701623822) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1008911880453062808) (lf 878304193596047406) (lf 1153043558988234832) (lf 1008911880453062808)) (node (lf 647235) (lf 136347495825448) (lf 647235) (lf 647235)) (node (lf 62129454243913) (lf 1071978769118249054) (lf 62129454243913) (lf 62129454243913)) (node (lf 3195139) (lf 990873288056537108) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 286739) (lf 3227925) (lf 6493974574551758274586) (lf 286739)) (node (lf 125906229502117) (lf 107214464221236) (lf 125906229502117) (lf 125906229502117)) (node (lf 15906611405) (lf 954858786031042606) (lf 15906611405) (lf 15906611405)) (node (lf 136904835899593) (lf 5682263784414951669772) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 7600842271574514024582) (lf 3244363) (lf 130852622024736) (lf 7600842271574514024582)) (node (lf 131404458745999) (lf 123152819290179) (lf 131404458745999) (lf 131404458745999)) (node (lf 5839167561) (lf 9372063005305799114848) (lf 5839167561) (lf 5839167561)) (node (lf 62129856946225) (lf 122055186694156) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10805780631) (lf 3187075) (lf 8707854084876131860516) (lf 10805780631)) (node (lf 9076653869361316282518) (lf 7822194192156302082076) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 9298167940976811344028) (lf 1062947928283119636) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 974935) (lf 8191075022739054264334) (lf 974935) (lf 974935))) (node (node (lf 122606352326807) (lf 963877533244899358) (lf 17180917840) (lf 122606352326807)) (node (lf 1153027620231053472) (lf 9372062967922403770396) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 57731139264581) (lf 15838576691) (lf 57731139264581) (lf 57731139264581)) (node (lf 140203773386943) (lf 7305604288900155785236) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 2483134469) (lf 3326245) (lf 8560081968405024210970) (lf 2483134469)) (node (lf 57727649128485) (lf 900827140743299136) (lf 57727649128485) (lf 57727649128485)) (node (lf 13893165199) (lf 1008911877164236864) (lf 13893165199) (lf 13893165199)) (node (lf 16846282987) (lf 6493947545257412608012) (lf 16846282987) (lf 16846282987))) (node (node (lf 1812127763) (lf 3178845) (lf 1062937480238071840) (lf 1812127763)) (node (lf 7583703085) (lf 1144039659006836836) (lf 7583703085) (lf 7583703085)) (node (lf 12691900407449786155032) (lf 1112473779751305228) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 111225898279995991999184976) (lf 8560181039900245147660) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 120407194837147) (lf 878287699444989976) (lf 140749300564016) (lf 120407194837147)) (node (lf 16711622809) (lf 9297942725255005323292) (lf 16711622809) (lf 16711622809)) (node (lf 140202833862871) (lf 12013797408) (lf 140202833862871) (lf 140202833862871)) (node (lf 8523849851) (lf 7305703364793423233038) (lf 8523849851) (lf 8523849851))) (node (node (lf 8191210140077751713934) (lf 116561319460904) (lf 1044943972181000260) (lf 8191210140077751713934)) (node (lf 1630279) (lf 1026915279751708712) (lf 1630279) (lf 1630279)) (node (lf 134706081079461) (lf 129754385449028) (lf 134706081079461) (lf 134706081079461)) (node (lf 70927023611969) (lf 738671707312914452) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 13355901063) (lf 3424565) (lf 8191345245313766752282) (lf 13355901063)) (node (lf 3288702989) (lf 1144021520621748288) (lf 3288702989) (lf 3288702989)) (node (lf 14295916691) (lf 9150620998433449492552) (lf 14295916691) (lf 14295916691)) (node (lf 139104127590573) (lf 720652911562194956) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 83418980840616371656237060) (lf 3408231) (lf 96768029491236) (lf 83418980840616371656237060)) (node (lf 1466531) (lf 1144050657881211000) (lf 1466531) (lf 1466531)) (node (lf 14832853147) (lf 135799081926668) (lf 14832853147) (lf 14832853147)) (node (lf 2056419) (lf 8707863078881247084556) (lf 2056419) (lf 2056419))) (node (node (lf 51129505521685) (lf 878288799225069596) (lf 1071953475720052784) (lf 51129505521685)) (node (lf 8523341883) (lf 9150449837458353291292) (lf 8523341883) (lf 8523341883)) (node (lf 6510338129) (lf 16577232932) (lf 6510338129) (lf 6510338129)) (node (lf 70926889607277) (lf 140747018862606) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 123705863954589) (lf 900814492802809900) (lf 1044943972181082182) (lf 123705863954589)) (node (lf 44535120453701) (lf 1008923970718318632) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407143526599) (lf 135805524607056) (lf 131407143526599) (lf 131407143526599)) (node (lf 141304358969537) (lf 8781442893991406600212) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 112160656171146) (lf 3522881) (lf 96767761055776) (lf 112160656171146)) (node (lf 129753983254668) (lf 1117009268907638868) (lf 129753983254668) (lf 129753983254668)) (node (lf 1098999269653364884) (lf 8486511197877514797142) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 110621361578709332567834702) (lf 8781388846397831544844) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 5838659603) (lf 3441009) (lf 130852890460196) (lf 5838659603)) (node (lf 516135) (lf 711654510547943452) (lf 516135) (lf 516135)) (node (lf 68725718556701) (lf 891811142040076302) (lf 68725718556701) (lf 68725718556701)) (node (lf 7852564533) (lf 8191020979543525720078) (lf 7852564533) (lf 7852564533))) (node (node (lf 990878240020267148) (lf 1026906486276390940) (lf 15570108484) (lf 990878240020267148)) (node (lf 11806208975238511067168) (lf 1008892085954936860) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 123710025212065) (lf 1112510066051481648) (lf 123710025212065) (lf 123710025212065)) (node (lf 9445872513900345131228) (lf 999877188910710798) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 11208532131) (lf 1008913530592428078) (lf 1071986461069115472) (lf 11208532131)) (node (lf 1486246157188972610) (lf 8265006130714777223212) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 57731273269289) (lf 1153057310131617900) (lf 57731273269289) (lf 57731273269289)) (node (lf 3326211) (lf 8781541973183208931348) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1138823) (lf 3162395) (lf 8781370839695903424538) (lf 1138823)) (node (lf 125356406571173) (lf 878307492936286266) (lf 125356406571173) (lf 125356406571173)) (node (lf 5436465223) (lf 1144009971320356910) (lf 5436465223) (lf 5436465223)) (node (lf 136355080077512) (lf 81373255860236) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 3288604687) (lf 3178833) (lf 990879885126303776) (lf 3288604687)) (node (lf 1071961176731410574) (lf 1135030260728823904) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 6510272537) (lf 1117019159479058534) (lf 6510272537) (lf 6510272537)) (node (lf 70926084202545) (lf 140746884644876) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 12416458905) (lf 3416479) (lf 8781650068370359042084) (lf 12416458905)) (node (lf 3825639449) (lf 9150359765465805717532) (lf 3825639449) (lf 3825639449)) (node (lf 1826911) (lf 1112485875318915098) (lf 1826911) (lf 1826911)) (node (lf 2023639) (lf 6493992582353198022670) (lf 2023639) (lf 2023639))) (node (node (lf 87421577519247) (lf 107212987826206) (lf 130856648556636) (lf 87421577519247)) (node (lf 581699) (lf 86868935114782) (lf 581699) (lf 581699)) (node (lf 64328745918533) (lf 15973376110) (lf 64328745918533) (lf 64328745918533)) (node (lf 9445881518900173848766) (lf 6051252713483388846100) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 4630814725) (lf 3457321) (lf 10335322138) (lf 4630814725)) (node (lf 10920940896786378440740) (lf 1008913531800387648) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1071978770998018190) (lf 1026926275673751616) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 68726792478821) (lf 693631313797922828) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 10403111059) (lf 3342685) (lf 8560280130087163756576) (lf 10403111059)) (node (lf 7583834161) (lf 1117019160754192486) (lf 7583834161) (lf 7583834161)) (node (lf 1794139) (lf 1112479277309526028) (lf 1794139) (lf 1794139)) (node (lf 1007733) (lf 990868890010124300) (lf 1007733) (lf 1007733))) (node (node (lf 8043492070650799079562) (lf 878307490654584856) (lf 999895880608284720) (lf 8043492070650799079562)) (node (lf 11585104751532957909018) (lf 810733702350274588) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 140202699579551) (lf 98417028759584) (lf 140202699579551) (lf 140202699579551)) (node (lf 8255135803) (lf 8560081961807954444302) (lf 8255135803) (lf 8255135803))) (node (node (lf 35736342749209) (lf 125353654517800) (lf 129749620490308) (lf 35736342749209)) (node (lf 98531217785703672605851654) (lf 954865381221548072) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1099008066820260004) (lf 140754065293380) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 70926889525345) (lf 8560027921910960783380) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 13423018118) (lf 3408183) (lf 8781713113267584204826) (lf 13423018118)) (node (lf 7315234829) (lf 109960491827272) (lf 7315234829) (lf 7315234829)) (node (lf 8043744303020015894674) (lf 963886876006727764) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1067481769849749676) (lf 8707583855704349605900) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 117110136283283) (lf 3178861) (lf 8117360116132747804708) (lf 117110136283283)) (node (lf 11363716797751741530148) (lf 7896161310237346398232) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 14698569883) (lf 1044933529236733964) (lf 14698569883) (lf 14698569883)) (node (lf 1859763) (lf 8781695091172493295628) (lf 1859763) (lf 1859763))) (node (node (lf 88521223397517) (lf 878297595318222876) (lf 8707854091473201627184) (lf 88521223397517)) (node (lf 12953575599) (lf 7896161312436369653788) (lf 12953575599) (lf 12953575599)) (node (lf 53332689952801) (lf 135800692539428) (lf 53332689952801) (lf 53332689952801)) (node (lf 114852675792889672658419804) (lf 999877188910612494) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 106113677893785) (lf 1026915282369413164) (lf 8560289158177139441734) (lf 106113677893785)) (node (lf 57729796874311) (lf 123152819290152) (lf 57729796874311) (lf 57729796874311)) (node (lf 9076843046387410583718) (lf 1112511168515915868) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 141304224555201) (lf 9932767252) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 2080497671) (lf 3227973) (lf 8117360113933724549152) (lf 2080497671)) (node (lf 61026184060943) (lf 1008923977362178134) (lf 61026184060943) (lf 61026184060943)) (node (lf 6376054855) (lf 1026938370301657174) (lf 6376054855) (lf 6376054855)) (node (lf 110621361574202983892762670) (lf 7305703363693911605260) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 10268893319) (lf 3359091) (lf 990882084149559332) (lf 10268893319)) (node (lf 1515687) (lf 783712100156768284) (lf 1515687) (lf 1515687)) (node (lf 12839492374438441811996) (lf 990890333842407438) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 16712114389) (lf 6051225688587089690638) (lf 16712114389) (lf 16712114389))) (node (node (lf 52229017165851) (lf 1116978478823964700) (lf 13288210502) (lf 52229017165851)) (node (lf 96718788228421268019740704) (lf 8486529180390187106332) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 123709958095008) (lf 1153019922709741616) (lf 123709958095008) (lf 123709958095008)) (node (lf 1139548161054703836) (lf 8560280120191559106574) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1351717) (lf 107214061568046) (lf 8707908158857985982556) (lf 1351717)) (node (lf 1925325) (lf 1008900882047959084) (lf 1925325) (lf 1925325)) (node (lf 66527500738633) (lf 6051171644292049518604) (lf 66527500738633) (lf 66527500738633)) (node (lf 3178765) (lf 1071938082557263892) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1204363) (lf 3293467) (lf 8117306067439661121562) (lf 1204363)) (node (lf 6912548903) (lf 1026922978950807610) (lf 6912548903) (lf 6912548903)) (node (lf 6375989319) (lf 1026919678603984948) (lf 6375989319) (lf 6375989319)) (node (lf 8255299691) (lf 8117234002149041668108) (lf 8255299691) (lf 8255299691))) (node (node (lf 5436088333) (lf 3293521) (lf 1071944679626932256) (lf 5436088333)) (node (lf 3288719405) (lf 1035953267949748324) (lf 3288719405) (lf 3288719405)) (node (lf 8120967253) (lf 1144052852273938544) (lf 8120967253) (lf 8120967253)) (node (lf 62129722695729) (lf 999876089398984716) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 50029859676187) (lf 3383707) (lf 11811717168) (lf 50029859676187)) (node (lf 8120705081) (lf 7379481341585722294300) (lf 8120705081) (lf 8120705081)) (node (lf 53332690001951) (lf 98416626106394) (lf 53332690001951) (lf 53332690001951)) (node (lf 141303956283625) (lf 738668409583337486) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 122608365592731) (lf 1144021518340046878) (lf 130856782774366) (lf 122608365592731)) (node (lf 1728707) (lf 9298113863140357341214) (lf 1728707) (lf 1728707)) (node (lf 107598382910851810972958756) (lf 108863664209988) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 70927023841393) (lf 720657309608706068) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 9666409167489918418951) (lf 3244331) (lf 127553684439066) (lf 9666409167489918418951)) (node (lf 3959808035) (lf 105562445316160) (lf 3959808035) (lf 3959808035)) (node (lf 7583965257) (lf 9298276011418640646208) (lf 7583965257) (lf 7583965257)) (node (lf 68726792429613) (lf 8707556834106585333772) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 29139004465171) (lf 3277151) (lf 8560289137286418513952) (lf 29139004465171)) (node (lf 11879694508) (lf 136348770959472) (lf 11879694508) (lf 11879694508)) (node (lf 6241869851) (lf 16577036300) (lf 6241869851) (lf 6241869851)) (node (lf 2056437) (lf 1071933684510752780) (lf 2056437) (lf 2056437))) (node (node (lf 1286173) (lf 1026904287253135384) (lf 8191246178216592326704) (lf 1286173)) (node (lf 137451504287898) (lf 8264979100320919928860) (lf 137451504287898) (lf 137451504287898)) (node (lf 9371954918371161129118) (lf 999887084515123232) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 16980598971) (lf 9530015758) (lf 16980598971) (lf 16980598971))) (node (node (lf 4362346525) (lf 9329049640) (lf 1153042459476590660) (lf 4362346525)) (node (lf 127007083520135) (lf 1035937872303685672) (lf 127007083520135) (lf 127007083520135)) (node (lf 61029808365639) (lf 1112511167039520838) (lf 61029808365639) (lf 61029808365639)) (node (lf 70926621089857) (lf 96766955749396) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 1155211) (lf 3359035) (lf 7305649331493499338784) (lf 1155211)) (node (lf 59926403915789) (lf 963886881576763476) (lf 59926403915789) (lf 59926403915789)) (node (lf 5704818709) (lf 8486511196778003169364) (lf 5704818709) (lf 5704818709)) (node (lf 1957999) (lf 90169349013516) (lf 1957999) (lf 1957999))) (node (node (lf 810733705035423890) (lf 3309933) (lf 8781442902787499622436) (lf 810733705035423890)) (node (lf 134702322458773) (lf 9150548914451132366872) (lf 134702322458773) (lf 134702322458773)) (node (lf 53332555817045) (lf 1112519959240359948) (lf 53332555817045) (lf 53332555817045)) (node (lf 8389599349) (lf 9445804899425009385484) (lf 8389599349) (lf 8389599349))) (node (node (lf 121506572230797) (lf 878307490923020316) (lf 8781650074967428808752) (lf 121506572230797)) (node (lf 12819325087) (lf 9150539909450900865052) (lf 12819325087) (lf 12819325087)) (node (lf 6510321697) (lf 1112519960850972708) (lf 6510321697) (lf 6510321697)) (node (lf 14020102025498824900700) (lf 891790796914212878) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 864779649745649816) (lf 1116999921515298860) (lf 1062970465587003472) (lf 864779649745649816)) (node (lf 7047028805) (lf 125351842578472) (lf 7047028805) (lf 7047028805)) (node (lf 62129454243941) (lf 1071977669606621276) (lf 62129454243941) (lf 62129454243941)) (node (lf 1157564759124213952) (lf 129752305074196) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 43433863536647) (lf 3162439) (lf 8781442900588476366880) (lf 43433863536647)) (node (lf 7449468943) (lf 1117010364661170262) (lf 7449468943) (lf 7449468943)) (node (lf 118211661586583) (lf 1026943867859796064) (lf 118211661586583) (lf 118211661586583)) (node (lf 1144045712696983758) (lf 8560081960708442816524) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10671546503) (lf 3539315) (lf 8707755005684329529380) (lf 10671546503)) (node (lf 1466535) (lf 1026906483658653724) (lf 1466535) (lf 1466535)) (node (lf 123709890928845) (lf 1112485874916261908) (lf 123709890928845) (lf 123709890928845)) (node (lf 16980549813) (lf 693632413309550606) (lf 16980549813) (lf 16980549813))) (node (node (lf 52228882915343) (lf 1144021518205829148) (lf 129755660517446) (lf 52228882915343)) (node (lf 141300197744801) (lf 9371972895929856196636) (lf 141300197744801) (lf 141300197744801)) (node (lf 6913040483) (lf 655411) (lf 6913040483) (lf 6913040483)) (node (lf 115457138711704186634747966) (lf 8560289127390813863950) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 55528894308389) (lf 878304193998700596) (lf 8781713150650979549278) (lf 55528894308389)) (node (lf 1925327) (lf 9150611975841031946284) (lf 1925327) (lf 1925327)) (node (lf 66528037642281) (lf 7305550241306580729868) (lf 66528037642281) (lf 66528037642281)) (node (lf 3293453) (lf 9445723839029763080212) (lf 3293453) (lf 3293453)))))))
set_option maxRecDepth 524288 in
private def p42847 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bf43b8533780be4cda99ec6fb0c214cee03180b325114ce603093378082022299ac0b309aa04da999c41100c201be0b2806ea6631c5c3898542a65f0fd41f8932d8e2e1c4c29c532b85fe1b5c2ea46058c0a0ea2994c2d304292076473881ca64f1e1c29f53258ab6380a991c3f707e2172433f532186fe0e14187531f87e60fe498ec2d1059e00aa913d2270c894c6e2ad856921694c662ad8ec2a62f064c29d5315a62a4c5c2a7855b23e94c5e98a91e10a8e479a98ac5510ace15748ee5313822a016a988c18d03220c3a987c21f24054c360168069244e190a985c8c111bd15062a083fd0a794c2607e8484a54f1c4c1b092a68f2b1c4c3ca53078e5e1c2c3cf86690efd2b2616580d9064e0b9219cc2cd067129260e98054948b29145248ac915254c1617c82f5035d4c0e2b78510912b22541f753019e7a226219cc35f06711c9e3888726a5ff0d6c1c5472b8e221caa97ec291045219fa97dc01725f30cac02a52cf8812100429f92f30a712476967891ca5ef244446c52478e22491a954d2a905b14bd61979246a5e7018c03083590202069219bc2c9023a0cda978c2c9066d4bbe0318061133b0be417a81a493130d0c1a4898910a62672976c91f12394ba602f806125d24bae6fc809f1e614ba604880991cf129165248a44a5cf13140bf8128a5cb076c1c752e3815604a28a8c8051e7b244443a4e8580c23cf402f91511d094b86094922b0fed4b7e2258486a5bb2004433887ca2a302548a8486f90de21c448d484f9212213a42fc91f10bd4b6e04a90949f1b052c7c652d980c60cfa963c5a30db54a8e95c82d8a53b017c75e8253220d2b5638892a2959b2afc56687ab152528fe1b28682946b28d45468abf0f8228fa51ad29d15aa1ef451a4ad58f7e1f045464a4d949a2b52562d2c70f7a1e9c56252c381ba143291bc1bb00f63c3a90cc2f1246e20c2526d2c31499214e1b092188fe31fc442942d9858e0b6296bc7130e721e4296ac06300be076c0b452d385960c9437f82e4a5a317fc3018a56a59f247c48152cda57e08e241bc8f3106d486603182cd24312a6e14882f70715293652687c115354b2e43689079212241a964c7450f254b1e54687a51535211e03d8846a58b085413742e985960ba2961c7a70f5228d2957c063059a4aba960c7390ee14afe41b88f312154af6165832505c94aee08e9010a57321344824a4994922a5c3da8a3494931ecc3e08a48835703d41ac81a4834f069c18281aa9f173e2c0a58fd8a56f1bfc3b952b58dfe1ce43b952b38fe221ba958c5830b614abe1aa8338a55b1c4437a92ab05ee1c9247bc7110df20ca439247f58fea23dc35d52ab8b06175a954c86b109b245c42652a78e8a1e5242ac7f510aa0bc2952c86d106b242441a48cd923e2332951c6f30e4923c647988f0a5431b4c187529f8e721b6a1b7c86906dd4a7652287c315254a6e16687130e8a1b6a4e5c9cb03fa07ec50449cb93ae07fc4e542e385960b8a173c2cb05cd437602f90dd2533094c12a8e80a1bb017c86e82571cb92b263dd8ac8a52f233448f8830852f1ce43c94295852a0c0c14b529582c6079a006c00d001200042318153074e4a4e94780c8a52307bc116528f90f24a364738810a517112c2365289899e04da3bcc2cd06761b1c18742e185960b823bac7790d7e1dd219fc2cd0e7e0cfa943c2cd067126ce37e8776935b26cc4e1849f13592f2e3888bca8b731c5411285870ba916ce2d986c10b710e4e22d845f1dd90e3e1c982f5071d48c61f780692462222a64dcc3519161efc6474c399872326c3d18c9ca50b1f441ad8794a507058493f528181b649fe02f806e91ab0e0c1be830e8c0b21ec30287ed8fda235293ec05f04ce104c038527b91b649e64808876a4ef0c0c1c54bd98822059c0374ae1865a1caa453c8751222229a423c28105e2211c4848858878f0e741e34ad5959a2a4c3d78a4488e30d2c1a88ad488d711ac361847095bf1afc368846895b709840384ad995b22b6c56f848d15c12f4e06e846c979f0cbc3954bcb865e1ca25e2cadd17a62f642468bca95bb2b745e78491178d2b7624a849f17892b6656b8add09222b6256bc495093e2b5a93ac061011549ce11485830ba949c637a8722a4df1a7c934526d921e20ea935c3950fee21cc1d3845900d204fc28952698b22190a933c325071949963fe926391ce22d2930c3950b320ea292fc3950b3200dc1d4525d8df61b6a92dc7ed10854966313840ca4af230443d52558222037a929c037072a0ea4103925190f620b6460882ca49f134436d524d86c60c3a41ec911107948a6914883ca497135420652498c4209d412152478de61c9a922c037045e1654102524386560e42920c90f10fd48fe00d8058a47b1a3c321523b8c3a190a91cc2f1109648de48f8854a46b0d5c14c5233907648c648787f6a4430d9c39c9220a45f243c401522d821e0c3a915c90f102d48a64888804a44f237c46087fe9057240441552258b26190a911c4e90dd21d6a910c7130a661f243ca521f81a200aa90ec4310d0d486e1b092198e8a0cf290bc435011d485619581d70231484e389867b242308a42ed520fa41e325c2fa8be4a41f177c2f18be6a41b177c2bf859ca4170c4c163820105ad482607c848498f31c343878c78a40f013c1e5520586260dc2901c57f0b81) (q (ReplayFast.packedGroup 6 0xe9c22c845f1fae4b2608893ce91a304fc6c28d8108e611dc8c384c90a7a40e40a393d51fad14f6031818b03c614ec29e813906f610c496448758702204602193d28ff30dec14482c2824f049c7a787f900de37ea3fccf431e7e0f3c01885670886226448887f92691049e9c28811079a00ec1cb8127012a01bc7438e97197a32fc46884431132225c488890f10ea21fc1da84771d1e15bc9e883a7006a385c0b193d5822207840f38055032a063c1c093d3808a0c3a9e8c45f0926385c0b1811115a54f3e9e580e09253041c0f0412790224eb48b483cd00760e5c11f890f024e1f1643f83b4824f0e5c8b4823f121e200c01d8477024e461a11fc0310fee4d22093c56f099211cc8b48031231e238c9e6807b047e049c1f885390ef64d243ff88011182219c494887d074e1164248848d0a1e1d343e253cd810205cc29d853d08621dec8c688178c3619ca11fc56f099245a4018807b024e143422c9371074d049e40b87e5006205640b190391fae02ac093823f00294f2e00c8054a70b448c04a806f1ce54a5e94b8232902320449c293ad80de3a2a9d3c3a9272f49ec3215385807620441cb83d500de3a1c74b88d10886226444b8911121e21d443f83b508ee3a3c2b78b5302c64e1470b406f80be10440374811872e02548b4803107a248fc02e810702223f5c22f83a710ee21e448088e70ff6204403480cf0496097c169821121c94dc643b89010ff64d2612b806891a3159c745481f903e10549e591772316107c21086a3230e46348c788d12796207c8c586a3231e45dc210918d083e461c6c28415210a4e5c9b8819d034240e49a493cb103e462c351918f0d3e46246c0841522ee10848c6808b1b0a107c8c393710346068418787210f0e4f340209185274e45a402a80590e9a04541e693ad1fad4f368bb841f230e10848c687870ada1f84195939ca6e34dc49cb5349828a05048c293491fad4f2e40f84170d4a45fa045c06100960a3404553c98c1619fa9e3c6fb0eed4f160cb830ea787132c36d5367a6ce107c21091e4a6d7134c9ae47858ae24c840f2878b0f0a0c3c9b5832f0eee1b0437d92110c214f06195832501c52176178887110b94d763ef935d0fc120664888818a77f185c30a85830bb54ef638f87e2a723018426a819d27214eee9dd8e491c62051474653bba776050c0a8903aa777421c0a59010a77324443fc4d879b0e362418753b7873e10329dac24b24d14ece8b5875322e94ec6267840ca66b018c99a521b859a486a9d7ca37149e1e9c52353ad806a0fa41f3846309ea0e9c45ac8b511ce21e29c8d391026d4de63a1879490774de441d53ab85ea0a4a9d4c58d04294e8e071816ea73b010402a53998f120a3c342433d859a0d7c19e4bcf8e222f3a19dc2cd0675237e1f583e711bd4e1601a934188be0e9a40fd3410846107c20b8415103e3d0c8c38193267123460c98061011201242b8878726da150426884878e2e121a421c90911a1207e9a08417231609449cc9341082e108c7a19085083e461c40f9385108646129c2c13f00c205140a79039270a3f5a421c41708463d0c0309085083e461c9ce819d207205044215371882a4cda40fd341082e462c20f918708463d0c20a83eb07d24e8c0b981a3033a068481c881f26e2191446b890f102e20ec094800f27494dc620b918508463d0c210918d2316107c8c38d851b0210543a68753231e1e1c020937704e20a341879169274e4dc48c453a7a5f24e7a9d2d37726e709c4121537187a64e025ecc11500a9207e9a08417083e461c2118f432746067481c8173273201848c583eb103e1d3432288d7121e205c9a7884397b23f5a40fd39908224d0420f8417230e13242118f432746067481c81a1034605cc0309085084246348c58d851b020a6c20a83eb26e2463c1c7836d26e63f5c9a78817103e243c46088d71086190c2c6804126ee01c4138828d04d60c3c121805503d20c9c10a53a3a7324e749a053a1861e4e7e39087dca73b105c20a842327374cdc7a15399a682105c9cbd085013a3a2a47cc8f90d754e5607a836303494e4e00d8212a7230064044538f80be2f629b9c41100be4dca9c6c58d0c854e2e700809d1e154e262af84f2a70f13cc4588898a70b067499a48d991b2244444c538388e612b29c0c3eb07ce49a42c888d711b6243c480883b10ee090c00283a8a6ff0c141c4537d8fbe1f6c1968388901f2404407537b902e4de64878872a4af046417b829291bf49a42c888df24ae0e929bbc04124e94c0e2649302a6eb010402c482790ce209a9b9c1670a26257c233846526de10329b8c4c90ada1e1c285853925bf1c5c96f536f8c5e18b436d536d83264c9a046c06101194dae990830f0e421f8a9b4c21505ba0c3a9b3d1d923a610948e651d9883610648ec5341a68245da960c4c926864b0429f53659d52024c7af53278ae24c9a9b1c78f0a7d4d8608b805ca6bf1e1c342535d8de61dda9adc73f06754d661d086daa6af244446c8644a6ab0cac1c45353a4da235a9a8c115061d4d3e1f492e2a69b044402b534b90ce20029a0c41d1e824d0420c934b032645ea9a5c0a321054d263c384c90822059c2b6850d269214e2412c8e7104922c648888b0a6931194243534791a224244915345899214fa9a1c4c90f0e15b429f5341883a3d0420a9338a67f) (ReplayFast.packedGroup 6 0x23a9f5c093024d4fa605980e0a7cf172c1165363875a0e9c2c892e1879a4f4c8c452c18c3a4a66139824495af462c0ac903915ae4a641f4841525821a8c12e868f231e4b848c68173261f219c8c38427083e3d0c9879176a58310541f481592072058c7eb912325823d0c2148423084e46348bb918726c605cc0e688012733092c1625363899215bc023886726c614fa960d039123e095c56d529995ae058c7eb8159005a04fc8c5825700d21fdc94c86a30d1e463c8c6939925814f4e2e483c6a73340e456d8867230e131430e936d90ae4d0e1ca9168a53304fc8c581631fae00b412b80690fee056481c9299224604fc8c581631fae00b456b825700d21fec40787f7248248ac91787ff24b623a40ac903901564b9c8c3861d268605cc0e682c304e24d6e121800b01014d0e264856f02c63f5c0ac9039015604fc8c5934326b614fc239877b269e45dc0239399231a219c9b1d36d231e19ec34d9363078d4e66023861d04fe1a2433b91890b764e461f183c6a6db219c8c7869b058646240eb936787c601729b1c3e323114d6e9a1853aa69f00ec40183b4a687462c218918d0d16463c1c381e522d2041c22f80c8a64f10bc987c04d0111480e34d918895af058c7eb8159207200b409f891700d21fdc9158ad72246480c20a934f02e64ce4960c0931e85480e09f918b02c63f5c016891700d21fdc0ac903924064a667a18adb267210cc21a842f230e46348bb84c50c3648161cb8856a4072b5c8ecc09322452f4e2cc916895b705cc0c98801098a461a56bc13f02c63f5c016891700d21fdc915815920720a6c093934f02e6247c7a1842327a645da48fc415011a0224145804d231a10848bb491784ae462a302c3950c09245621892c0900300b44004911886a4e62487c431264d242621a936c920310c49b148ff8e1a4c3a47ec24d253123ee3828bd291f3017c56d48f389522b5a473c70d2405170e38685c28b831c342e043a7872a0e9a1d5c39507550eb61ca83ac874b0e541d243a9872a0ea223dc70f08f51c76384871c8f031c2c3c047838e161e0a3bfc70b0efd0ee61cb83b887670e5c1d943b7872e0eda16bc2c705ad0b6e16382da876b0e5c1da48e386864812464c2cd26b5231e4389366918710cc9c84871882e4762433c431268521964388864909321c4424483990e220e23f9c9090fe51fbe43387ee908b219c422482f90ce20ba410c8671041205643388149013219c404485b9222216a00ac9110029131e46184c6918b23cc464480b91e6202a460c91711f122e648b8914915b245c4634861922e218201fc91f007d160646085809157239c45547e992021fa2454c9011151220e480888290af243c42b47e5921e1f92449c90f11c5224648788b88d7723fc35d488f91fa1aea446c8fb0d7516064628580898f22b426343ef91220fba445c88f07dd216e44683ee90b3224c1f7485791160fba178c85b05e11fce42c82f08fcf215c178403f8fe600fa00ac7e700291fbe3f780148fd71fac00a47e98fd200523f2c7e500294cae0318061034d4c260ab927f07ea04da97ac71125e94c1e1a89306a55b114c98442978e260a5a304c60925594aae38a92aaa50b1c4c942528980c64a22938c71124e12b863888ae0a4e71c54939413980c604e209ac063026904ee031813a827b018c09e43cb873a0f2a1e1c39d0785021e0308086a42f018490b408f80c2023a903c39d240d1e4638987908f331c4c3cc47938e261e4a09bc063026d115e1cf845680e7017c039406d80be01b2394c7110e511c9638887248e471c4439147978e261e5a05dc2d101750b9616582e48baf1c542eb52118e2a48422edc7150bb5174e38a85d2a4171bbc90545d58e2a17522ecc7150bb10f261ce83c8878b0e741e2458b8742162a0fac2cf03e90226030808880e3017c03852098e2e4822241c7170905122e38b848a890b1c5c24244898e2e1222045c43501151b36366932a93130d1c4c44c798e1231e2093c12727594f9608b81e6917f239c45f4801828e2002970c13f02c63f5c016880181564b840344127a316049c8bb8801027e21de9eb8876a7c7174411648779fae00b40238059079a0f8c8b49189072a4d2443b890111b6095c30e9268a7c31c6c30353df861e044c9eec2dd01bd4f6e216840ca78713349e153d98b1a084a400c047279a4f5c4008fd6a7af011c9eac11100a94f4e0238801279b0f3402c4801a2d20e5401688012315049e8918d851b0201bc74581271e86018402093cd027e4f3c7eb81472072061c9448087016e0a1c141830f27a3045c02a53cda79e3f5c40193cca79f04449ce53cda79a462c0378e8b072e00b48b4825700d24b749a453cd9006462c0378e8b02c63f5c8b4802d072e20029c2c47707de0ed4446891111014d061f883fd0a194c5e141830e91d32304474480184ae01a4400886710fa4d0243fc61d04ae4c323e2c77d0ce508fe2398477230e10cc264856f262d049e093857322460e1c01d839722d200c4401823f027e078c0f381111fae051c22f9039074e062c4399187121e11dc3e2480387a245a211fd1690ae60e1c01d839723160b0c11f8271121e200c43f88e3076a11cc23b918709924f32093d3ad22d201d48c5812722460f448b48031027e00ec1cb934910e6243c43f83b508ee23442b79186a693))) (q (ReplayFast.packedGroup 6 0x4fa62ba81e0a723095c9a78fd70222245c1c381e503be15c409f8155230e01a481c8003000e4b9c9c0c81d0c3a0fba9a7c153005a01a21ccc39923b14cd60aa93e8a40717449484bd389aa243a520c46307590e660c08127230a462c12b861d073126561c3918e92bb1d343a9918f070e1e1c3ef439b8a8a4d3a1ccc29b0ffe4c2c9a581b11afe360c32186450dce1d4c3a8918f070e245c44a839b0732265452086bb068e4acc1ba4917896e12e448791868303049c8c2918b231a245c0c044e789ce191248bc61b1b02361448b813f0296054c81c8fd70312061405980670772044446b80550c8601149ef8bd321c9245e48b9334929b05cc00883b92071245e0b9861b0fee0ee481c814b00210ee60c5918709724db2008d22b097e00440944181a3b2462c8c68127230a36046c283b9122e06044ae8153129925766c08d8504ae01a4016894d9fae04440ef837b2801060614d861b036235fc6c187ff0fee4c2c92d82570c86191437387530ea2463c1c38571230e12e442b801307360e6435d92b30302052c0a990391fae02cc9018134830325344ae818106e94d3e22e84f28023004442b533d88ba13da48bd18b027e245c99ac25725c301a4018916895af16f41db4887876e19c44748886922f04fc2a2918b231a186c09391850ffe1fdc3fe930b2456498c48b86450ea6463c2b891870972215c279801108ba4b9c7eb815520710ee6093918523162b5c8c683b922ee462c09f92e1008e095c034802d261f4f547eb52e1827e46348c5861b024e461403287ff0fee1fec985925b101e245c3228753231e0e1c0f2810702223f5c0b7802d08ba0324053800f0022215c25b813d24070ccc12343b9a316049c8c283b915af07840f18111070e3f5c8c7877502a61d4c2ae8b72922b052c0a99039266a3f5a43ac0b3026d0ee66c08d85027e0ee412b8069005a3f5c088940b03c90f0e1bd8874877304fc01d83970536186c0d88d7f1b061ffc3fb930b11d2490442b84bf097a12ec25c9039230e05547eb83b90b7e095c98686450dce1d4c27086bb231e4acc1c38c2f174a0d1c1ba43b98cde0ee43bd84730a81049e8c58ad7024e10541e1891522461a8c34f868f231e46248c692031e86207c02685c92721480e2b984151b023614211842722ee461c2e484c90f0e14e4991867f08fa4c0c3b4936e922b2454093841524063d0c0c99187084a107c8c69177009a4d22901c91502e6049c1f4918b0846109c8bb918704ae062c81c880115b74f5c7eb49158786049c20a918b122a448c351868f231e4c3c8c649158786049c56b918b123e3d0c2148423084e46348bb91870ade13244339203231e1fec34d92792312172448a850f08b245a401883a7075a0f342c68612922b2454379933c8787049c20a918b122e4b841e18f430326061c8c39039083e2b6c8bb8fd7009a044493a805704e20f341f19189270245a29a4c28b24e94b860938415078621de99c8f42900f4b841d343c3824e108c8bb8ad710ee462a093d18b024e0f0c9a4857303aa463c34586a3231a448c4038f4305160b0a403d18b024e4d242b9918f0d46448c34d91890ade461c1e181d503a605cc9f28807110601741f1917708ee4d3a9f2c2c300ba09c41f18081007645da9a4c3c3024e2b5c8c58d811b0a4d2489186a30d1e463c8c680931e860634045931126424f929a4c3c3024e2b5c8c58d811b0a4d247a18191030e40e4a03918d04ae022c56d93111fae0e0408981e6a80f061c81c81911b023614345918f070e079c16282c304960a0c56d81131fad4d261e18ad72316501c1e18173024e2b5c8c58d811b0a46343458689231e46241c381e70586044408b827106c63f5c408802d00b20f341f1917722d20e5c01d934922a3454404054079b02361412b940703a2502e1bd93f8a813204402a54079b0236140f380f50222045c7eb940302e606540c491872072501626288008787049c56b918b1b0236141e192030ae6463c34586a3231a448c3fc9401022e07740879402a803077c9fcc87500a94fae0a39038a407480c8c6940123b2480c8c68d811b0a095c0f081e30222045c087837b070e3f5c408830f231e00b4142869b00d246240a385cb207208b40129288a4071a2c347918f27d6448a089c10b02260c3a1e1c12715ae462c3fb8891240615cc8c7869b0d161a8c8c4918d22464fe42b791870a8a36046c283c320724a2400c80b700aa1fe408b81dd28070c3c14282c2a7fb10b41e243c382fe1314294847308ee45dc21685c907c60f0a901c1272316480c347918d27fa50067a193ff886a4ce29fec09324054fee2d285c50b154fe67a193f585164fce21a808ca407462c56b812727e6448c6c08d8527ea40e49448019004a02dc0f081e3022e0dec1c3830f231e0a1411685cb24054fde18a86b511e20bc29fac7fb101e078408381111fae00b40a380ab0192117c8b453f3a2464634345918f27d70e1c0f14127922e4fac7a1812727e3061c81c8adb17db4f3c7eb423f84ea2fb2093d3eb1e862b5c8c58d85024e15cc2b7918f230e4ce402083fd086a10bc043918d22ee09c430d877d072e08fc33988e510b6131481c928902724ab49538c7ca7df04e481c4127a7d63d0c093829b122e2b5c03281e1021e4ce4219842f230e12248bb847704da2fca9f6c42f009a) (q (ReplayFast.packedGroup 6 0x492aa03c4b7097210342189186a7ff011c01553fb817600aa9f8c7530d4619129b5c90f070e15c43c3936aa7d318740f587ef11294eb692083b4a7030fc493f44e7800e3a2c2738f43270204fc9d6538189ce3d0c0038e8b27024eb693f83f1266d4e4625f84b92072230c8c3538189ce3d0c0038e8b264e45dc1cb918b10ee46148c6861b02ae058481c8fd7097e02ac44a8857102a21cc9b9c8af22d200d423184a7819213cc25383a690ef001c9d644e7a316463430d80071d16004c273868b0d1e463c8918387077221dc09f863f03c609848b4857121ca0e548c3827f03d64cf625c92e1922e090a43bd18b0d1e448c345918f070e004c30d887703c645a42a28571072a461c25c845b10ae253645784f290ef462c009861b000e3a2c0ab816120723f5c25f9169072a00d4231885710e622bc520863909e9139e8c5918d0026186c0038e8b10ee448c4a692e1027e45a41ca927f07ea4cf481c813906664b04936925b11ae139c42c533d872a04fc6c08d85097e052442b8fd711ae044432281df0ea6463c1c2837f28114b86970918d10ee4cf29b6c64324f6290299ed18d224609dc03a829516554b868c5918d0026001c7458157207205847eb80ab097e186c8b48395006a118c902c89510ae205443980c9074e041c1e6805c929b4634009918b0c360ee243bd18b0c36004c0038e8b077221dc036916904c2439413f81eb0b32090c9a9864290ef001c745918b0c36055c81c84bf22d20e5442b88d710ed245e422889490ef001c745918b0c8a190c3a98599231e43941c3875584c20b121dcc0071d16092c8b4863f00da05841dc80351fad18fe09f806c87730e548c580071d16055c0b090391fae12fc231885710e622bc520863f09e9049e8b48395112a12fc81c815700d9004e0038e8b00de4612003d18b024e461400383e907d61054009825707721d547a143b984ba463412b83eb0846109c8bb9187031640e40a592e10772476212ec4250852461c0c98f428027001c20a8127230a462c12b801310ee109c9709381230d004e8c58013000e1054093918510ee09748c6841507d6108c2139177230e245c1dc9122922f1a8c34f918f23121e1c48785c9080e19fa1dcc7ff2616095c4ae86470b1a0ee48c485c907c6184a1dcc59122d1097634784292246247c7a14007824e46148c58d811b0a0974003825707724d3c7eb89171e86064404581132739245e8c58127230a095c1dc934f1fae09740328d811b0a4b8409f814b207206240c280b323b2044402a804510224f7c48ac3810f0b09bc16243b9a7220972003d18d07721fdc009918b0d1e448c345918f070e097409391851b023614003813f0296054c81c8fd703160624059811100aa038406f881115be26cc19486778f321f72003d399000d0ee68c5861b04ba049c8c2894d0772052c81c425d84ba4ffc8c58127230a095c7a18677269e3f5c08892e1027e245404991230f0a4fa2470c1f127f51e161c381de8cef462c30e86768d770e1c0f246778ffa498c3fb825d2316049c8c2936d096e12fc48b9039231e12ec3a98fd702a6157499e44bb82aa21d212ed18b024e461412b918d0c36097425d87ff0fee4d2c92d86bb11c202241388019009a45dc12283970666215c25b84bf095f04f481c425d8026462c8c6868f22461a2c8c78387024e461412b825d269e3f5c08881df027e4b8212ec7ff26163d0c009918b231a1a3c891868b231e0e1c34491890c36049c8c28257095e1e1412e86470b1a011c161917704e219da12ec7fb11521fdc34791230d16463c1c3861b008e45dc1cb825d10ad1e1625780132316463434791230d16463c1c386892312049c6c08d85008e0b0c0228043086e1e142b8854126ba1b4424346778fee49043ff88e9072e00ec42b84b70972461c2b8853f0a761dec2398677076a16ec1e68612895f049c8c287fb24f245a4018845b279a0e9a12ec74d096e12e427084e3230e15c429d87e303ca11cc38c8107095d060613f82428027049c8c2918b03023d0c12b801307d20fac20a825d0eab064c0c391872072107c0a59177009a4b840c3903902e61ffc3fb925b245604a4007937324e909760098415030221da009d18b03023d0c12b93f103023d0c09391852316004c891825d0976462c093918503023d0c3aa93ff23192fb648b918e8eab1fdc7a1861b26721aee219842f230e45dc25c920480274fd48c68257002612ee9a78bec8027186c6bf8d830ffe4d2c98588e924b6191432187510eaa238413886730ce215fc121824500260d3c44a84bb0d7612fc43292f091c3021c046804d086645dc8c38397097222520c0c127230a462c0c083eb0852108c213918d22ee461c47091d8a70304fc48a48e184ae257432288db11c249e49a5934f1fae04440238057079a45a4018845b074d25763a9895d0ae2463a5f9c1ef005506068c5825703024e440939185269e3f5c08880651b023614003813f029640e40c58189030a02cc8c380e100aa011402393df22ee4b7c23b826f17e5001e9a78fd7022205cc6c08d8500d2000c003802f21ca015400c80ff008a4e0481c818902aa4f7a9c0c4bf270204a29c8c12723161fdc8c29391029640e430e83b8a72318744a64399870e0b0a0c0d18b0302049c1cc91d904ae46149a78fd702224e44970813f122a) (ReplayFast.packedGroup 6 0x2b6a9fcc015027e00c403487ff24b6024c8918423000e188413f93f9048643940f484a784c6129a091c03b084609040918080a7df07ac017803b072e005409f816302b23f5c81c80ab0fca4fba9fcc62104fe005409f802f03d6090c9f8d26d27df1fdc03444f5a80e13d432953d988be3f5c0b19184a73702ac81c53738fc61f8439c8798a58f0d843a287988e6f16a496342458b0617520f6c6ed0c42108413a9249112a09140f684490e6e1674462888ca6db1f1c3b9536b87e20ffc32b53638112012418744f58e9a13d29adc44b09090056003824b002a104c0385323903a0fba089c6270cad00561258e8b002a3d0c08992e780820f9a916c40f0b56197416282170eda4af200ace8b002a092c6c08d8523b22b6e15f87f9058a0a1443b93f8802b3a2c00a801292bb12e42794877822e48b2403c481020907e625c940c819b03340fc87e4876316541e983b0895f490443944a7842608442c685ab0b5e4624564805500ba00e402383cd22ee0ec61d485bd10e649041db4015a31a45a40188075049604fc003824f22460ec48c484a702c605647eb9039015600548bb804700b201541e6810708be4a4c1d344a7a31245a48c2825d22ee011c1f3c05503ae0b121d8c5ab057e0b14109837b03de0a6212ec03b04fe18842148395002a0f4c2de80a7001e0edc440883d10b6092425b84bf17da0ccc2574015885200ec00a41278b56195a00ac39507a616f41db88811e7a00541d481e927b1044e127912280ff14a445f888480fb1bf43b9401384a64392003c013082a001c74583b100fa3d0c253825d032646348c3841f22ee01349a4807f04d601b203fcd851b0201f47a18013094e09748c6808b0322462c1f4841510ee46141d8916902e6061c81c8193230e107c8bb804d00fe3f5c08992752692448c128827126220fac16e80e708b2049c46b88db24da49e4121800526c5049e8c5801307d2105443b918522d201f47a184a702e609748c681872072064c8c3841f22ee013403f8fd72692448c128808b07d636046c293f124de463c9cd918880ff00d4231934300fe206c2c89279100d01fe093934280fb01fc891918b000e3a2c1d892290026109c8c3807d031640e40b9842322ee10a48c6916910ee46141f583e924fe0f9c46b922b26862b6a1f3d3f124de463c8c48787264501fe8c580071d160ec49148013084e461c03e818b207210a48c6916910ee46141f583e712ba4b0487280370b3207ac46e864700fe235c46d87e5105649e405380ab040e0eb47eb82d308b20392960c26100d901f6009842322ee01f456d491f808e015246ec59903d6191c417d353048501f68c580071d160ec49148013084e461c214918d22d221dc8c283eb07d2118c03e912304e649fc1fa890f231e1d4c9f888d711ba49b4931824509ea0ccc0a493ee80fb21dc8c2916908c602f40098427230e10a48c6918b12ba4dac3ba807d08d62e7a253c4a70025203e01a936c8763001c7458157207205847eb80ab027e21dc8c2801307d20ec40b99205103648ac407927926e50ec600983b11e86129e48f9327103e448a1d8c0071d16055c81c81611fae02ac09f8877230a004c1f49169006a118c1d89205103648ac4079279115e129a402c7ef10f90ec603e801280d71e1c29c4013a5ce46148c580071d16004c7a1880522d20e540358193230e061c81c84c50c3a48a444a888b105e49e41d892c121c90ec640280071d16004c7a1806b02e6061c81c8193230e1314973918522d20e548c5861d07de20749a18fd700da49fc1f888592616222c93c885b11ca225442288bf245206340c88d811b0a098489193f124de463c8c4935b02524e6c025808b24ea463413882290d1e4924338864509de13b400283a70a520f341d883c722ed4e6e0c6819126224c8408982dd0e420cc29adcd811b0a029c00793df2492022c8c653438156052409452e7800e3a2c00993331e85201603580131e86064c8c38187207213140038e8b02e6462c902881d10091d263a4833c900b18749a183ee81ff03ec07f802a8027001c745806b02e6004c5f6918b0c3a45a41ca8895104248144459279108a20bc42d8805245201b496090e504c2448c139935aa58300dc2cc81eb14820eb41038fd708b20b4c08880e6a453092c0365205827e055c0b0903925c63f5a5f6c4bf097240e40c591869253062409d833b11921b4435f881588da144a273c0812452090a1dcc165082201ca035c0071d1648141f8806b27350e6e38085b6824f4dec520406ba40a0fd48b483952316004c273861d077201ac093912304e6205496082430666002c09c9039097e0e6c42d88571fae201446b811101024fc40f0817f231e15c48c3439b872a00d4231814907352056936925b11ae21649f88bec873712fc055889510ae205445780c9073624a2093c0071d1601b48b483952316004c273826121ca00dc2cc941114820eb41d48fd708b20f3408880e10032015a035c0071d16462c30e920507ea45a41ca801309ce04fc0ab816100d640e47eb8127097e02ac231882110ae4b9c457918709ea243ca0ac753231d504e0f58242a82321ec439930b10ae191c25c895d230d503e43984bf10ad48168c5861d22d20e5400980071d164a0c93f8fd7027e055c01a8463207212fc0559204a81b151c279524b8862)))) (q (q (ReplayFast.packedGroup 6 0xc40668f43287a461c20f84770a7a041c08892e71fae21cc43c845f24824a3445584ad076a15142a38551001246148c780c9081e1dac0a394230a2114f6066939d1e850336745800d22d200c41f19177079a005400384230076024c89180cd0222045c9738fd710e621e443e845f24824a349a583b5076e16ec46890e50a7a46142358153261e4d3a468c5ab04c6184410b86f905c9033600683e322ee108c745916900620f3400a80071b0236148ec80cd1fae015400c80df01c2116438283a705c621cc17a8381245e50040b993e4819b001c00691d921ca0f8c8bb803b08463a2c8b48031072a0f3400a845f074e21cc43c887d24824a34931934b076a14f48c28153269e265406684f3015612dc5f69039014e04da29ec00d07c645dc23b918708e63a2c8b48031079a117c1d3887d269621e49468873072a00540038d85081e4c0c2b784c90ed6234429e8069273603328ecc5ab00aa098c9c9401388ee50ca006c00d26ea00348c48e8b002a3d0c8b4943f02220f7ca25801323b1512e8b48fd708be4614235815316a1004e0068013289345dca23c04700b1004e003840f288e3a2c7a1916900624624a1f83df02223f5c22f83a710fa4d2c4399241002a108c01d83b508ee004c8c38069260615bc3b588d0a88f3a2c7a1943f001a001c8ec81170222098ca22c0592887006ca1b544181be1c14070543f801a0172a1ec19308664ce2a1dc43501164c4499c400d801a0f347459169006250ec0888fd707ca117c99383a702e6064c0c38873230e40e491584c5102550ee9ce800ca87315cc288543588e616ec1e55349886a4d22a19c4210b7a0ecaa16c64f058900367458f43001a47629f5d2dd0751097631581238c521b6a006c3cd2312048c8c2800d04ba0f929d8c0df01c21c141714995802a15142ae899503cd4c3e08380cf03f62bea12ec04722d23a2c018918921ca16541d4887d26964c3c009934e801b4614745916900620e547a183cd002a001c6c08d8504c62b6c8c6827f04ba45dc0238055020e044408b845b1fae11aca1b83a702a60034590802503d207bc43987e505320d8c055835d026a40e212ece8b00620972091c3e5008e4f547a18e8b22d200c41f2839d072a0f340038fd708be0e9c43d887310f221f492d928d269650d409190e5276250b48c653b1881e45a40188627002601a40a3903900c64ec2091cfd7008e3a2c00a80071b0236141318adb00aa46340838117085209fca19862110ae12dca1b81e9024609240048333019204ec9f554378422084c2d782e4a86b3a2c01883cd08be0e9c43c928d10e621ec92d8395085a4634a1a942d21c9048e91787e5010202ac09154358856461c216918d08020ff420a8047073a0054003826304fe01540839433005607a4310885704921314199813b207150ce01280a704220b4c0655431910622caa17c477076950b612981818c4207ac0c0542ba7861b6c315840ca837018421a86270b56506aa14c58d0751509e42d88baa84b188442d5423899e40e21d8c421076150861948726a83f02d422b541d804a084a091c1730245506e470922ca833061c047541789ae1b6a9dbd31107020b0a971c8cf115a1672916c40f0ca648163b6876527864edc36d488986ba2322409c14725c52036131922c89eb189c131865682474a2481c4015800e0054091841302ca05848c28fd724fa01c48728265224607ac27a9177008e016401983cd07c645a48c48463248a49441d344f58246001c93e90e5082601c40f58265224605847eb803302ae40e40558165230a005409f84f51e8601044068057020e072c99b843508ba4634064924924b6204a406c4f51e86203409181611fae001c93e90e5006605948c283cd282245a2406c123000e49f4872841300e207ac132912302ca46140ab9039097e005443d887324b648ac9249205231a05cc3f4c435266d13d61cb8123000e49f4872841300e207ac132912302c23f5c0198157207202ac0b29185097e017c00a813f084600ec13987ef0fca1fa443e8889116e203441f92490486463430c941722d2118c52092e70b1a015c00e84f4a82f0f341da845d0192125c27953d9885e49d2973c1111fae0f4422f83a683db0f4c9f741239d16005409f81231e8601040f69327039645a401880690ff649e49ec805683db048c7a18e8b002a04fc8bb9169006201a43ff87f70ff64d2c92d924124f207b48c684352672072c9ce41eda2d20e5c00a80070c6235fc6c1862108422254a0b82710486002c0f590e525ce448c1e88421072e0e9c1d483b70b7a07b2a0bc04124ea021c2198187230e131481c52e784c64b9a253c1cb00a9048e745812322ee129c8ec540d881e4fe63b58652a7b30f341d3845b27b1129e0238015027e001c6c08d85094e2b6c872802f00d21fec93c87f927f20a14a03c87700a94fe66c28d81000e45a456d90e5085a189c161868303ae172402e9189079a4fbe2ca83a8894f005409f8007231a1884214827f22d200c403487ff24b6090c0f481eb094e4392091ce8b002a04fc0038d811b0a0e5c01d8093224645a401880690ffe1fdc3fd925b245e49e49fc918d15b643940f593ef0fca46143fc940d058609c4142812310ee40e402e8155079a501aa08c463074d50366c08d850702075ca045407874e118c7eb4adb84c6) (q (ReplayFast.packedGroup 6 0x360c1f88411230a118c9c4945310f621e494688ab24c604242af939b019e13cc27b84ad001e02b405483ed097a1bac239847b07960f1445185bb07c623048c4858f0b01046e7a193a722ee0e747eb9169101a017c00690852906046ca42918528a6461c26a842b081a18645b38fd7271221ec92d882d2616011c40680351afe360c91888f924fe01c48c590e50496166432381eb0ea2090c123820524a609c413c827b25e2015418a82c310c61fcc0749214a90b52144065489801e090a9d3c80d22d23f5c006908529064e9c7a19233230e514c8c29487882252160af927ea8a7118c9c49415916a517a9d3c423007645a47eb880d274e0fc41fa83f70822104c8c2918b08c64e244398879245e490493183b7076a16ec2399453231a50540b9808104e21a0aa0ac00d210a517c8c3853b0a8615143c3941509ed514e0069085101a4e9c208918522d23f5c231938910f2498ca2f91870076108c4399241076a11cc946922f10f6496c474841323160fd41f8803528a551ce18c871ca8a7186c211803b04fe02040b981bb036a150c27b80c90ef6003c339863d04854e9e211803b2906046c40691691fae0034842927f02be46149c4887324820edc5b3938910f6496c4168873101a01c41258035072a0a6ca29923111f2003c8c590e50c3a1664a39824324a64e9c102886304f20b542f488350471520e00690851fae45a4a3e9038a90316449d35453901a0e5491888f92316514c872547f90760ea2a3ec0ab28f700d4947547197da4622a29c1eb0b321fbc43e83a8a87f02aca2947458e8a0d843c9541186be04ea9c4c035282148ce219819d266d48c613280709d17498c1f7449d893a12341da4b67812e448a406c00d210a36046c28e8b287e3d0c406842f16ce48c409f814302a240e48c280b32512065ca289233224548c6a1f8f43101a10bc918538388b64e2291ec599247948ce9c18e8a96cf3a2c00690851fae0534a1f8f43101a10bc919480d9d1650fc7a1800d210a36046c28b67027e050c0a8814d207246147eb80b32512065c406945128e151d622c9279074d51460209475262d2036745800d210a2d9c0a68fd7028640e4059943f1e86018402083fb005607a421a918d07e245dc0a89185027e20348b483d1099e04ec1999289033600bc46482530c42091c936926a96cf2d9c918ce8b001a48cc8424b67a87e3d0c21a918d0866461c20a9177072e3a2c4068b67230a12e49184b67a87e3d0c21a918d0866461c1fe945122ee3a2c006908528f640e40ae8875032e0214244855308ee2d94591857b013a448c1618b670fa219a45b5547ba87e3d0c21a918d0866461c20a83971d1620342629231805e094c3109230a8f3065c0cd9477861e51d608a939ca8d7040424454519d160034842946b246748cca38523d8c3648f2919c80d03d63a2c406802f287e3d0c020927504a601a49199450a8e707ac30e82470486215c1a584bd25e151aea1f8f430866461c7eb91771d162034017800d210a45a41e8810908be154c4a6c477114f0e9c45384ac903312fca29854d24562532406ce8b1b0a3604a1f8f43101a10bc40c937122464e0e006809d210949be30e926e903350fc7a18fd726ea3a2c0069085029a00b4a35943f1e862034217839d008201841e683e3103245a4053810908be00ac1d38879013a22ac99392752246067414591870b72154c9c183caa8d750fc7a1880d085e3a2c00690851b023614a35937128e302748915469898a518e2128856a6e30104a31939c90333a2c016800d210a0f34a34480da1ca50fc7a1804100c23a2c00690851b0236148bb809d22464dd49ce83cd101a04540869317082a0fec21991870aa611dc40c9039117b02cc01581ef061e066c14380869033050c26281770a5222ec45e8819110604a400483b4a62f022498b9274901b50fc7a18e8b001a421404e912326ea0f347eb802d029a51ac8b4880d230a05c4231939111860e9c8c388790a9a498c279480da87e3d0c9ba9371231620341f253719d1645a400690851fae0534016943f1e864dd41e6845f26e20e9aa37c3e526e951b619382e4a8d73a2c00690851fae0534016943f1e864dd41e69039015651a68b4928f88be4e6c94783a6a8cf4fac034546588ca0972a31c08924ea0454086931786c64c5aa30c453090d517e2a6895ca8bb0574a2dc0b302755166206813b0e8e0ceaa2bc47d08ad5156106802aa8a705dc2628128a8a309c4145918d289f1884121544d886a022256bc42115ad4f160cd93c4a89702cc43a8513289304ec0cd88c8a52f087c94b88fea87f3a2c00680912109508e1b087450675508608a8810a83f006c10a540190aa20c411c40cd873a03329cdc45f27354f96028830ea7a702ac064539b82120322987c40f0eda119c289524b8c4e018c9254015a83e1b6a006c007002a0034973c41324fd2fb621693d28fd7496c3f548d18826099c03940cd8c4e4f6a006c00d1e8601045f6400d801a03348b488d1002a3a2c088944b07a251221e4c5cd079147663b6846c801b00348bb804717db033402c400d800e103c4688e8b001a03348b48031002a108c01d92e707a221cc92083b5076e11dc2dd918726061dac97a8614932b1dac92348d1819a0172400c6f9284114f60bf8800819b00347458015000e0f341f1916922ee) (ReplayFast.packedGroup 6 0x62c29d54d3884a18843e25343897e4d0a45bc45d03f1208641088b6a9a30e9c45a84f2a99f228c44c540b8222502a494c929026d53361f2805ca99718741235381a7024ddaa5dc31b2975532625f83eea463104c91854c7886a4ddaa62c0412691530e3cb879105ea197635f87268cab19541fb865ca9831ce4942c52f250952fe26a8138a97b00ac98e8223061d52ee11c92a5a54a0dda926c6d30d8e08a4926473b8e761cf420654b986a21dfaa5bc28f0322023242cc4b910b12fb61f1804717d952d620881650a1952ce39a92f0a9631ba4277875aa95f076c1c653d9809a4f62a56c72f0efd52ae1a48372a9531af4365846ca94f1bfc564433d825a0cf2a52c6270cb1528e39c8794a9431324218840ca93f1524221521d8f0e4872039c26100e552761b38798a9371584a4cc695088525762a4895ca92f110c270c4e10c81525641b8850a823504443a548f8466523c2ce549386be2322a48c4070cad523e4568832a91b101c286548b8c760ea29fac56d00d54fa60b38072a723056c43a406b886201aa1f7c3ef24c613c2994c155031621d2989c7110c21048e32e86570e76048a937c263058912761da849d092e0322930c43303260222914c76b0ae614442038652a3174ca40655189870e0b12404c8091141461642b8896a2ef02ac25f93e8a2d3225c221508584a63eb281cc8c90279200e20e88029faf07ac1024d8588863606441889a901b12fc42d4803882e106420d9083230244847a0917b03264fd22e4c09f1d21004604f800d8b92011c1ce880d002204fc02f800d210a36046c28803079a4e441f883f508220f141e39185029e05147eb903910ea02cc080802b027608941af9313061d43962b6851090071724023839d101a004409f805f001a42146c08d85100645a49c883f107ea104420991852316051430e9039016621d4015813b03d20ccc1af90e522460944123926d11ae49bc8c483e326260f141e381010b9a0c3a872c61d002204fc40692c12452439412380371076498248bc42b078d200e4068011027e0034842948b1fad172648b9177100617229c8c80d00223d0e09f927e96cf13540d64917a2ee0e5c4068011027e017c00690851b023614020927f07e20fcc2088413266e4ddc8c2918b04e2053c0a293911fae40e4a0a80b3224600ac40f81e90c3a245c2c045c99e8652347eb8b6721ca2034008813f001a421493f938f00da0fd42099169230a092c8c58037028a18742cc9039075202cc43d813b24b60ccc2e44b67802204fc406800d210a4b045b3548d901a004409f800d210a522e0a791852913104493f53a78c4e1a128c3c8e50ce109de22c84ac81531c0c9d340118022010402a8011101a09dc054927f07e24cdc0b9858f26ee4e3c8c29169230e0fcc020805f001a42146c08d85022a04341879383044622bc015922b014e02cc0949038a90702c41875415a8a203d49ce5187901a10448c283f504ee004405484bf097240e48c3819d10e909de008880d01520034842816702b6461481c9415230e45a413b9374a8e3509c2945415901a02a4008805f1b023614219804102364cdc9bb81a1282a0e74a385415802202a4406804102ce46140ad9039097e003484291692906462c93e90e5006e01641e6845b2829520e40680a902ce46148bb83971b0a36040088433266e0684a28912326ee09c40b9815b207212fc318881f290652161258d7f8c3a225441088451afd520e6c28d81002202a4406811b08664cdc0d093770082017c03883f328e351c45eccbd9061d51c60208223243e4e72928d25104095096128926ea82b4e0c45a83a6a7ef1084a125299a62e46360d080889b0700640714d7fa91204a2414c4330111206601b8599075917264068247253207ac89192c121c902be30e8856802302bc1fa80a9002240e4059880d02b604ec43a835f1e86104c8c5916908224614006908508b6025c89192c10676439435f86cf15be16642db8b5a84ef0f3422d80ad00062062008c80d015e10448c284bf01523d0c13b9169001a42140088429084646348bb804708b64e0c45788b3245649e40948003074e0f341ef9470802320340578411230a12fc0548f4304ee45a4209918b001a421430e8011115e4e0a13bc00d210a05d413b9038815f3d0c40680a922d202bc81c84e782b649fa13bc80d02b60034842817302f621d426a9186815f50548c280af230e109c22d84e6815f09dc057917689cf00348428175101a025c038912304c248c4a4190e52316004401b859910e60eb213bd415230a12fc006908502ea011c215845b270622bc459922f245649e4094800300120e9c1e683df078e46242e4918d08520044040948304ee448a057d415230a12fc006908502ea0e544068d7f1b0600ec211809700e2448c12582612462520c872918b002200dc0f5859909ce4fa446b882910e6190c323820504fe09e413d80af040e07b43a993f6a9072034918861d23155056054938f10194e9e10782e29147187442d47518f0e19fa2c7d33706c64dda08dc43303464cda054c11b22ee011c9e680a88b0318741288242897b1874121447b82d649fa08dd16907a202a64068fd722d200d400690850152046c93f845f28fa40e40af9233230a461c056d415074d02a69d39177008e3f5c8b48035072a203400690851afe))) (q (ReplayFast.packedGroup 6 0x6fc17395731c9106d64db806300be0084030959903ee0854957826d143e0a6c15c82c913e2086c1a581b513264bcc1ac81a514f203a407a870f127e0c8490c952c836b01ec17381b5037606cc86e893e85cf018478341ab936e018c0108061042655c443f82e70356264a173c9d700c6017c03089cb05ce39146fb81751c59272e4eb89cb04a63c9c0dd81b321bb2a1c4b780d925a921fe4eb95850042084c86e957114720aec43f8a65132606e41298f2780be095472b4a6580c601849ca487f93ae0084109805f00c20b9c7228df70132567a173c06105ce024412b8f2685cf095c8344007800e2a1c010801705ce015410a811702220b9438295a285cf56644eb959d05ce21fc12b929c90ff275c173806712de001c543959d00c2110404a89b72ae2045c0888a6513963b8c43f8f2694cb2a1c03094f72aca156c53283931ea90b9e0038a872b3a275cacf89b72ae2045c08895a129ee0b9cad1ca650df2127c55355a180be01844e58d68ab3f017c73282551d7956760108212ab3711040064007802e001cacbc1dd00a9562e33487ad0e6a52e2003d597002e562c161805500c6017c03081d303b2264c4b7956b143e04740038efb012a38c2ab5c0632ad5566602f826eab2f00844eb9585042655c486e81dd0589565676e82551ce1564e39892f0ab230d943cb558f8e5e1e02ac6c2b5136d562e02f826cab130084ac3c8010429561615689b6ab0721a4ac0d2ed0efd45de0199176930705fc4c1557f86120a62566c7350f012b165628accaafb1cd42908780aaef1be4abb552b8fe654aaabdc35907194a9618d92a5046555e619482e4aaef0ca4394557586521be41715573812a0032ab8c01700a955be1e583e494c325ec54b84ef14c155b641a8232aad70d74943556980c6017c0b481d92aca05baab3c1eb24a5559606c840907f20c9c17294a70e0a142a538c6ff05c925ee4bd84eb09da29c24bdc96309d225eaab1d279111555861ce839f2a25557e0c38157261249fc00c955d87e20222aadc78b032a14faaacc3090525555e5e78054aaab061c3f4555383d64922aa8c04d0055553e3b186da85c30c9c170554d81464272295c04d113e14ac47483ed0cdd552e02093810396021aaa4c5690885551e1428876aa8b0a2c9ec44d7a30a110a25dc0b30976135c9449543a88211a4070554191d219caa9fc01b0b720f1a475c671108a23aaa9ec047078d54ee2c185d2aa73041c2a281e4aa6f496c1235535816e061409b553383de0842a98c0b1021a038a33ac5af0b4e1b6a295c42f113e225c47488910a56149c0b98473011e0f2c13885bb0ce9073e0e79326a9230fd4a48552f88364e24980949aaa5b0c84118485d85920d3442e45c38afe170aa95c9230f0154a62d5841304ce044aa93c4bf028a04a2a92c8d90c85548e01883a6885310a47fb5009a70622bc459922b24f204a400183a6a0070e9c45a84f09fe704042424feb8b56195221cc193264d10a62148fcf082e3fbc20e8ef308323fcc993819301463ea2214c41d1de610e48018e27082e3fbc9ba83e3246240247f58429201510e620e8ef3082e3fbc20c8ff307d2092c8018e27264e064c7f58fa908724dd41f1923100da01c4804900b027e10442c88ffd2706116ca90c8b3274b49e41d25003883a3bcc20c8ff3287a027c7d44429882a0fac2c8900324d2235c46d83df24da49e41d480050852106c20e93a51de510a620a83eb1fee10a49d28eeaa0071a743448ff69fe73fcc20d9002879301441e453e5809e4f92a8fc9010bb5547601280e2aa370d6ca8a5519a92a0b6a9edc39d27b5545e026842f07895456195838caa2703e42435511827604dc1af833aaa1f038c0128214aa1b507c02a4d839b060152a6bc42329ad3c9629983670f2d2f0e5e18f1b1e4a16447934bc3978616542cc8f8497873d6c2c98f58922f121c48b8484977f1a94350912e8bfb17f45e185e5177d542e13194a4aa1312141e553bd8ed24ef2a83c1eb1cbd53de06e94f6aa0b03dc079c0f3005533d667a8ca70136333a67ac093014233d2672d4fd19c9207640e889caa0716441ee83a8aa034b7403454ff9d2602547a54d699cbe025478c4ce59ad2339404a8cb8a9fb53f404980a119e553f6666809b194953ee2d193c2a9f3173c1e554f78e0a0b9aa7acdf1013638727b9cf731d02382404d8ebc9ee73dcc8a680951e713dce05080931ee553ce73585991da953c604d8e7ea9df028479b54ed8076108c04054838136449aa39c4190a9e110a5dec035074d17de2fb8bbca097101c1fa8652a05f1b94a394d518dd60b643af87f11235313e2f68b8097cb217c48945fd8bfe17a462745e78bce17f43008be498e71c54389867e98b318343944c4b8b22164c6a84ad9a05e1a9482548f395b223cc62584970926318a625cc59094231ca479c4a511e6126c6294c498c164aaa301c0e701c20b2ca4145f78bee180c30085f317c1180e2fb8be70bf632522fbc5fd0c0617dc5ef4bbd977a312c62485f918a1312e2fa85ff18952ef65e08bc30be22ef2a75c61b0836215aa74c17308e614b2a73c4b90832216a28ac03b076d143e28783f50a290cf639f833ca9cb498c27b54e388ee12b2a70c13b292604daa6fc89110e553769a588eaa44f489c03454db82b24a22a6cc47729af00ec1da54d589aa) (q (ReplayFast.packedGroup 6 0xf929f4c45f17794e6e086939ca72f03d498b539581ea046223fc0fd08fd494601b92508977055425d48dd84aa237229ec4c50a7948a6207922890b3106442c53598836526a1d8c03707614cee01a939a82830504a3e51a984c646a2557c319155d298609f8a60a66b49c4ac453338ae2556a423c7b1108d17f621194d88bcf179c2fe4807864a52ba0f6c03703d9013e0278806824f098c0934a41806a2902343c3590d0d239e2ef88e690ff0c6443f451588461452566c34f15994cae21694f898b31bdc62c5329886a52da5e9c18b17a523fe2f188fea5fb4e5c1d452fb88224fa296fc7d325e9238607c92de8c5b18b447052ad8e2e4ab295dc3ff0cb1091e3108246a51f0e742065261899e4f6a91ed301075148663109536a353103c2d5821709ea084c0f781f10caa1dac90c801b235148661f185db100218428d4d1a900b546ae26781590a2146a697a861680f301e412044e389c619028d2c4b90a5111fe07c847f2a85468622d83d12a45463e0889334947f28fc33f518383120dec0f1517582ba4cea897c25b2479424620d869303da411698084429fc7053ca29481b80b20114124c87700b90486055887b10e621e492d8857251a092409080c89027204c22f881b24f2548a7a7c45f10313a5e1b182929b3b16ac109415f82be463a6cdc32f0e4d057e0af8e971b3a366c7f19091014202548978f4f298a010493091ab2342106c8ba83952352460c2a78477208a46940435045a98a46ac0b98187208a131429493f7117546a66ce8d9b27b246961439199850643c643b939c9fc7057c04f8e9682bf057c8ba46339132110a0afd18f0c663f8c01a815f208a02ac90c83cd21e2050494751238496104403850f18c663f8c0af904524320f3495d9199116712fc9c48463029221e4931855b09e518ce8ba815f208a4e3c8cc84bf24320f3422d800d0ab618cc279813f028a448c84893cf1e9d18ce1ca9219079a22bc459926324f222741d383a5006e43c493e91a90b2246941f19183082e110c3198856a433486484893751e9e02648c75219a5f648649ba8f4ea5f701bc8cc800d0ab6057c82284bf25f604fc0b08fe308ba13cc4599279271245d240ec81d259d4bee8c783d5288e460a0afc15f1e9e4bf40ab92faa5fb057c7a7921925f7424404c800ca5e70f3c92f415f808248ccaaf91a1212201641e6815f24fe104400691990aae106425c9175072a49fc20991a9001a187442d8857113221cc221925f177e4b04878415faabe010402c83cd212248cc8d0813f02be056c8cc8fe328a645d20fcc45b03f14bbe069802aa5d313ec20652d9881a4b561cf9358a59f0504a1f52c584ce196a95dd091266605948918f4ea5730e5c25c841f10ad4a76341868106ce18bc29987948e931354994413382661d22928d2510751486600681b122460f6c8ba5123a12245d41ca800d083a026c897806f24fe48c4960806d23320fd48d490f1049618740f5925f10f621cc92d8857048e12e425f8333234241140c58138a1bb04e409e80b302e1112e22584829e4f12e4a314e85872a52026b4c3d715ad1a1e0e895148d031a1c1ff8680955f21fc95c902e955702cc09a4aa7873a01445f94aa3883e50ba3adc7310eb52a7e37387310eb318e43ac4a8780c6017c9dd4a7980be018474680951e89299638280dd28d928e606c956891cf088433388e6943f102420092cf03a214fa504c6e10bf227c6191871c93af0d8c14c49b78cbe1dfa4c9c34f2af92626205840100c24bf414a48478dbe17fc38e42d98dd60b62003c007108e264c553898908160fe432987d3136d26264c98989154d264e003840b07f2194c423899293970254795499380c60cfc50f80611546563497489931d0a26dc3eb87c914722abc18f83430e6a0ddc43492ed2b161dfc4f8865f052926de551958d150e110489149938f361efc3d28a39155e0d6c97d838a9313001c20583f90ca6005c97a8054908f001c20583f9108e195a43fc6e505ad211e003840b07f2194c4db829b25b2287c43f8a39057227c44958847154d25be192893f8dfe0b8a495c7d5065a491a423c34b04360b245518709064600342208a870fae24fc3d28695155e53049108a79132603c4423487f801a001c1b482c304e24b6450f8343136e0c6c1648aa304c6092c14d892b00be018421d887f155e1eb439a8d6906e221a442f92ed29662b343bf84c503d6198c970493f80be01847a780951d2d21fe2208a8706360d9491087c929460a5c4c9852f0cf629e454f870f01e2087c2f4940085cf01ec78342319c12395c04c8ebc836b036408c41ab81b205a2003c00700c6017c0d581b514720b9c4c98989037221fc11880bd02d225bc7248853828e4042118c1ab036a28e449f8aab037226dc18d82b100be09bc0fb89cb143e214cab58aaf13e21e8c10d837710da20d411849cb8372018cab890111f36047406c896e927f06e403192d9143e55c4a5392bb12dd21fe00381ab00be008496242e7800e018c03082e7143e0d7c0d280f52ae10b9e00381ab036a28e41738a092656145c97789b706360ac40318061068655c407a8a65034a04644f88367017a086c557887f11c61e6c3d487a3154e4bd4555487f90da21a4427883525da0b6411c8acd0dca17743cd872b154d0b9e977805f2ae203d408c80d912de) (ReplayFast.packedGroup 6 0x10447a15625806e4fbab11c2cb059e1b1436b85b1042958861389612ac3f587c739538d83de54cc10a824b2719522e00580012916090ab0fc0a31c9157be0d094792c194f4e9f48e26a76b3884ac68e0ea1b703d41874ad7a4822b5a56cc10d0162041247ec271225d181eaf1842f15b223f49bb937507c6436c895842f26ee4cdc020937507c6436c2d980a320d2431c01b822f0b2a1aac30283a90b7621ec43c927907961fb4946889b0c0e51cc86092330a6240549da855b0952127c85c8411271e49fc7d3813f27a54ed68639069045e2f5286dc2712bde436cb0a9058a1b709c486d96150ad2164434e961f10f621e493c930b24c6226c22183e92c420fac9da562180da01c409f84112706435ab0fd3e9074a3eac22d938f21ad436e13890db2c2b497c43d925b2c27187412a9412abdf028c13886a5225e57bab01d045074944be2c8912eabdf09c49679066a25f18741289613000a4bf247ed5ef15b210bc02095e32c06391c72e925f11fa39fc5f683e3078e16ec89748fda4be49e444d887b26161a742b4844307d623f49345603abc62b640519602ac134c0492f56039c8a57ae92f80370b32580c43d52618c364bf28b0c8991e7a3e8e9f4925f1c252b6621780412bc657ac9ba933726ee0f8c0b98fa315b2458483e92611f9a4e3cb0a91572062402622d84bf028a4022930c569085e018401a93e908be04240a09279114e40c444d8473033a567c1e5915d22ca19e47f1926122ad2b667d1842f26ee0e74aee937507c64cdc2c7804100c22b64b0f960903420bdc1148aa728120f2c06883890a62588cb10906eac471a743469162ac4315a461781bf16dd587e21793371f462b64b0a858f2c1958561ce95dd00c2585256cc42f266e05cc9ba83e315b248ccb0f907b1f32403c30e869d0b2200d49bd92fd224641dab0fcfbf0282409256ccad920f641e47cc869d22b751cc8aad30127d12b66b0f869d1f96456c0a08fe315b2521c8aa561f872a58649f4927911365876a399126ac333f24a39861d1132225ca7395991f8e521c7c44fa39f465862b0dc6990d564802b0cc0a32119585e0a09054a16f4c04a394fa3885e4ddc138839d2bba4dd41f193370b1e01843528fa32c2e4e3c0d082f703de2a9ca0480d3042a163405190b710f64c2cb0350b7874a0ea4002961308b642dab0bc42f26ee09c49ba83e30146585c43d930b284a422ab0bd3e91f4a584c0029502ac2750949a985809f4710bc99b839d2bba4dd41f180611f46584cb0ac0b3154e51e2b09c42f0b1e4cdcb06d39b035142fe2ab931a9f471a940518fa310f649e4985889b28e6509485f4fa38d4a4fa47d18fa528e62364a1255ebabd639cab05c45907495826b06839d2bba4c9c04581a0abdb10642ab8442abd757b4af54bd986ba0a4a0d0c04103422f62af6d60b10f65844b049503000a509446b926d2bda1602b05d60b2c230f8c9ba560f804a0842b06c1a3051e4fb2b05d30b284a58260518e54ab9f10bcae7560384b64c2c30e96032c0f094491d56059b720f4c6e45603a4b620b47eb82a5282557f625f95fcabdf395c0518e80a25f21ec474912f1d061a3420d861b2bdd44be43d930b014639648978e44ac030f446dc55ff84ea19caafec14509e54e46059806107e60fd4015939103de4f12ab4c433008255a2967c25b0c3a4b3aafdd4eb112d57c605b813ca59f4b3caf855f9899e144aafbd58d112d57d62e59290a6470b7410852cfa6a6504a294c177098a14a2430c4c526464b3a3f3c8610fcd517e0a7846328bd57ce2678138a8e312e42a69470a9f31354a7c55f18b32096c3214e97a64e3a5c9ec55ef8ce257b613893d8abd7028c72b55e981463912af3c3df1d75579675d83d31d51578e1e69374a4c31044930545d899e5172af0c45f1f61577e22f8ff6abbb0184020931cabb7085caecd2d30589575e16e8216abab05c4a7c816ca31b01248c655d3a2063f8c88255d180964c5aae7c7150e2e01341e555cd830e04e2adcc2630b564c4c10b82cb2b71572e84381531f35572620d86952b8f159c22155c580d2570e96e83a6ab83094c87755bf850e0644043537ba7124dec9a155bd883610648f94439a7b20a1c1418439085e01341f183c7078a017438a92090db221daaddc38702bd56e69b582bf05060a1c9b195b787020b12adac45b08be3422ad9d06b0d2a41b2ad8d38925ba4d3aad7c41b082e429aad6c55b1f4143368668555218543162a48561218956ae85d8549218556a60f59250ab4f4f641438283264e10bc1ce804100c24e6c9ce931d022a5144a4d95a58e2a0f2aad1c3e500b1568683190bb289f07aca27542b881e50aa95dc3f12575567e20d869308855126059944910e956763109468ab331064ac6c4c510ad518e25c862128c5562621980412531561616882cd027510a620d842881f703ec07a80deaafb155c2b591f4aae302240cb9316aad710ccab4c19d01114a260ac818725120064044556581420032a0bc4d9282d556e38d84b4aa87211445055378866064c046552d80520842047c433011d53e6059813ca9ef1c0c17154d98d7e1b3c2da54b7809a4c9ca4d83caa6c74c449b154b385160afaa57c77d1935526e38b8101061d4c4e38a9312a903227c221547d9126225a3e2c4250f89514ea8a82c4a87f1bec2da542f885e))))) (q (q (q (ReplayFast.packedGroup 6 0x684020839500aa19e4ad78bc51a92307413886a5008201846bb8119271e35d41f883fb24fe01c490f824b03d218742c04d758082163c6ba829302b60bfc9c8927e9aef0c14aac4d4984e2010403084330236463492b9631052654cc17f824b1fa258ca5e2d5af0d4a01041ca806127024ddc04383f107f610cc07a807104962f1408c938f243e07a430e8d490b031604970925b107a227c47284432b564c6c28d86729a9309d48474bc581ea56bc08382f5022a06a4a43812b1a9200ac0f49249214e430cad58bc51f5119e602080550d4a10d4a6387e904e203d433c8d771aea0464a43832704a200142c6821503d2160440f8d489f57153c5e246798d4a51bc3f4804100aa03d4a638271011619e408c93ad0b1a09440024679a98e10d4020805500c20454193832f103e09c4352867900e2084420881e91a92160233cc2710d4a092c7d58411099219e47e8c58d0009192643d930b0c91001630e960725fa235c002926d0b0119e610a8029081a19e43084fab8d4a18746a48581000a07a49d492fc9a9320fc92d9279113e4fa4ad684429833166492848a5ac5a187412d8f97201a4dec83147518b3216448334597a08a497a0d0c04100c2028c9ce810703421a74350868d0b2e22943a8938f022a043485f8d491832437c8af914522b23a2e01b847708b6229a60cc4350fd2022c9e28d748ea3165c0d0868d273a041c0518c1901464e740d0869d0d421a342cb94c704e258543a848a5820e07dc3a8938f021a42fc6bb915f228a456423b88a49aef10d43f4808b1d1635d23a8c1070ea230668af91451f9e15a45e2c47720611d4621a87e90b1e03d40d484890232521c1888327065e42fc2bb846b178a08ec41c890d0ea2117c22d8fc68ea3318c8178c188b2f068434686a1273a028c020839500c210cc919811b231a4ddc138946f0ea2165c9c781151a920c3c146861d21be4514819915903d6095420b84bf25c1352636c86c50dae4c746a48d6d08d216dc2cc88dd88b6299a2cbc433231a48cc08c832f0656165c81981411f9d165e219937704e248ccb1685970f0e1f743a68fd11f56187446e475188664ddc138933702e6463408d923300820e540309035271e58c43a89145206645641498417097e0514a4295328ea34dd4219933702360104030808b2bde4eb498e8d770c161d4281ac433231a48cc1ca811924ae0cbc19585692c7e105c2cb87870fba12f43a68fd11f123f1c30e845b29913f462b493e908be050443c902b24c6053c27b4597a06a05047e844bd8f0e15b43f041a1a73a028c1ca946f034242942cb9637097a475c83e8899112e3cf492f90d921ae437c25c94eaa3af1044a4380710496475a25ec04100c2531c3f480f5035212f40ad80b3022a58ba2cbd0a5008258642cb8305061203d4b1a4597a14a586402080610b2e09c460e8119271e41f444c92f7107a4e342c783f107f649fc038963b243d4e3602080612c620a4c30e938c983b0bdc9d54597a14a58640fb85dd020e0104030938126ee021c09f83f107f605cc038824b0c3a12f405e938f01b2487c85f857720fa07bc0f888991142176c97b88270c8607242cb8bd7183a320c18d821f2a3208e225ec39502320bd425e81a8ac330e5421a87e90116163c07a81a91d1612f6a43907d11323cf49f496188343028c9ce804100c210cc919811b231a4cdc9bb8173034258ac25e938f04e20a4c30e82232c82092c036807107e6487ab20c3952c8200dc2cc92fcac83434c80c90d7082e12fc0a28d7eac7b1664930562b8082022c25e81152c560c3a25ec5692c7e105c22188991e7a497c9f48faa834310cc9bb8271231a046c02080610342495cb18829305fe54ccb19824b0b1a18749c692fd11ae001493684bc834310cc9bb8271266e463408d923300820184045963d271e06846b686d90d8a4c7422d846914d558f62b4963f082e110c44c92f71e7a58f49f4858d074a187422d864322463f1ab19c43326ee4cdc8c6811b0082018492b96330341495e2199377231a046c92b563fa05205047e1563d907a58f29d6c43326ee4cdc8c6811b008201840d09631275958f608c8327042e0854b1dc24b2c7307a425e562ba63e58aa3a8c4050ea158de2c783f12c554afe95f871cac6b0a4c0435633ac62088c10a425b806e166412d92fcac63045406c80d32c5f49fc1f994bcabef0b2c9d6c2cf0429475e1ca91d724be00dc2cc927925fa226c30d95ed22bd475e86c90df203257b430d95f6a14b105c20c913ea0fb110caf690158ac6454a47ec6a5082a105c20c937711fa475a6bac58f03524cda6a1d61f0c0e0104af18d7520fa42946a190c10a9e4054949c10700a9405623b90311f4e4e3c85c88a588b6229c2568001114a49045514d43882e350c0208395086648cc08d918d266e4ddc80a817300aa041c94990b926f6156c25f8fa7022a0c3c14690cb0d324fdc319529388224e3c93f8fa7027e00d49f4845f01564a4a6bad5e30c0e587c6ba80a32286457420b855700820154083847720623f349c7915708b612b445388a500024eb2818c03508be229a745c04128f2056c98f927e9aeb01041ca84332466046c8c693770146450c6ba9031082e01542b481411f9a4e3c08a9157061e116c25f8145051a13cc8b286211d1558b6208962b84d601c2b14c1292c4f) (q (ReplayFast.packedGroup 6 0x4f3c7c8400580de50f4ade86a52abe0e548f9904f0c36096c886939d279e041c7fc825104ea00d422f93e90156001409088790b1a07a4946918a8c4718cc1ca943d00de188c8b2915d22ae4b8c9f493cf1f99188eaaf806f0c45348698083a68c4750f41ca8d211a4e152420c8d6d08861ab434c86ab2c3634a443986232c22476a311c4770972490444892b915460ecc29391a50c46189401e83530b824d1c3bf4d6d872a226444b8f3d28c634a69f493cf2015349e82991ff097e106c34c855b0c42135a690d1f123f24144ade8699098a18848c294728c6718cc690912a9a4b09c4b0a4d23872a1874451885707de226443984430c720e92690d3290116010447e806f1a4218dc34e84b90832531c13883950c3a228c42c88571102496c43993892916348c5f693cf15463f0a691d3cf1f9534866b78d6d280d23f6a1e80411ae635c4a0346338c6634a234fd60928e518ce352808b26520e54020806f2aaa18cc20c86370d3e501c9678d208d3f10649678d228c671fa40c694c704e20104a1e808b265218cc20b869f17da36fc6de94068d3f50f402088fd0d3e573c9e893aa8c674ca40458041287a01bca6382710fd237540b995550d4a0e543199407263e3494128927f097e04fc6bf46339a4e12fc451855b0c6537566eb8dd5280d34a60459329008201bc3f4955502e634a46ee86ad00aa21dc0e981d10e221c4c3f08dee9bbb37746f185490832110c44c88971e7a22449f491a508ee37945f693cf1fd937966f184191bba152422188991e7a4fa444b8891234a11dc020808b26523794ae794069bcb01047f683e52699378e020943d01164ca46f294069bbb010404593291bba501a34fc69f1bc53a0613a862103d64b826edc459074d34a66948ddb263e4dec9418d0e903f165412695a884930f6c40f4191885e0f1c99385cd0322092265cc4c51145207e40f81a1287a39f47408cb91d061a34a3988991e7a4f3c9f48e149973010465c8cbb275b4f44a1d50358ea640d231bc45b0ab60e54a3988990c6e539a967d473098a533a8b0c419293d3e8e3e5829690e3226ca39481f903e3a4c35281a1287a01049e8939d020e044408793dd08d64eb402c83e3091221c4a1d95dd19a656d4664847714bd21c61ca88711f4651cc44c8f3d27a64fa430d94e71c3d3e8e7618e210ab634ae8229388903f06849e78e930d4a0684a1e8041103e34ac21a927504e23e8c93c889b28e64b3c7344d2b8d4a34ac8b09472903f3a4c0d0943d00824e7408393ad00b20f8c40f93b519a632a47d58cc8a76b010402c943d020e4f7408793d100c250eca429339010e0fec13693b510ee52f4a99941d0e060b929dac3fd0d4a0e541ab836506ba509c2a281d9088657349da542783c6532410b860f284e1f842a785671da553261fe83f114ca529c285548580824f4498881d30396516c1369532a8b7299417286ff0a1d4eb60d0943d273a041c9ee8e93275a1b6436286d72bba32a466b846d0b62117c2c88a66a76b226444b8f3d27d24f4c30d93b4a84f2f5c1588c2ea84b1b443cc53ddab9e332c6558fab19a94eb60d0939d021e01049e8943d2b464eae030839d085e4f649938191262252f411493a9a55a0f2a9c8c357071534ae7348d2b1da149ee1d4927b0c8d4e3630d842110b54b8ea318872a5030d6c3cb5257897e228a924c68d0c36166412a92fc9f13056c036488f9f9256347c444c7898e223a8ebd25b2c424f625e2c477178944be2398bc4a1cb4e24231814f29ca21e2853c5d10795429605981a8a0fb515c36d505f8e42184281ac61d04a2191280bc4c921c93d0e43d925b282522c630d86448c6f0fb479e88b1074a18dc2784dcb8f1a1d2a6b1c58d0749355e33d83ca9a8b056ca2d48c18afe4b8c2e0420b9182233c47f41a1abc606846a28ccf1b9e35ac10595eb1aad082e81a8d6b1b9e0bec186804100c210d4a6382710d3e372c02a811918e64c4c20283f724fe01c4105921e9a8b0684af18f431ac6351480b903586160c1c17d830d00820a4c9c09377010e10cc0d4805502b6046280bc6a5298e09c40518251225e00146a0858d262535160518d449fa31ddc3ee4f43834232cc0518cba9aeb497c43d925b086658849bb4c53a502314a6a1c2b514851a7e34f912e983b04549ee4529898a509c2944bc5821240c2001c0032456549a303c591006a0ea40fcc87b261650920d0c00d2bc6181cb0f8d43034207e48374679897e53aa2c0cfab20f107e60d083950d4a160433c95af273a07e45e28d7520ca41ac60e94730c36521c44c94e720c535d6352925f04b649e430d889b28e6430a5e2c271020e1a941ca843324664cdc0b98bc5271e4b3c835900d20c6156c25f8d49abf6110a5e2c6a5178a497c12d887307da186c91590171f524dec055962921752f168068f97006a4fa422f937b015621e4831928d08223d0c06441f98d4a56bc020839527024ddc043813f086603d45e28119271e056c60e925f04b621e430d9263218607e485d4bc581ea041c35282f5022a06a4a438bc524be096c43c861b24c6430c85d88b71f513076832906b183a4032695c61b04b5307630d88a5ab1a225ca3946798b021a940d08435298e1fa4045858f04e205cc9ce810701ea19e41878115114a06749678bc5a0be41947d58f968cf34b3c69545818d4a) (ReplayFast.packedGroup 6 0x1a842b393ea9f77442488b8fbb0d424554a4f501f830a50f4463803124c21a2c2cc94e5203e527c006501f8efa00c493085990d16186c0c28041072a226444f889727724bdc79e885b11d251a403493ad074e12dc339813f0e9a11641389377010e0fc40c38513203d53968828fb529934554ae4549f8aaa110a96ed34f25ba290227cc42509f148ee3a993ac830b00341ed818487bf0f7c8a683d123a50f7e1e6944707bd47b69c98058819f21e494680ce9e4f1a2434591ec8c831c0ca3644f98ea6186c1ca854b09723c9c1f788d7074619020c2c1850062095c27c8591075221ec98585912476057a27cc4f92ae63d22a07d40f2711522e9f284810795521608380ce8c83186c3458640a8771d4c320523b8d3648eaa13c5990b2243aa77fceff028e3baa9e5c11103ce0e049e593b0a7d7190c1f58442a7bf0e9c92f95e089f355cc27c53dd82c64b229e9c11100b919262cc864924bd33de16e93e4922b166412d44ff801a057cae48f4c89f313e40c281b1229a0a6c773800d02be4fa42b386a11006411227cc2570c62019467b891527a510de0b180df01c24ec417a832503ce077c2b784f909fe06bc21b9458922b044402a801902c624549d853d3a29a0614006815f1e8a3d049dac6a123f933de0888055003245340c2803119ee058c0708459074e49e444d81b1053600340af880326df159c829c6a1088533de00c8111030a00c467b887910fa498c9a58069027e038422c815f26de3d1267bc03107520e9c2c6845b26263db467b9052a75b1a2c45853ab9dce56c47a2536f82961d4c2ae84f11df612e49a2c7491e8d49863459260a65309bc15f50a5a4f2226cae44185a14a06149a29328a68f0f6c1ef5345879a0164023809507bf0f7c1e891cea68704fc0345329830a42941ef83db1ee14c1638887130fc14b3e98e8876a52b05cc04050a5aae600341c382c50496061401890a51e914a2602383e4a4f749ec0f35203850a480a93dc0f503c5138630d959f09c253aa839c38720e547f620b83db0ab641148d04185830a0e1c31880650f0947ce30d868d0c8547c692d9620830b06148a695731ebd462ea0b813c9ebf0f6c1e88f5ea2cb0fc429d515d9192508c3ef4185aae606128a6c3e3288d06161c39399030a45342b98387277a00c4161914504e2457417a836305ca078c09f80690ffe1fec92d92790752457e2c69639042945761c38573228a0b0c9de829906160bfc17b81ef10360b9410a858d0c1e1f8c3a6861d24f545360c28573070e0b0c3fc828519d633a443b81e70d7650240ac8721097a4c128a2c1112529450e43b9408830b0e1c9cc800d030a414e7a2803108b6156c1d3927911363d3420d868d088506161c380310ff20b0c1428f452b62061403487fb24f2414c1d34185827e052c7738ceb19d23bec08884bb016606149ef4cf788b233dc1c987f90222543c16e9408a0e7497c43d925b1f99414e22d8f449f9b58841614fc995463c8a6bfc1070e3212d268bc227297933fe02683c499fb00c4285851108b204fcae248fd88b63e82447c15d099e512a322c15d2bf11606b1293012b3d00168298d7f000a45341ed943d273a4f3c8ae8107021e3f342a79031096211dc8a14005800a095c2c091651afe0014447864511bf4c9c0c684b0911f022c9948435287a4ce40b9818711fa33f48158d17280a33fa322c00d1afe237c00291650b020f6ca1e939d020e191493c889b1f92223c8a28fab22bd223e346961c8c8b18741ed839527d2548c7e78fc908b2116c3468899112e3f1c97b88a3111e191425b928902b21d341f885129f933f3c7e4868d28e516060028d7f001a459412b858107b600c404f8f9926ea4fa41f1887d24f241ec9a5889b0d3a01a4a39813f028e41e4461900e8b030f6c018809f1f3241cc02093e900aa21f4083934b00d204fc0a3900f118616028c2c09f20b145a63469260a2cb4f3c829c00d000a027c82950a58c3a36f2829cd7f20dd0ed6034858d27d5032ea1e91e31b9e373401881f7273a578c81593cf020e043c8f78ff50962109422f93e923a221cc43c847724824a34455943301960ed2258c04127a250f41ce95cf2bba4eaa065d031096200242a88aaf019535fe6bf800ca0a3101c22b936ea09f0ccca2e502d8ade4d12815c04127593f2e30d868924d13e4e6ee88729d0b0564af94de5816242926f1c1630a1d377620f958c9baf0e840f8802a8c3f0b2c07144c38c3e130c42b4dd58df616da6b8c91d0efd348e20d8d229a2b0c941874cfd9ae23454a028cfc9b7f16549284dbd8d3a3a126bfc0a1000935ce026842f078e35be9ec82291d2d35b621a8d49830e4ce2002c005001934a62b784c91201349e02080868cf719ec3084005abc60012410c1a110424d0a691c61b0ce132e6346963c91bf106c20b91448c671524311d389116a068212dc61d25f9092630e9598834312fc231814909e5039e16e80e6800b068412486330c460e54a1e806f2abe001412d88df0832152425c845b1a45237e816915f0ab619e434688de84b7454cade902b22b2153c262868d1a910016aaf825b0009237e20d916884b750f4352863708b6156c128825b0836231c46f961123f9096e31b943d0886348c44c84bf1e7a4e249e78f92800b557c0378005287a56f4352839528e6226479e93e91972))) (q (ReplayFast.packedGroup 6 0x51c7ce52a18d8e4a8299fc3fd07e24d0499f851088f3095c23c53aba5ea1c9c37b850aa68b010404382c323f703d48ecc32b0231460e1ed800c98a304f40b74c4da40247eca3191f69783179c6288c4d0bda2f02675d041029646525b3cb670275292622f845b1ff513fe2b3955a88f3094c87642d5a726085c02a82d3290903269c4887924c64a34231937b015606840b99539019100feab9803f1e91090612995b0843b098cab3403faae64c3c120803f2756092cab39606807f4c3c1208031235213fc2c683a910fa4d2c01f8a49268a581c034403f84824c3c01884ff0b1a0ea443e934b10f620b443985a90b46103c8d4839505363b9cb038069027e051c78c8ce919d63bec9e193cb017e030416a8fd703d61f9410e82391062460c2a2856f20623d1c23c8477007d460e67e91830a1a232423680b9027513fe8d484ff149200c4b03934500d21fec93c93e894933bac04f8ee089ff46a477391d90ae646a4207960700624fa443e92792696226c03484ff027e051c3fc8efb2c56133cb168e85003229228ecd607081e00c49f4887d269601a409f81471df6133cb168cfd0a1a02e48ec55f3a97a089c18755db84a6416aab3c5ab2bb63faa9a2c14d1e0d373e17b8dcea61f55ccb0f4fc9812a02448564241aae60902089c6550cae044c16282bf0c5224ac90886109e3b4bd449581e69b9f0bd414c467d8e7211963798772886f057c2b5855521110056207930f0a261d9400a4241abe6373c7a4843704824534018811100aa00e4232858d0cfa0ea2232c11100aa00e4120914d006219f41d3845908b611947b6467d806221cc43e9241269601a47a28f4102962a8c9a28efa88cb4c4c0888055007209048a680312592360c30f813f2bd601a413187f70ff655d492092790c220e9c2dd845b1ec2105c1db42418062090421bd5590019097618582988483103c8d4914d02224f740b1805508b2119c2328019002e007401c8043074e037c43d88730596496c920825d0b4610dc9d8862705f60e04adb94a128564f0c36d82c30c9e19f43a58271066609040f58fc91e394f2eab38f1884bb058c08880550032037c16593dd08ca119c20791a9262609749e585010ca545d6199824686bf103ca2e917506be58aa0ccc199061d58b609b813b031258ae19d88c90c56194ab14c4070a25373eaf9961f1186373c04a91e8ac330d541614dcf9b9e230c0189619074e21cc43e8095012249049a5914d215e477c03491d1029617f4826874923c55866461845b012a477a6e7c8c300620244b0c83a710e60254920914d1b9a373c85791d10222058c2fe940b03ce15bc8f1561988b24f744619618ac3f230c7a5561d84e2504ab0dc2bf06f60a62b0cc095215d582663995aaac0f094c78c560587c60f12af9d5732be54a26088805d25120152afdc10d281157ce008824b1e0e33ac67481112bd70154af0c3c3058957163658468a8430164a10805ca3fb524c15f82c506ae2354a8a48c3ab8a003400594c523fa095c04f80311f36423c34693e910fa49e49a5889b00d251cc09f81472112230c80855c5ab8a0032aefc0951e2957160059559813e5562ad6c8010e4e1bd410a55ab861e50a416195a986b61a128fec00d013e56a49cd939d022a041cad38041298a002c01883951a5e34cc8479083262e562430d868d23fa0fc484490870a9e51cc23b8897114e51a422c888f202156a60059559812a3c1aa14c2852851187e168861ea01b00c49f4887d24f24d2c44d806928e604fc0a39065118640321dac13f076955562b39044aa4f1c543888614aa03569ca37549385960b3c108542985120c3a9cbd39701114eb6ae59500a6d34474308921123a70e842c2c5850819447692387270dee144a024d5f7003601249b45063ab62418a322d17528ba524c3224d158596345288cc33303d6532a885d27928513fbe138944e9fa34bb43c04f43809657d26e0c7d310010616b0283dd079e3702005d1d31fde002c0c2839902bd06160c280412b7e5314a1e863105063d0c9ba8055275a0e1c7de93730ae63f440e9887726720fecaee4fd18d7a1b1c3898fd09f7b1c4430795f710ed3d0e0c2800b04ae09c49e794c5287a18c40328f430f0b0e1c3c24f439f7a18748858f4324bd442e88e868d22153ef6018861d25fa1664885911922b63ef2988cd991b2e4c42a87d469112d539630d85910d124bf29dac4db08194eb6005815ea44f20eca2751e58b7a348a409c4c510253fde02095bf298a10bcae793d900ba0f1c14186cd10ed3c9e3cd8f270d3647aa005c00b1fdf061427cd37509cb4e741f2810f09610f7e26292e08017139400581851fde13e4a6283db07bd3fbe21c943d203d13960058185287a531421c93cf118e095cad884e51fee4ed47f744e58ea600c41ca861b0d164eb491388d711b6215c93c84e5074d002e00591d3879a4dd40c2501f87b60f448e6400b80163eee350800c8017095c018825b001606142c6939d2bee192602095bf262621dc14184ab85860744043400b830a531412b8185006250f421c93cf118e407c7dd859924be21ec439887d24f24c2c920934b113601a48f284ab0d42474c7fb847715461544818800b0182494a255d25f24f2226c43c88ab10e622442cc80310c924bf4a4f83ed23a6577c23b855109561e7429351e5a3ca) (q (ReplayFast.packedGroup 6 0x20c442a847104fa030471344ab97fa2ebc2f68bfe890b051c81d43b58eca1db432592d881970ed49e78485076a50f48c188c3298a12ac67e80cb201647e48ff93e9116a22da065d183118612142558cfd1a06092c02083b52b7e1b349ce80cb292655f47ef82832992501c8c48dee9a0700c40348a492b8533f67ef8153232912ae2429183118653148d39183118612141da86cd26ea4e7408784b107ca032c2558cfd2ab63f7a67ed39d008256fca1e94c5073215cc1418fbd26e512ae8c188c3090a0ed425580ca8d9b0034a6283b5090a0104adf91831186019402a8117021e09bcabe82830d9a37ac6f6830e8d9b019413782c5118612ae2558fde890b0ed49e784848d971a9ca4f467787e233f49b54485876a4dd424283e52b9e010403095bf073a4f6414192cf2739192636c86cd2a1112161da9183298a0874242824b210a570400682c509575324add4485801a0ed410e80412b7e4e7408b810f06620a0c950833b09564ce42428d0289570cc4141810f008256fc8c1803100c20fec1fe931d10ee192436486cb0b1a07d41d4802b10fa02ec9a593432b9912168c195b1008256fca62943d021e045c198828325421e640e881d3262253246c3848502bd0cc602084aa85d31c8419882e90d7e1bfc33b43df8c420f7a681cd011a064d8a831c3870ae6079a67ec6530572077cb0f81e4876b00441da91832c5923f69cd947691eb41a4a2790ca90a734e4ab3939d050623f22c2c14d02a23f621dac0110b0a0ed447a9375049634e4ab3939d050634cc42983e48b0b576c1dac8f5076a098c67e85851a73098ca49939d050e0a0ca80939b022a16ac989830e8b0b0194ae5817108d6161267ec3b523524e7447a828326ea098c47ec3e52b9e214e99380f523f9161647e8b0e876b0ed402084330112067447a828304e24dd48c1803100ca53140308cfd2a02418c0b48853081e13241d384590a1a14c41f283cb073a16142ea4cfd876a10cc8c688f504e2460ca628cfd20c634bc699945099fb4dd41f183b5008210cc044819d11ea0a1c8c194c500c233f49ce900d1a72514ca628287050610cc8c6806123060104044819d19fa4e7408a92a1201a1e4c2649067221645d6ab08538a0cf4e7408a94c500c215148ba90669a7310cc8c68d371a725142833d4c52b5e419a8bac40f0c9e141c9b45067881e01040448271230600c4a62806124d649b483383a90b1a4c4c3299415080a4c72833d2791136110c83395b2a01b1324207856d279533f6264840f04e200c4032816910a60ea41d3858d08b24c4c089850d0a2615b427ec64b0eca1db49b4840d05e64b5227dc83b2c4912163b587de876b53148c1937511ea0ed4a80942f04e2418c67e83e51f4a13eca62918304e23e94020808920c6103c1438283058a12142679491035249cc08083ca890b573c1ce80410112460c01894c500c2103431485d507960404956848503521b64a2c88d5027e01a43fd92792c4a3e5cad9900c89f74dd41f280410112103ca62918311ea09c467e8287050601848ba8407099e06a417c8301020252dc939865309f6265427e80f511e545d61ce840f0062103488586290c9615142ea83cb02024d6c289813f00d21fec9dc927911325894acf906a99fb54e485643b591ea0ed49cd939d022a0a1c14192a100820cec67e80b3202634bc6999570a0270ff4042813c99fb01840d4808907f64c74699830e91fb117c47e43b58082404c04483b5058a47ec02a43b58082404c04494c5230623d41389063081e0a1c03082b9273a03d40d48119099e0bec179832f076a15ec8858cfd07421014327922c876b103c018876b0fba1e6436886bf0d9e18ac236922d076a144a885c40f081a192c67e5013a98a460c47a827120c60a1c14193750082404c16292bb0ed64326a8a8054a0270ff41f8827120c60f8c01882b9221615ec02a8cfd275a404c3b686110bb61b54236850d027e01a43ff87fb24b649e41d3845f22e9418e01895cb20c601a43ff87fb24b649e4ad093892191214e43d887d24b64d2c034885322eb43247cb510b87fe0ff41f8910b0ed6194c28985a90c1e11b4a1287dc91eb23d46a8c24b057d23d647a91831186004484648f5808223d493a83ff07e24f649ba812707c923d6008918311864234b19939d022a010493a843327b254049cd848900c20fec98e83ff07fa0fc420a808726ea460c4618031298a0a6c1618359071a06a4059802b03d2326443d887d24b64d2c034813f11ea04ec8ba90b099330ea41d3858d08b2194c98984570ece1d849e281f30db523d60f480b30f36177405e813f289204ecb17865306664b1c10c82250b1a183c1d487db10f649e42a2857724b6226c22184dd11ea091c83548f5a4a2494c18a82391aa220e448688f5205e1ac464c86651941418e8318f96ac670104b18d34500a94eb61fe83f10062163432783a919fa4eb2b17c1970ef204ea885c3ff07e200c4032813f02e201a43b587fb2216194ab16c8c32119587e283816eaafb010404381d1057555ce19d813caab753240af50c9a89e3ea2833d44f211d3e968649067261a3e92a9cd0b120c252169139624a7971dac67e53ab858a24ac95d530da89e20ec9f451dd84be186c344930ca0270cbc2bd93aa9f3b158cabe45658aca47727c7cf9d029a050c7c74f9da026) (ReplayFast.packedGroup 6 0x2f044478e23066a3b324cacd51016d03ce21780b7049653149b582bf0b46484407983cd27561852079c0b704960afc1418433085e032c02094c500c2092c9b585a3043a07d495d83fb275648c4809824b058a03cc24484fd132a11ac2bb91d911e526563b58e171d1e3a2421b8bc481e703cc02a488f8ed60e3205bc0b7111e54049bb82712462578c065939b1a72379401b9227289e32cc41f858d24f24c4c4ca83a728a2116c6685227a98a337c66e94509d17333c66694509bcb32dc65a9450996700dca3f944e932b103c9ce811527364ddcad38041298a018498994510dae4c7490884050c222654329488f816e578c4478c99808201841fd931d08660ff420a95a72462032ca628283050e02149ce8d3911fa1b2464c81f50166487c09b4c99872a332c6598ccf19be335490c8cae911f010403080b707f64c7421983ff07fa0fc420a95a72462032ca628087244e049c447939d273611c41618107022a12246f281a906d21a1c0158c991cde39647648ebf1da23acc2b48e8a993307a40b983952622326401b8e671cc639a4722862108ee51c2988c39510f2209443d925b10e618841238857066604ec09f934503924c442a98eb8a68b394c25c8e50a62342fc0e45227aa0202da90cc5570c4211dc294488f8082021c21983fd07f60fc405b95a72462032ca628061273a4e6c23882c3020e06a46f2888f0d0e51740ae835f005611643b583330b1a07a42888545074a21e490c88ab1da2538c7595219a43221ea1d6d279075942461ed95e69c9b57941e783dd1d5d02deaf180b6916b0f6c75f48539cca0f3c73146cd9ca2387c0a08e388757489c8fd40b7820a02da19ac037066a3f8c2a48e552122393219ac0371ca23aac3668ec4816f032c91880b7008253141d59377011209c419a827d033a214a19ac037262206749a1887b24b622d419a5343874e4fa499ec45b1c3d4c4699e93110836109475c533d9cb2389c7648fe31da14c461ca930d1c3e38840f5928b8c424cf21d5c0cb246202dc21983ab10a739147098e671fc639a21d5c0cb246202dc219842f202653140659231085e10cc82f83ff07fa0fc420a804108e2214c0438271251633f40b881391192194c2c683aaa5170e540f5862125c212fc2628ec290a701040429630816f02dc082c21d04c64dd41f2885327b102de082923101960104a6280b71c8a39bc7098e65251602240ce8e690aae4b647359155a2aa567a96cd231019639149ba83e3178a398a945d2310196384c722842f0866398c1dacbff1cd102de08284cf081e48c40658041298a018405b9377011209c40ce8197076a4a2a947c6951db14a2e8fd887b24b6513ca098ebf20be186494751fb806e0e9cb12845f1c450ed6a6280cb24624ddc9ba83e32026417c1388037289e0eac41f858d24f20ed282fd1fb1cb10ed691880cb074e11641da93e919510ed6207937726ea0f8c08993130082531403083b5262e194c28586290af6484482f526ba7d2384205bc42f016e51ba809d26b1c9d0a5e1f2934500b902de08283ff08e210cc267840f2462032c02094c52c6609c41418085075616349b593132c56194c15c813920261dac2838297027e029c16880b700aa0c3c197928b1c9e51ec70e528b87be15a4a3d8e271c4252bc71443df9cb20f7c708526b9c3a3aa475c92518aa62f128fdce271da22ffc75951a999aa334c46a94c91da513f672c8e111c9e32cc65888d507bf532472d4105a462032c082827d298a032c918937704e2010404483df09fa13ec5d7962510f6496c45ad44f1a06396227ec4c926ee48c406594c500c24dd41f18271081e05a41d5858d02264c4c45a86530ed613f245ac037081e186432594130a2651d441f43df850e09c491880cb298a06a407a83df1169442e20d84191da1419e5fe8def8d4e3b7a45ad4c5019648c413888b489f738f427d833487bf0e5402e83e3089e231c67e81eb07be340c310944f25c220fc26292791aff4fa47104d038282389a1efce5907be394a67ece351c56383c71d8bff8ad22f125fec44317fa57b42b58ed297fb396ca4f8e528d9b155c8484105820a10bc1f286cd060a0bd408c805c975f388c0a08e548d9b032c9188433298a10bc08283e50d9a09c413e88b58756165474843ab806e0eac1d446cd8082021c0d480f500b9041623892310196041413e447180820a1c0438359058509f67228e2d0282384a082c0cb246210cc2178041298a09f414180850209113e71b8e4f0282387219ad44f1c810416138803702d2041419a857b268211641d383ab90f6496c238433587fe0ff4207876b2576194c28982b90b5252a423686d10db21e649d0410587fa103c17c81052682144437e876b132a11b41c686d5058a48443278610820b0ffc1fe840f0a8a15ec3b592bb0ca6144c15c858d0b52116494583a908da21e4368844f11561e640828d7f0fb909f601b83ff250e48c40b485dd08660ff420780cb0082531414d8087268a0b0c0b981a900ba0da407482f902020e343cd876b0ca6144c288858d0c1e182c22c85450fa231e41d5887b10f220b492d882502d209f4366803703d63f5c9298335043e086c5944335858e0c5411c8831107221544868335205e2d12366ce2b1c1e04240e4427d806e07ac7eb925304fa11c6a278e9484fb0b1c18a821b0472)))) (q (q (ReplayFast.packedGroup 6 0x21ec195844fa4b6113a27cc07104964c3205bc0b709f2032ca628ebf116a5314065943d1da2021476d83950082497c4398d25010e061c1248e4089f3032ca6280b71d7e0f6ca6280cb016e39640428edb24be49e444d84f91dae1a74af68d751da113f6692937689f3531406583359cb2389c02081090ad205048188e4108e655ac82f842f07c633fa05bc335016e032c27c90730b3200dc12a83ab24c23b0227cc0b7010a032c75e8e2527d2532443d8edd24b60e641c38271089f0b14125944e875700dc65c4113806e492205bc0850196010419a8113086655ac9bb80b704e247ec1da92791136585475e8e5705d315a4acf4113866a0214065811323f621ec98582e91d763af412a8fca85d3032c8fd927911360214a62910b05d204a47088e211c46389434495ec85d34f6413882e92c2a153cacf8ed4866b021406583db1c3a3af47a783d110f6475c754411381960cd47278eb91c3a404c2a98112866b021406583351c423894346869e82534fa409492791d9e394c44d868d2a910cd606581f7010a4fa4994927904e2226c174854f28e604a4346842f07c633fc8978e5685d358547674129a7d249e444d854f28e61a3472b8bc51d6103cea3984430ad2394a05bc0850196531405b843326ee09c4094961501e504a6b0a8e3e816f113c88580b71c1e38ac67e8569022710bc1f1912f19fd02de05b861b01e738940a08e56816f0e5427e887324be49ac6bf88611c49021605b93cf010a13e405b4085810a02dca1e92310196087421c88531cca384c7318e690a9e11dc81881072739021605b93cf016e021499c818702e64ddc14180412b7e50f491880cb298a03cc17481131c4e3afc66f8cdd1da23b5c72080ab26f6442c43b84c52c4a3b2443992792456226c09486cb027e418c76f411381e60ba405b80852672061c0c69377050609c4a1e92310196531408942e9816e48c406583cd1fee3932089c39523f621cc0898eb92b3a38da089d1fb10e60e5419a8621075651a432481131c4103ce91880cb298a3a5405b808526ee0a0c02095bf2462032c07983cd00ba549c08b867681e7531405b943d0872231c0429339030e4ddc141827103ee0104adf923101960e5465f8677022e0ba4adb824b0c4207aca2792e1107e49e46bf84c501e638da174c38705d119de65e936289f732bc656830e810b10bc02080852b450cd627d864901e502162178041016e56fca1e92310196531404283090506122404383990662061c3cb805d079a3a54310800d01e6044c70d8e211c5211dc34a877d18f9044e1ca93e9299221cca348ed281e7390ca648e0e810b010405b95bf2462032c04283cd00ba549c43b83db1999021691880cb298a32fc74a80b707fa021402095bf030e4e7408b810f10ee4a841689572810b48c40658cbd008202dcadf887701e602149db40f3816e0ffc01b943d2462032c1ca8041010e19dc2c683a910e6188474794691c6102de05b811301e64ddc91880cb273634e46f2427d87420fcc2028659287e195a05bd2310226578c01b80f326ee0a0c05b80cb2a024e6c74592270c9209f49898ce30b1a48f4ae4427d84960b149cd922726ee0a1c141804100c2514468a8ce1263a1a544e081fb141d044eaf1804101e6022419a819d022648c4065810504f90cd619a81132462032ca6281051cdd0cd619a86cc932b524c65a46cd822648c406581051c2639947358e450ad2455219ac1132462032c10e8e131cca3914734855725b1044e0658113066a48c484843b5975e38f219ac04101e602241da819d2462032c22792310196531474a80cb016e03cc9bb828302260ed48c68041011206743669231298a106c19a91fb07be49e44ca889b0ad6110a366d2310c93092c1628cbf197a23521dac3b5001913f61ca94691c42050472943b5822603cc9bb82712462032ca6283b507b6442c27e8ed720ce1766980962489fb0cd42ec43b581e64ddc1418041011202dc1259231019653141628cbf197a235407a805d1d2a0f3405b824b058a0e0c065923101e632fc747811326ee0a1c0208089298a47ec439939500ba0f941da81970c9255c21dac3950352040490392730caa1dac3664113801a00dc05b80cb076a2ff4b08804101e602240ce918d26ee0a0c05b824b01965314af19231058a13f44ca81131a063902089c56b0836044c34a904526852ff612582c524620e0c65f8cbd2b11044e20d840f022616341d492791136223c4ca856b2931265671481411c85223e207876b02d2405a1dad6112bc648c406594c520be00dc91880cb298a0ed4447910b07be4d0c7ce927911362ff434a8e291da62f1475a488f816e092c91880cb298a103c88583df022616341d4927911362ff434a8e291da62ffc75a43b5a462032c1da8e8f006e4d0c439839528c63a32366d4630d990ed6a62804101e6022405b824b081e1dac32c862b293a195491880cb26ea183c3ed85451c2e3a3c7248bc51d1103ce07980b70496326415f43358d264a3a079c0cb246210bc0798e4d0866404c19a80cb246210bc0798e4d086604147098e63076a391219ac0cb246210bc0798e4d0866404c0659231298a0cd474a45d997fa226444f8f3d11d2589476694d31db10cd606580b7049610bc21980f3132a0a1ca6282830bb248c472683e500ba4aec16293ab0656) (q (ReplayFast.packedGroup 6 0x578c089938f2b4e0214a6290cb23de37ac6f691f92236476c2b19589006e116c4a691fe8227044c174d501016d044e04282e91a9a0cd405b939d022a4e6c0798041262e56241f883fb24fe056c06883310226021a174c08505d20cd422742e985d20104030931d07f613f2227c2e9016e4e7408a939b01e6010498b83f100e2092c27c42e9816e0ba4a804439891215dc1f8847718a50ba607980851b220ba419ac7150d7a1b2438885b70c210ba605b939d022a4e6c0209589262e0fc41fd927f01a2056c19882e9010d0cc6030828729790ba605b939b022711c40d440f3abc6531406580f31cde021476d8d25265103ce07993cf016d03ce04280b72bc6569c0658395273a4e6c083811501e639946678ccd1d7a3aa47458e4f006e562430d925f07e20ff475c88730aa611dc6ee88a71c6e116422d8eb702ba512a079c0b7273a0454083939b010a578cad380cb072a106c0798e6d196e32d47318e451bca186c34695890ad20fc41fe8e69088611dc31b889b0a52399c4548e2d095a02cc0ae845901ca24fc28940f3abc6044c04280cb1d2502de05b83b5273a578c07980cb0082531475f82e90662396408784b12b450cc6af180f3298a032c7138035010a3b6c1748ed72a0649e444d869d008257b4768956b02823902174d4c52bc603cc0658cdd19be4e740208335024356fc1988876816f531405b95e321de03ce02080f305d2048496088f9273a072caae4121816e3eb404280b701e650f4174806f2abe113c21c8035072a04849ef910325c64412090c3950d1a4fa4090887b10e649e4889910d2616226c2c884e0887300d404280b701e650f4174806f2abe113c30d80412b7e0e5421c80552a960a0c366812121fa4f7c7c9901c8d9b35646ad8876889f441c7dc9115204618cc88742e981e60ba49ce810f0962041c9ba80412b7e50f404280cb298a231cad1844f06623ef447a86cd195632a443b48f5999e333443b46cda7d249e444d868d2992110c8ad8ed30a8a46a49b94331a73a0a0c198444f9d7a38947588fab1d9d0ba607980b70196384c732943d019639a40428e6d02431a348ad40f3816e03cc09083b520c23ec4174814120390ba691994872ba5048607980b7072a0104090844f0c361a3436682e91f2e3edc47a8fb52ad63e1c2b4959f1132225c97b867924d2448c7d948f5abda226444b94e7175d1b3602092c111f210445e288f907e24e7499b80f50b1e01041f982612582531403081a9025600ac6eb85b9273a4dd4042804107ca4e541e583272412085c36185b085d30104366956b20b600d447a950324f2226c17448f582824082366c68d083623d2227c0f3024202dc0428041089e3ee47d38d111a1e401c47c939d04c20fc420893371ff603d42b193172b3e0c9c44c821714923cf46b1444f81e6048405b808500825314030844f258223e49ce83f107e6104499b858f0d9a2f16ab5816a8d9b03d409f80350d9a06a4095802b0b720e5423593e908be4e542bb90bf10e60cbc62f8c63178e17b4626444f8836021402090690c422f1488a956b089d2f161ca8fe310c2443ca439022824302dc1da81211f592ebea348fb3290e3e1a090c1210d1a0ed40208055083602dc47a8433231a4ddc08c8271065e0cac346841b27d2532443d927911d2226c40b84430ef615142b487e120d923d69f492791136110ca39856920c904861da80b7010a04847dc43b580820ed402a41218082015405b8085024210cc8c6956b02320cac3aa844fa0d205048114121808201548a680b7010a04841dad2c111f209841f89337025303d490a82c4824341a487f8bff222903ce00680cb1c2e010406581212c6604a4079956b0866463401a83b5273a539408c824b07bf0cac16240f38d1a106c9f49279113603ca094c271010a032c02094c5229a01540948433231a0464197832b0d1a106c9f4887b24f223a444d881708861dec2a285690fc20f7a094c41b0251048604280cb00823af47128e5708364dd49f48569028249e471f889b2ad6567c09483e31da902de0428041298a02dc227943d00de557caf1812111ea497c43d925b2c2a09c47e69381039a021a47ad1ef201647e48ff863320ad048647a812089f30eac00641218242010422795bf00c21924141946f073a573c9678054824302dc227955f008256fca1e8085298a10e402a88c7020e045c087954b04e20a0c0908d111a1e0c3a090c037072a4fa422f862103d60484820444f80824f3427c844f010a53148d3444f80824f3422788f58226003245ac43323191b3686090b90b03152423184b929a1113e020844f0c921b3402a9395064e0cac138800d016e07dc04285b3072a531420d8581116a48cca43846b27d2117c43d887324f2496c626889b0b2a1a4c2218c1b179242fc0fd88f4916b22d42c0d0071f4e15a42c048b5a73207dca4296171f491b3602093272b451a7e3248287008206a433bc0f500a9192602093d92b45113e22784f99a4a58ca227c0b7229a02141ca963304e2113c7fa90af23a20504210862127d241344399233290e215c8f184b923bd113e0208055010a13e4219918d02320cac7ef93e9089e21ea27cc41b016e010402a8107229a00dc042839509f240047f68fa70ad211dc3108529114e3e54a438a4889f302dc020805509f20fc499b93e9272a) (ReplayFast.packedGroup 6 0x49d41fd8061016600ac043819b11fa07cc112939d020e01641e681e92b4e10cca35817307fa10841cb8085298a00bc310825307be0a1c12192e1107e496c25c88a90ffe01a409f800d07b2027c3468441213a425c23b827700290f7e40e91b2850f0a1c1ec86690cce0b0c1ef8797258e1f44a2e852908ee31ba1efc47718f50f663108397013e51cc44c883d29ce091c8279096850f18842108397212a154c23b9471236251741998247107e210444188bf076619b429640cb85060a1c47e40b7808202dcadf80cb09c20152174c3af28dd0a5e1d9866128e508161f2881a816f081405b9231010a43ec1748689040a02dc91883df010a010487a85b328de192482e8faf083610bc993827107c215a40848443113e226c47488a91a4616ec1e58473096617842f682970a622f52174c20507be43aa102c205016e48c40429170840b0f7c05b82050b261a249188041298a01842d9946f0c920e74993828300aa4e5407a832f052e55ac17483d904aa12aa1ecc5d50b721b549fd42e984e2164c344824b17be32542f6800d0836072214bc04100aa4c9c9ca832f0656192414392310b660214a62869f290e15dc63f8c37192a4dcc14b87c121410a5e63f81c7186d08169188085238a02148da841b0c361a34042909b0c924dd40f5825504e215a41e684f9048502de0428e87010a02dc87a808505d102de12980b680270f5c34985190025053602a82f72729004e1ec8012816f021405b8e6101e7417404f90f4816f021407983df0082053420d8297085e4f6405b8e191d42392c7f7869303d620fc2f9882b115216ec1e383cb079a11cc2b48109096617842f68204852f053420d83df010a0a5c7508e990d2616f42f98085008249d42198e9f1d3216f41eb83970d26392c20d88271132227c44b88e9248250cc31093f70a4619ba2f9c2711fde20f43109186852f053404283df052e09c440b85f3013e424a2f9c693083616f40e4c62111d6513a0a6c08501e63a6c84a8fe5029a07249ec827127e2513a0e4c0851d3642547f283df039246dc07991ad0be602140209275086646cc8da814d07b202148da80690fee490400945f3810a46d48d685bd08423f9474d804104e21884a27883f24b620f441588830ffe23949a7867123621a448dd85f3286611dc8d9956b111d17ce2f986011fad14664418870839302140e4843984aa095c73041c9810a0f7c36681c9102e209430d859323e6235c9368438839302141ef86cd0d1a1464219937704e21ff440b859323e6235c936889323ca072228cc8170a3247cc2c9882585d2398228cc68d0836235c9859241113e20944139093072e0f5ca75959f0b7a14641d94827abda0f5c04f8e98904b3a7c40ec09f2131205e750809f21351ff6079861b21f2398482e8faf21e61a240a684210b7a01a4a6e86708957164c2554755939a07fc4ec46cda36a3a6c84a90f51fca164c0a691dc87bf0104065805507be56fc270c8770506552a1efc0cb00820154270824b00e20fc499b83df272913860659231010a13848b845298ad2156c84b44e18082032c02a9375079a0214a628061001a1384219918d2ad656249bb82f706560cbc138914d0d9a05ac93f83f30a524bdc8f9858d0c22176c36a858727f51b361388411099214a497b91f30b1a18448e985da8a531a3420d889911ca110cae488170a8a15a43bd87e1214113e6aa1844289c301048a6937500aa0034042844f09f213847e944f9810a45b2270c68d0c360f348a684e1290e13e4849904709fb2074a3944f9872e51cc44b9469206d13862bb91670a9e11dc638444f81f2122221cd61d27b110560428e86866302dc00642e9813e4172089c57b1915032e06580851d0e0104adf9199008250f40428087057e05cc0c3824b1fa645b4a0290368197044c04280cb1d35044e04280f30196044a0e4d44f21e5044e0208085212a43d47f28253029a042403487ff0ffa496c412944f04e249d404382c3086605cc1b491b30aa60722079c0f31c3200cc73040f3805e00b47d740d1872e2182065c0851d0e02de04f9081010b0104a6280cb01a202140798d99016d03ce66e931f11f102de0688085016e4e7408a810d0082032ca62931707e223e474a4085816e03449ce8115021a041caf1804127aa0214079938f258223e4130813f02b603641f8931f0eaa085c99b858f262e0da42c6817303524cbc2a28d93001a106c34684431132228479e8827074a072422d8d3c81e7034405b95e300824f5404280cb022632fc079411383ee336c6668cb1132a57dc2b4841b0d1a092c2c6844311b247ca079c0b7273a04549b89589082a03cc0068395019602dc02093d52bc60214ad381130c361a34174833101963a3a198c68d0c360e54af688972b1a38c2174ce531c56543ca3941139d62395c75e8ecf243238fa079c0b701a24dc41fd939d022a043402080611179034617480b701e64f3caf18113271e569c02094c5273a4e6c08a80d1221241ac6af8d5d220244442b19589262e116c21c911681a3113c05b80f3279e578c089938f010a0104a6280610b320cc419a80d086631b6436286d71bbe4c7423485b711b9034607995e3089e497c43d925b016e4e7408a939b279e0104ac4931707e20fec93f815b01a20cc404381a906b23f32227c0b7273a045408380f3279e))) (q (ReplayFast.packedGroup 6 0x40ac84445a3a33e003487485a3233a45b434f8f4701360264893908900de4644323806f08b646422d1c00d2462449c2d1809b1e8d22860f587e48b47003491891271b1a362c02084350116223c87880a3211111c62d184708b9f07c42e788a0998b05849604cc182c201b265cd40f2321099e1338656996f0db40af48198b3245b2323c81910f64c2c92d85990c3a0954b09864704e20e64658c75302bd32be01a80c8995b200406f4ca3897e151c0bf807e94930c545244ca18032016264fc88f0525326663e8e9d08ba386263ec45f267931ee1ab836303c931be6298c3918bf314c6374c3f987e30e46298c5e987f1e943d6879f187d31be3dc8ca098a71efc3d48c5298bf1e943ce8c3a98a71ed464f4c4d9d3200ec6fe41058062041261bcc3729e504160828068986f16442ca8e6c986b104c3484c1b88ee151c8d094df23492ffe6c085fc97fb1daca1c4bf3a9b2194a5eac18b29b5023e020808e97a308942c385d6979309347404427802a00fa03fc42708ee01fca6b4bc58bfe40ba5d7c0f9077a51842eb8053044a00aa56bc32d0dea1f643934aa383ba54541c78357057d292616b9495046d273618b80c505b5082e386857f0415130688f825921c1037623580b3183a018c4e684c115be204452480dd021a0c3c0f7821500561c0496a4a4988d602cc143cadf288211a42268286939b1af4ae249958296346a4a6d11f11eb3a1c0498f3e91d7117c22e916a91bb2e2c5c387a716dd236646c88dd18621eb464748dd8f561f0c62048d98f7e1ef43d28c3481ef03d407b8088917b003404d8e72916f3a3470b81491c612286314858a91271a840af488fa4ea0d8c044488d881e1daca52445388a603f405d48838dee1c9a438c6611b4521061ad83550e95209e41286610016207a412c825012a33a400a882501423582412c8251979187e08884690c3d2096412809b1b2248c46b048258cc220746bc88250826209c324927f027e055c6808d19006a198417f82fd05e60c046748d871afa50f423184bf079e362c2a494d0904f01bc33048259af21a7c67d481da71e058440e481f812a33b2294cbed0a51207636286d905960b4423480e48d13135416682d10d11205e218935e8fff098c2d582168ffb08bc40f42cf80c20b3c168839d2aa112ae0ac84aa8ff7189c20794a08fef0444236478b8222187a383c2cf05961b362d582148d3f0054002469182ae49fa344c18b0279198633080a31a5d19be32785b68cc3198467480991a5d198600a8d608c93017c2704601907a58822f9c3db261d154e13094928a5b095465a452987b60f546cf452384c6524a066c40f019905061ed81408a33228c44044f9851610d4313868289c30e7416782d127fd130e18992a911c5130636286d908d112c61fa813c8957133cac244718b5250aa230c7e30fbe1c843c5830e882b47842a691e687bf525416b43d98ab6110a1dac58d2c150006a728fcb00022b5c46b43ad8b5253ea198c3cf11850ba61fe8512850f0cec09d4247a9ce22648b041f3819e0e9a0cdc32728b504a609e8121a846150a082c3ad0ff5032e2199298810b4d6446c923a807b0674a7c402f864608ca00ad4c5010a00bc6da8015005e0214a628db30209005601e802f002a0214a628db3213e027c75288f907e24dc41da403d833600be042802f2b9e368401e80cb005e573c00a80850082568cadc8db0807b04843468421072e00549ce80cb00824f54a1e802f2b9e1c1c9ba83cd03ee021414d8ca31b563414ad1854f28e6226444b889b114622a401e4121805e02146d240cb805e021469a80cb1b6248c40f98cc6819700bc04286212b9e368421083971a6a00549ba83cd00823694346809f198e23e42088da70ac6110c44c889729ce19e46d5956b1a3900be00a939d010a00bc08784b1020a524c1318d9f1b5e4e74017943d021e12c42278085020a57746d480cb08ee1a3453e4105a73a010409040cb810a368a017c08521020cc400a8085005e032c082927d22e1041600a80850209032e0428015019654049b883f107fe23e40938ea2820b0414751402f810a005419880cb005e04a4ad3937107b23a62094c01506624e740208415258223e413083f102520222065d49304c2330a017c01500820184143937101960fec043802f048e51e2143c2e9072e0034346841b066200549ba83cd273a07dc042829b076a33146608e190ad2110c44c889711364e34454803d1d3e10ccac4937706560c9c1389399050d00f692085dd072e0ebc08383cd0a2e11dc26184c11546113c1d984ad007a16fc230888d106e08d45e843d987e223e2143d2f7107a457c8f94277a926098cb11424781662fca00ac015010a35ea0f9c09f1b49066e04294c5237102de12a80b681e7054c9a79265116d02de30e85930d3a54942214015802a53140429172802b00540428d78802b02dc00a93cf005e056c0659380802b02dc9e780152b4e021474c80b7279e005405b93cf2b4e021484995a7010a027c8d64015810a005472580b7005e02dc04280412ad63a7c0598e9b00c2032c1ea847724ea021c1fd8173005607a46a8862108420e5ca3880f31d3a413c12340f38aae108441f884124b6220c45f889f076614b433295ec802b02dc00a802f88e201040659275086658340434015810a03cc02080b70196) (q (ReplayFast.packedGroup 6 0x449400680770486152425c83db015a01e431b869d19b644a45f6912100fe0fbc65181731f7e409408884ba87df12e42a48463271221cc43c92792572498c44d84f10c6a4582056c01120de01bc8928c350826409494186231f7d01de00683db072a0044837806f224a02b461a841324fa409494190cf1f7e00dc9c4937b015621cc03b88a0815b0044837806f224a003420e80ad113201e41f78fbf0ab64e2443c9263002241bc0d08443204a336c5e98bbe87df01e4008906f00de4494006841d015a22641ca8749204a12fc1f7887310f2215c931845b0ab613c431a844287df0044837806f224a1d2481284bf00f2003420e80ad113218741ca845b0ab6357c1f78639088502b6008906f1e7a4e247df92830e92104c8128079097e0e544514011a23e02b489280111ce6521c9c790251f7e050400640ad815a00326c6c62f081902b688f80991e56578c22d809f1ce602647958005082649fc09f85a3219e00dc0208563015a534412184bf2ad640926c5d11f079e02547958041005a117c23b9293114d35fe0a9802d079e118ca684d75aa2e3caa6b1ca3f2945357e1d293e908b63efc9c791249abb00fc74847238e4649c43798652866300341988e871ab700546acc0951e7d0cc600683310d3a0f842c88d591ab6230c65e8cbf0c3a4bf412595e12b45356e46180352512385a6acc00d06620f8446186311a7b392434f8d3c9aa3392469ec0991bf50cc68b7917d06623a4269cc6e10be21c723c1c6690f4a0d4438e891d0f051d063a087909a6f0e54a314861a90e218477c4d2f80c210d492c4caf829232ba692c3f729193246973800497c7141c3ba4be18bfa12bc92f47518daa1b3c26d45938ea2164c86344f788b6548427b4003a0aa000c8fb4bd78d7e34922c4c02903ea1b54367858927692ed62f48be0972f2f5c5f58bb5172e148491b4bdd97ba32445ef85e117c532462fc85ed19212f762ff85e50be22f722c9c59320d2165484e4d298bbe348a2c9c5910b264172692c6cf0b6d348e33288429a3b210c1e0c65f2421040e956802b0782040c2444d1b8e6a344633488438efe1ad447889248b83199c35a88ef1086241c2e086b90e39343e943835d2c31161e112858703e934162fd81ff21d50cce943833b016613641994d0387a217f267fc03b22ed33f6147921699f74bcc5f2c61d2ac52a7e42188ee90df1ee41b8886f153d1d7e5f292f08ebb086c151823886f31d7435b875e86eb0d640ea81ac85d70de4175837498a71b94951902e987b0dc4965902e987330fc61c8c53187911e603c847904aa397a66dc6a50d1a44b261fc77b187d2ff62078bfc80030f4c0004cb987b6456a60dc6a11e4d305e2b190c495b30934aa945cf8b4e173a4e6c0b3282122be37889cc908f0654694482d80862b62415c3db27d120661318fea8c4b0c8c42340fd81fa5182295c6611a6d11164128dcc8667018ca2c4175884a14aa001c1750abe116c25f938329a2000c45742078166504406e4203883e306a03cc00d00f245c2090c17f098a153c03f40c98d22062c0ab84d507e20484a5f4079840e090c1ed869f1e960e5406490ed006e32e47498445211a080c03788191fbe465443d887d0ab6496c31190410316055ca5f930900da0ccc053824b03d601e43f744458d3e02647a540c98c4a0f6c34f8f4b0132026c60b908d22563f7c03792c102ae03248ca86232081081e34f8f4b040e026c8954207840e226479e83db0d3e3d2c9878e93088a20661ed820300de3f7c9c49194840f0f6c34f8f4b083a0e5404c908d04063f7c01a809b29fe44ac037919508c6152425c91612712534443d887310f204fc416924110ae22ac960806d21da092c0f58621234e20ac8d188191b7e17fc1038ccf818212d2415cbed0bfa45fa222c0992119080e415919502221a7c7a58d931b2232e47498161088a44ac101940b097212fc0ef82430316410265cc0650c4920ae34f806f29fd189634f94fe888b1a7c415420380ea0f6c9878e9302c24b04876806d03d600dc12583db083a0e546c7811125124534964805522fe116400c83a72882037c43d887308d20b4c416925b2482215c222820324a6060428a86250b36082a064ccb9258223e409f8411232a158c2b0908d02be05840ab83871fbe03248204cb984c200d47ef92c125f605848ca85632119305e04c809b211a33148954bab8a3e090a415c09b1e9520662ca8599234519e660b807b1755191e3468d2289e740941dcc0151df5090e00682431d1e0ee48938015012a3d1a1dcc00d048602847474243877213cc7a38015224e191c8ce841324fa01c4874824b03d609d43108243107e20ac33c917b26ea45b41f19245233519e62798f47002a449c1dc8647233a104c03882750c42092c93e90e903d6090c92d889f107e49e4006841b0d320e5c8b68037079e2f240518443074e422426f806f2321191e2798f470c621a7c8b644f3801a520c279824b07720034130826521d246740c0926d11ae20648f944f3801a0ee420d809900e201b4844916d0822104c09f815702c20e548c8919d207a3f6c33c84630c3612fca0788af087a13ca2d1d27d0d3d0ee62d1919f001a49f48ce861d0c8e449c1308015258245b47a38395083a0264844815702c240f47ed9183077232e2323c00d1b1a362c04d80a31e8e) (ReplayFast.packedGroup 6 0xc9c17282e3258229fc400835b02be15f446e4b81a76601e246ec8dd17021edc3cf8b7497032e343de8b7296ab098c15f4b53a0a21a125a8cb5116aa13a45a94145a11640fc0a2919296f3057c46e8c1b23452b761d18b5f16422d745b18b3d087e1e9468d4abf864e2b24171840b157e549c6a08015258233e40488cd8957f0c9c165837d28420b9255bc07b1c0d1e0e960878288171774abb840a8f074eec09d878315670ff4ae845d18ba2189c21685fb0d09272e4e58ab3160217945814ab38bfe313a4e5cb05170e17a45c149c386b22a4a4ddc71b02bd1d1e11580470bad115e22b874b0db517ee389835b1a29179e19382e50d7a0b2c34388d503de272a205c40b0bce17ec3a382bf041e0c9c1998209000e17dc4dd822b15664bbc4e182e4956726e42ff8aa4938717ec16f86c30816179c3a382bf041e17dc1998a651afe07745df8add0bfe319463b848d18fd26fe5bc85ff15fd26ee38a85fb0bba0c9c68a837b00a604643bcc0d31bae4bbc1ce85d68e8f179c2fd832705720d5c2f783330e060b9456480d325821d1c1138d15137617fc2f68c030ef22e024ddc9bb0bca2c043bc8bb093772c0c3bc8bb28e8f1d1c4dd85e5137e2704a2a49bb937a26ec45047478bfe17b455a8ab31141179e3a385ef0bce0cca2f7c3570e2a08a468a45e78bf61d1c2ee832705961c0c17280d30bde179c0298ab7157e17a44e189c528a92afe55f8ac128a92ade55b8ab928a917be38a942924e5179e5e085e7192e17bc5f347478e8e0afa549c783034929fe1ac837b15564eea3a3c40b0bf608241078263000e2aa42fb8c950e8e0c9c03c869b02be0e1c08c41b583ae06d23bcc067197d102e53f840b0bf62a4c10484990ef21d1e02992ee893316343a384988ef31de46bfc3270231324e6488f09013e3d4a648c09125b52f7604a8f08976b392c74d80991bf92d9e75e80991c112a4e2fd858d042607bc3bc8a932a2a0c1c8fe4b6581b24852562c54115d2090a549c58d0596235438a833294ff16342fb4a6d864e0b2c17286bd10ee29460f782128ef3075c0e8837b081616342fd8131064e0ccc38a8d1503de08ac3bc83fb07fa0a0c0158139135b0b9436180ba8ef317ec2c6833306f61c5468a8229057e098c11581ef0bee075c1c381dd08161774193811119460b94969819b0d861b042e98aa7077a02eca6a85dd02be01e400682430b22306c2aa93b31911102e2c685fb14ca0c9c00b802107f2102451c88c90426098c15c83330e2a102c17292d30d7e144c54381dd06f60e1c68a8ca30ef1102e38a8a39081610241fc84010bf61774532832705960b7c0888a870a1a144c3eb95150ee20c0c36795ab0ba917ee19394f72aea17ec19947798f262b140af45fb94ca25bc3bc83f905c203642048513064e53dc00382e30d8655d406c8a6511922a1c0ee89ad0bf217ec5498a6d14b612345df8a7e919325dc2fc89508ef31de446449d38f3a057a464c2e1064e0b8c360957529ee177419985d7073a17dc1df858725dd1de6170832729ee55d417186c10ef20a0c19948759706178c582478396ce04d2141c22505051de61998029003a0e742ee82291946174a3a3c5f90be2270224cc9c5158217d45544131864e0d540988d7f05c50cce5ee920f192a2ed4649428384564bba099c0991d7504c61aa832705960cec363881105064abc193835506764a8443a8b6506664a1c09886bf05ca2a9c36387470d9e508c46481330ef22994977822d07f60fcc289868519220c9c1c483f307f60b94165951514ca1a142e9812713a61e0c109860b093200540d644998fb6145c2988b6b1b16364436f8d8f092212645284d9194de2b3c56089f909de19a48cb47838fb60fec1658327041e55c40d685170a622dac6c5878314de2b3c5608aa913f213bc334863923f11e0e36f8d8f092226bc5358a750f0627aa6c7ca8513da26c453e878386461e0a4e9c60d28410a0e193835506764a8435f82e510ea0e243a3942311922d9419981332a2a1de49578a650572089c14192c125de06b41fd83f30cb2144c8ba87d90a622dac4e98d8b94e62a0c2488aca93a7362c4e989d114d618f403c49d389de12444e980671d19362e53789df158213bc31e80671d8d2dae4b48965092225e25b2cd7f1591054665f8d8902a234ca43ac1d103ae0cce6c58355066621d4943433387fa100c1fa833295e70d5419d4ae995d22bcc5b2852516e92bce290851f16d52ba65758ae90a3a2bca6c5c32706aa0b946bfc6bf067535d673d809b1c05357e0498ee699b7012c0434ca3845a4f9c2e895a2992317742e94bbf877a121a4e5c32705ca1c0c109477983de1de2450d45529ed01de39a92ed04ea52e2008c00d00ee39cc008906f102650f44e5481380ee39cc00689cb114244845df911f079a090c03b8e73002241bc99393cf02e6061c7df881320492efe648912900ee39cc4509121001a011c121801120de01749a681071f7e447c2a783e1177d324603b8e731142448400680470486004483783e300ba4d340838fbf223e153c1ed8bbfa06202542398d749143090c03b8e73002241bc006854f012a3cac9e78d8b1f7d02b602e83af07c901fe25c85491afd01de88f801120de01bc89280771e5650f4aaf8243204a151c03f8fbf2bc6188a03fc161192101de008906f00de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfcc97788a1079a102c2c386111471164e19380d3135915f62be837d13860fcc1fc832704ca014c0ee811901a622841f88593057e25842f78717262655ba2c9c57d0fb2270c1f983f9064e099402981dd0232034c45092ef03d200540a88085079a102c16982cb0496082417186bd11aa0a0c30890eb147245bc20884130007494c5e18593284e000a2bec32703ba04642be938f1761258e4b18976947300546ae916e80a3014421690a69387179c46e927f002a04445bc4995967a2d1424f8b3e92c7258c24f896a91bb054419382e50d8602ec38186f90d7a09942f382e1010a2994165805302320dec5368877057208249488bbf16d600ac4b189770922259a2f3c15103ae03640b5816905c212c620888f882a304c40a888dd1592036438182e104c223e42f3941d0961237693f92c107ea351417041518262054406980d91556074400a89c282a30c9c0a881188267083c7e481328f07005470384271eb1083e7888fc91ca9054619382e50e061be435f86c325a6021413283cd026207741bd81d103ae0e1c74294bf0f2a083c904824b15d223748fa8ed3200a56c48e1408582620c9c09f808502a21e0c17082e50bce1c0c1074151810a04fc036815092c30c9c68a8d17057d054620581511706077445b8111170522de09f819b09091e0e088813f010a01b45d8473d9c1619e604c8e588b170c9c58f420f955604d4a0e82e0841b32fc4ca8d8882a304fc1328131064e083c38194f7041a183c2d582e50b160c1c363871302a219e43bb87db0d0e545455592c1197e35ec0058cea8cf30c9c10794f7041a1c0c172858b02a2034c4b0813f04ca29942d2805328a916961f984030a1905461838961027e099453281dd00a6545496092ef0fae05441f984030a25162e193820f0e060b94a7b85a5041a02144b0813f14ca0b2c2c593c3057e0d5c68a822725de0fcc96a850d0a261d8c551458b864e083c38182e529ee034c042813f02620c9c16582bf06ae34540888782841f02141659313041e1844aba8213100207bc46a420f9782021609f820f03ba1364042811103351366960811105c10216098840b04ca0f3415c820f06f607441c380850222121645b8f8b077f054c2424085849604fc7428139155652fc1fe83f5080e4de4170808d24fe1a1413183bf09b200340af8079010a3a5226cceb71c063b247618ecb1d8e1a843be8678877f00fc364420f827e04c4193820f07ea0efc09d80d302310efe10783f707e60fc44b0813f04ca102c19382cb09b24eec0a292c105c253dc171957526261b0430882830b0e56ac97783bf0bb5136610783f312c210442078265064e014c08c92ef041209ba107c13f14ca083c26c927f2776144c201820f09b2258409f82650816299419382cb0a1e1324029811924fe4bbc0698b830412228498995750af6294c30844d9827e2994afc8327023204fc09883270596034c93f8a7f02a22acc68a420f827e04c419386ff127e4b4c13180d3041e517409d84d90eed083e09f8327127e4b041048a3904c6083c96986ff12c2102c53282cb17064eec989850d1a4a100c39e93c30ee2162c529c28311a928e6969896104ca014c3eb92ef0d0e54541fd84032ac20d6c2a1857a92c304fc132840b026229941938061003e100402f806307f210244b08a3903ba270c5438b830a261bfc49f92df0fae083c13195150af618443b8835b0a861b445df4a3992c210241fc806300be04fc53283270a1a4eec1c38a39127e098c3ba4a3980c6017c20483f914ca04fc28693bb14c20444031805f1fb240ec0a38e8c92c310241fc806300be018409f8265079a102c53289610a264eec0ee8a611d1a00fc8b5496194ca10241fc806300be4b4c4b087d71545258609f850d02224eea132c2651472294c4b08add12e5294e1328a3908120fe4031805f081629941938abf08120fe4031805f0a1a4eec1c38a79151a2b745294a79801a057c2b08a78957f07745438b830a2624fc96f8abe976300545bcc00d16ab55646a84ab3955604ec0e88ab313851b268b58e8702a63f4a2e4c3f72c5109962058a650d921bfc37c870316aa0b8406c8265271e143c0ee8617001a17248454add887e003255bcc371d4109963648b5505c21af4165940b15ba2d5417080d901a61b2438186f90dfe1af4205813114ca0c9c165826506fa5082132c6872a2a2aac181835b1762185c55b927f04ca0fdc0a283f12b562de255bd51506b629fc46e8ab723912ec61ad806d14fe2ec256ecb5505c21b2435e82cb03ba50841be857c956f00544e18aab170650841ab8ab705360d041ad8add16f6128c5ad4b5596aa01625d8c8dd02bd2d5619386c90d7a0b7c08c837b008a345258fc19b03ba0462364c6c9064e2b9608882e4957f185c30a820f1781224e03c889300191b2619382e5157e04c4a2e80d315920b8c2058a65002a4b044e18bb117061b2415c8059008e45bc9a38ab7802a2c7c5728427156d1b2619382e5157e2b241718a6517622d548f6832705c60b9406985b10d92375c15f822723f92ec61938bb3176218545e0c5ef057d2ece393892b0fb2143a5d8d5270596083ca10861706fa1c9a5aacb55157d2e0e748903f0286422a5aac32705c6098c00a82bf00b20d5c1139515111a0a6255fc32705c62afca8a835716aa1dd40988ac92a2a) (q (ReplayFast.packedGroup 6 0x54c2f381ab064e08f4054829f04122484370808306821d5c18382cb12c22cfc5b98b750f3a057c990817c92c3299404681530bce06ac1048131053e26540018a65026217ec1068359011a054c2f381ab064e08f4054829f0412248400886e101060d043ab88dd0e621ecc4b08077093e2d8a4b0c7b31206244c4f8922315f524865ad8b7b093e2db2370c6e10dda2d7a0becaeb16e22bf40be8b7491bb25845b0444f8a2e113c5744209853e0c9c11e80a902a6179c0d5808d041a0d6418385fb000604c453282cb0df255d417282090e4e4c84abb914d1242113c57488dc92430d641838a1f0a82034ca8980530daa1144a8f861291bb143c46e90b51d8602748a948dd91ba034c020805316a2407c4a648dd92f625aa3abcb2115c62c745988b2f164e2c9437687310a421e84274958f124222e43ab863916550a7e193823d0152054c2f381ab011a08341ac8341010617ec001813114ca07741c7879b0fb20a7c46e8b2115c62cc45968b2716561bb457b89f112064bb4ac794ad0a2e149432f866516462ca4904844f0daa0ef430b85d491bb0c9c532834101520a7c4e18b4115da2dfc5ad8b7b11ba05f457f49c3864e29941a080a9053e1b9c4e18b8716862bbc5c58b0302fb0b24384821b064627c448192ed10aa563ca56817902fa09d480749c3864e29941a080a9053e1b9c4e18b8f1612086c19189f1054a4b324e1c6390cd24c1c49288f105561ac214fcb4717222cbc5b08b7d17122e3439a86ed0cd21dfc491890713e22c1a11ec1530bce06ac0468083000608f4008858d1386094432a8078847b054c2f381ab011a020c2fd80030262004414f9575047a274c4e1cb0b15ea0a9458a423d96822c9c11e8b12853f0044532832713862c9c14f8b12938753dc4e189d384a201e42d5824f1d21270e58c8b0f16362c345858b1715ea1ba43ce8077120627c246ec6e30dd22e320d5c1d70355179e5b294890bcd234639a89c28bcf023410683590682020c2fd813114ca0c9c2f386ff294e24fc0fb88d10eea1ddc3cd87d70faa1cb44e1899511ba2b9c5908b6316be2d7457d899304360c8c15285ff2ada248a4e1cb75164a2d645b88b6f15fa1b8c3348d71135b17fc4f848dd8bce529c193893f11a21dd43ea87d7041a02341ac85fb064e24fc37f94a711a21ddc368927f04ca2372475caf10c7e06ec78348dd893e12349048b688bcf02341068359010617ec0018a650bce0e3c0ee81d7100223ac46e8961971a127c5b948dd9002237424f84e915e22e3c31f87a10a423df4a9b91f491d72d645b08b630f42057a46ecb7513a62dc2347c7b30f422e3a31fcaf100f62cb22f3c1530596083418393210b92020c9c080030369172606c816a85d30ba42e48097013642b22e4cf7101463c420dac00d0022028c2f34153864e06d40a9454d8a9a152483a42e9a0f63cdc04c914a85a742ac83c809b1e1d054e098820d06b204d41938aab017252fc04685fb241204641ac81dd158905165b88b6d0bf22bf2046c20d06b204c4193813f011a07740a28aab02310516532808d000607741c787d7027e05141fb83270bf6020c93f8152828b0c9c53280030bf6020c04681dd071e1f5c0a981450c7e02a403c823f8826194a0a2c32714ca000c2fd8083011a07741c787d702a618fc1938a65000617ec041808d03ba0e3c3eb81532c4e08fc19380a914ca04c400185fb010602340ee838f0fae054c02f87d9041a0c1c104814500a6034c08c423f8c6209aa0a9c13f277617240a98685047e5034054840f0cb1054e1f882e8811b04fc1068359010617ec001813114ca054c1c782d3155602349dd850f1a4a4d043b58685047f09b403c801104a208fc821908f02863a5211fc68f047d15f62a7931a88af115c27584ed18cd115e62e84ef1901034e16f80d305964bbc6eb8403080a558422b408d80be04c41068359027e0b4c555800302a60c1c04185fb14ca0c9c9c7927f00da0fc41f983f7015202342be893f04121a1446e92ee828b17dc30b814491bb24ac02980470bee4efc0a2457d8afa179c0d981c1173613bc5d348a1a0ee42a404d8f0c8bcf0044006809b1e0d0b4e0a98d7e83370b4c6ba8eb682a708341ac8083000604c41bf8111027e066c0a9927f07e20fd404681390817102c2bec0110abb3d142a8c09b0019102e006840b09b3026c008440b9dce052477d4153827e066c53288b7026a04e4a5f801907fa506426c840b02a6357c008440b802237ec2a88e191c52116c2ae840a8aa3057c121854b11d6102a26cc2d31c3e3b0c73d8ecb1d3a380c22f8551081709cc60642d39e8a024c008426587e20fd429f420d864e000c1c48d150d7a2b92041c5fb000604c4532832706ae17bc1c48d1503ba07440eb87170d7a0b94555826505220a4c04182d3158a083497380051af50b4e692867e84cb0c9c001835707120744148944d052507d619382e105c64bbc36081f482a307441ac81a8810b0d5c1138d148007099402988dd13860fdc1f983f907e20c9c977800305c608240f785fb057e0d5c2f7867f002a0a62001c9c307f20fcc46e92ef03d20c9c0a88593114209942be83f10bce02141e6840b14ca0b4c16586bd0dfe1be498b850f05be2584209806d0496161c26c861122de000c875496191ba0b7c0a88593064e270c13286f907f2) (ReplayFast.packedGroup 6 0x33443448cd30972107445188248b8730fc6378c428b8307540444593904a36e22c5c8250b070f6c1d54407880e113e4138cc2880f2094330844f001632f2000c6490cc201bc412861b103a00048758dd91b5a3434203880e8003209462591f311ae236c9209279000215346cf818524be354a2a6c03b1ad1101e62584068a1f20e448689f0800333b40008cee89db13145e444e9814232f222bc2cb05a24952227c011001a20943188d79000a026c674440b83ee09aa203c5991b590eee66b86d70d8a330c2d883dd1b7a00dcafb8cb4850753f414180a10d3e368a1bfc06f069b19840064337872e108c67f42d3904a003214fc3d508850a0e34f8cc2841b09cc6794125824a532a104d0790a9a41da0fac0991bf107461f986590b6d06ae0d58e67049a39ea0d5c24f04a6435a0cdc35b0f29033e01a8a4108c6033a0bece331d3a052470c4153814246da0a2c1fd21d504e60028f72826b41ec8a5809f1cfd04c601f8c92811b3d74048909e810f3934750408382fe208203bce1f1fe202847e34053813e028404a8f0480070c9c001805300ee4b4c1818111071101de193800300a60c0c1c48087010601dc0018131011a2eec00882b518510236193800300a60c0c1c481dd0262023424f8bb8811b0c9c001805306060e240ee8131093e004415a8c2680ef020c193800300a60c0c1c481dd00ee0e2c3cd81d1011a13bc37487310eb62464489890710be0444172870301a604d424f8b9514122e8a09ac00300220c9c0298303071207445cc82b51751034e1a68336811b0b2404183270006014c181838b0f360e240e881dd043202346468bdb15322e9c54b87090dc60c8c1a680d3050632142f689f11206242c4668855106e03c463a813505c607dc11b41358d861c0c2438c81075e170a069c323064e0b8417281f70e0632042fc8a09121620dc11b408d81060c9c001805306060e240e8808d093e2eb2046c07701060474001832700a60c0c1c481110262000c193805306060e240e881d703ba299428784eb05c2023445b927d20920014205408d89d604d409c801907fa0fd4044927f0335020e0018a6501062f3400882b518d1020e193800300a60c0c1c481d703ba2994287807707161e6c0e8813101062f1c6318b9b18421b7c1a6811d0e624bc4008886310ca0ab4483891b17e228243ad80a908ad020e03b83270006014c181838b0f360e240eb81d1026229942768083173a30941a6811d0e624bc481d88651556246c17286dd0eb5020e03b84ed064e000c029830307161e6c1c481d10262299436f808d010617e42ff811105ca1c0c63240838f3613b436f89f1120a22e43ad8083184502365c98bb7069a0474398875f0eb501de193800300a60c0c1c481d714ca01dc57d814516b901de193800300a60c0c1c481d703ba299403b874d0a1e034c0468b6f15fa051615a8010811b13a424f8b87160a020e22082b5228d01de06983270006014c181838903ae0774532807716ba2e1c24f8b6e80ef034c03b83270006014c181838903ae07741c5830b14ca02340a9817d127e4b4c3e581ef01060514977808516422c9424f8b2c82fb299446e4153864e000c02983030712075c53285ef02a62cba046c32706060e240eb81dd14ca023446e815383ae07749698963050605164b2896d093e25e2046c32706060e241c5879b03ae077410c808d171a2c1c5b98b8506460a8c22085c081a70c9c001805306060e24043c6f915c9020e181801713124a4203bc5dd2aee01dc193800300a60c0c1c481d703a2077453280830bde336c043808d82224b4a043c1450a1e0234043849f15f501de193800300a60c0c1c4870315c9014e03b85dd2aee014a043c5f916fa2c9c5768b5b09d201ec043408d96be2e34596863f160a13a4043c2a31e65020e041887516f5020e0418aff0bc22c02041c5ed0bf22dda029c07702a6179c0d5808d0106014c381817c80a702340a985e7035601dc4e585dd064e17dc104808705c61b0402985d7073a07d2043c08d02a6179c0d58077041217dc4e585dd041a0d6404185fb064e021c172858b0d8217542eb842d077a1a142038543023207741bf93150289021e04380770bba054c2c9820d060e020c2fd813114ca014c06942099192001a069c2df0596034c6eb802917a216e45d783bb16a5021e03b81530bce06ac046808300061bfc11e817d028a2994001808d02a6179c0d5823d12c6020c106808d02a6164c2f381ab00ee1bfc193893f25a6000c11e817d0bee272c2ee83590bf6014c6eb80870ef2044401488eb175e26fc2a085f10bf22e5a0bec5dd13964aac2c185d50ba24ac203bc32700ee1bfc0be87d50e4d05f60018077047a054c2f381ab011a08341ac8307010617ec09882cb02fa0824990879b064e24fc37f8a65089e349c1a082e9229a1a3c14f82d304ca150424386d10daa1144480850d0bb61ddc2d58610889f113c9f6914d05d11b8633494b88d1f2cfc4688b74853f06ec24f8ae68413000c03b820925a508f60ee87d7071d0826088838e82fb02340a985e70356020c0018b2d00222e1c1528b0480ef054c2f381ab011a08341ac8341010617ec001813114ca0c9c11e80a9053e1d5c10489210dc200440be8b5f168a2e345c78b7109d21a3c03b89130eb505f60018a65026217ec1068359011a))) (q (ReplayFast.packedGroup 6 0x2052168d51101730b4405c8674921f1064a4f46cb88321b2a480cfff0aaa3fe2475c6a702bd0efe1df8f8d1fcd239636c92ab0cfd23763ea84aa91af235c46e8bfb0f4a2fe2139d13b04e63d7246ec7ab0f7a302246bcc05180e1e9c5fb48d189f60042464d57501c522fe2da82630b6103e607c8bbe916f0a2440b4895872a2252443c99d2af510862108886913b1ce437987c70ee1222e1a882ab1a21221618c8d38862f031418b4875a0ee156c83a46d7a646009460e458590ea161436b8e8c90eb572c7244871a57e08ea432d3a511152156305953a86430cac1ab844f061e03e42a140eb81d60d1c42a4237864208dca4a88ae90c70cb4393485b837601ec78543bb85ae0eec906434d862a0d3208cc119060a0e3241cc7b905660dc2413c1bf05d5207e32793c6902714244d9480f802a3c1a3cac1d726a91e4e2ff81fb155d1e2e19283888ef30c7c1bb92cb1a711d7e33388e7153e1ad23abd2cd0c490c5e18b82d88e670c941c5410b8216000a398c71504520c3a36cc67f04521a1236bc14f1c2d1b565e885d7074200aa35cc6270cfd054607a81508b4300dc30e82551b79167e2cf86b90b411b4e1fe8d2e8d1f321c64487b5185d0eb61d68bfc828f00340a38471002a025477d4471814200421d6c3ad245110261e893e885eb0be417a81ac87fb132c20483fd08e11a261f0855b2b3d19ce19282148c87187412a86428cd7007402c46638632314a324c6fd08d118fe3b0876725a914d629a8ff285c30364170461f86b206b22fbc3dd1b79172600690e107b6187c873855b0bee416c2e4816102ae18fc7d645c9801a005478c841d246201e42fb905b21c20f6c1ca861f21ce156c93f83f50c3a17247d6882b0c4621cc93c901b10ae226c25c844304861a84346818b02be243c87745c9801a005478c841d246201e42fb905b21c20f6c1ca861f21ce156c6a78d4d0222502c0f3805d0c92220444c84430b921a84875815f07c615c48718d030485192630e88a329ce12fc1218749203517de2fb800c8c8f042425a463f8c46406a30fc00d002a3c64037809920b517ee26a81368bef005404c8f188bcf47b491f805d04221c0c56445d18eea32c463345c98d561a7400885bfa46201e22cdc7cf0f25162e9758f048a37026c789410380be040a26fc88f0351131e9c3844288930f3c20d8699006e0e5413a8ad90c4207245e48cb3107e496c41e85bf0b3649e444f88e5074e110c339844909be146c39984c68aa7541408c4547a726085c2e480548a7b106c346949729d514b62c68cb28a0b141405088128a53001402945058ab60f6c22d85050142403cab480528a0b00c40a584bf29a113ee27d82b505622d3227dcb03056e2be2278c2c7068e48e420344c58a0a4ba2255c32d0e49113e1b190da880f1bac16b43ef8dee366a19cc6f92af104b6096833887772314428434d8dde07fca8c8236866f1d0496b8658852f041c02e427782da03820d0c3ed0a8e116c278418588ee0fb41f583d50a9e061445f85270cc619aca398d81076506161ea847707d6221444e8296820b107420d8e0a80d720946d140078a0211a2000cd61002a00042038d61000e148c2228001002a33cc31f85f71999001e0008d791ac200541698631020a01aa000cd79000e197c6b080150dae1b1417f8553246219242db84450bb606841258337030a09dc3468000866f0bf432f82ff002a0a6436282f30c22184c1e687270732198413bccf31aaa09fcb0a41a1800e197c17f8d6105fa005414c82be820b002c2f3406b800e1114666868d1af21b5c36282cb0b6e32d42cc858b183e07ec5ef40079af201ac41284451ba235849188ccd0a46355436b86c505fe0bcc0828dc90b6a1ca42ca8007066613842eb4105802a1774255406b820a365c1a68d61002a1b1436c83010d12002c0d0863f194a187420e833704ee2fb4243806b1952115c0b1861e80d70bcc17e830105fe1a2427d8395281e3344264856f105601ac93c8ce111364dba13bc61d0c6209dc29683ba866f0f742948cd68343358400580150aa6192440e806f034233cc3238d551a3e341c19b8dc483431b1436c846f0dae18c42db81a10a5206120d0cd0105fe0bf417983011b0e4e2443c92631a9a118c2cc8c650882068468c41059ac217ec0828dd11b66379c412800b19ba192440e806f1b86344c6ef83cf07dd04166b08015089e1744262868f001620946e38cf31aaa094c08285951b9212ae01f8bed2c0104162558d0708ae1e2c09f8459020912ae29e92dd1a3e12ac6e2468f9ac2005440f8da28ba335e46b09231088a1b4c362806f0eee207436b844f0b6e192436286d908de0c0424595b50ba2090c23b8d7c8ba3315462d863918ad13166b0844f002a32d46668cc3194a334c412861d0c6209541dd8bed0a522f8466444af895e340a227cd61002a0bfc17e82f30602148c2a98277088a453431f8827089e32946698cc9072a1074681861d1102216c2e884c509f518fe6b08da3001633322fdc5fb0cc218fc323cccd0c9236e231fc63f0a5509de13b8d608bf714ac3308dc710e2198431f85fb02f61b6418083af0916358400a82fd035a1b5c3628ccd0aa648c423b85b71aaa11142cc8ba08c7f198404885fb9ac2005467945f7812214aa2f3c6610a56024467945d58b76191a2e8c6610956) (q (ReplayFast.packedGroup 6 0xfbc37e87710e72095a46bc6c9061601ac0af8027152227cc06f80e50fe20fbc37e87710e72235a4f9c6c906160074085805491af2b1c465c7a71581095e035815f0e66095c1c546c988061b2403583f30eea143440ac6fd073e11b212bc3fb080a1a1415c825711ad0e461fd84050d0a19fc399806b02be00a41ce832d0c120e2c10a82b9072227543d589e28d930c2c58f806b02be100c1f98029003a2b142888711065a49fc36488150cae5614a9a8733061e0e2c14293e68d931b244ba481588060fcc288817d12fa1edc4b647f182be009c06f80e503ba0fbc562430b8fe201ac1f9830b0fe20e3c15c89f715922054196957b132e01ec79f48158fe22054561815f003a2b043ce8ac706b64322431c029065a56b240ac38f15922c7c2ee849900d61dd43f8838f057227dc564815f07e649fca438be3110e2a444cb800d0ad60b9a21cc0290df629821c8c43907211fc60af8fbb00d601e2399c40507f61b361ab95a88caf195c350868b2371195e8db8695239505760ad815d071a55ec1aa95d48b830fcc93f4499803a01641e6813117690efe29992a687233a8c12990fa861701c412b89dc82a7054c7514257a2e2095c74342a9938e29745568d0514250a9624c8a1e82fb0efc0be406b80d62c0a14ec01d07f6170213ec0a11cc101ae366840507e601ac32985a910c610141f9806b0ca616a42d586cd16322b740af839f158a0a74154827d054a1cda13ec15f158a0e3c17181dd04f90aa63668add003a0bf4acb8390854b10141fd8307061631cc6da829304ea2bb214ec6cd15ba0bec179832b064a4b5413ec15f158a100c1f98027071e4b940ea813701be49fc40a848514fd01ae56e815f07e609f458e82a500d60bec1798af70cad01ae3668b1900d62b7415a829c854b09f40358b19056a1b341968b1900d62b7414ec9dd053a4e444fb427d8d9a24ac56e86cd15de01ac327931304fa18c40af840507e60e84014802307f60e7430882a50bb64e9c1ab93910e660bcc1888673240a27ac1548ab1154a167e3d28aa885530e7c0ff86ef0b3e43dc46587f105b602f422e82a90dfa11ba4f5ca0f14221e9450a42a994de29ac3d28a74854b01ac32793130d9a2c6456e840507e60e8401183fb004e0e741ad873924261ccc1c582a905e60cac902807d01c627ac1528aa5141e250c5908a6a93d7009c07189f313ca24cc4f58b2183fe2be202dc60f1b36016a58fc01d073a568a58ec0291b391b3658c86cd1a8601aa58dc1ff21c10bb608e9036847700741708054846b08ec17682348eab1d540fd81fd14152c6656e911e962f28bc3078a8c9627028472546cd80d62b743664aab892229da366c2b1223d0aa601486cc80d72c4c03586f30e2210141f983a1073e008c1fd8027248e200497a82f3126248144d28469135e038c0628fd280d70aa458183a1073a01ac55592130c212c160038a6a9557057c58b89c50f522722035cb17160a057c5558b13160618c41cf87130e7201ac39b4b17960a26a2003c6fd000d2c4e582815f162626a2154cb0502be26a41548b13938e2bfe3dc89c08553057c56e8b0513522c4c38889a30de627043d682a91392359457f4b13935227143df89c088cb1c4420283f30742008c1fd873f240a1192139c27304fe09d47964b0d93d20adc4fb4b07a23e0db48404b05960e2724582815f161727043d28b0992562712583cb0715ba4bfa583c01d25f12c160af89c7080a0fcc4e086530f621edc4e28ad713692c0e13e916e95df0bdc93b49bb8a5e120a392cab90be22a8213ecadd02be2bbc2ee89bb15ba0e841ce8ab50bae0bdc1818725093209f41c58a4295df1aa43539132937726ec5818a6594ca2bbc5604b038bba1c941968a430bd226a24ddc5dd080a0fcc39189ba8bc7177c2f189c0937709f42f085df158109f61b48add02be26ec2ee839f15822a3455486a9152e193c6b28d6704f92c063898aff8e724b52203c313080d2be60628fae95ef01c4260c4c11d0d2b9657289c695e32ae43d28abc95df17b44e04aed93ee27e43d889fa95d710141f9865905722a32091c3f307420e7ca9685b502451c9620283f315aa1c9437a865295d30f9452c4ae7812a3d72572c9a90f6a271256ecadd15c748c47434add9ab6003232bc40507e60e7c32b8a9f0e721cda420c40508060cb4420838c951b2a345618ac10f6a290a564c01d07f60ae493a4ac595662a5454c87b115212afe201802703963142559cab315861ef45654ab38f6e1ecc5604a7f94fe25d2555ca97158e1ea45604aa3940e1ebc50a4a9f93c627743d289de952f2a5c3d687bf159d1e8e3d187ad0f722b423d1cac70f462b0a54bca4f0f4a291a546ca8d14961ec45234a8d8f7e1ee45654a878f7e2a5253fca7f0f621ee44bc81db148d29fe4be8acb03b61efc5254a799a46276a13ec27d0e7219d2536c40307f655842a14a658bca17a44e24a618dfe0852529d231071d28e628180db08d5287e55289b90bfe2aa24e9c70508d9205620186bf1029272e04d8e0c9387186ca1392fc937f298c4c48a6e932b0074aab4989873e0e7425484951272544c52f497b8922129449d4963886601842698d8c92c30434027493f808e5812490cbff28e5246e59c8b370f622cea12fd0eb04be3a4248cc063099e0332489c56f2289205620786d10eca) (ReplayFast.packedGroup 6 0x3f9c2758a99028608ea251c4a300b604fc039830b004e037c46b861388060fcc1cf85130dee11b2251c05b027e0c2c01380df128e284c0608fd2877f0efc56187c315310efe3dc87bb15210c2e400807285db4d240d342e3913a4eba039c15f00e62bda0a1c403004e04ec1df81368187274c289407380b604fc035815f0806009c061830b05961bfc309813b160201cc0a187a9113a0b8c0be87710a0225242528a7485c704fc2e0414385961bfc580810b00d6057c52787a7146e1dd4a368501126e1294518407380d6184c02d810b02be1dd416586ff1602009c09f8403027601cc5278a170f4e28dc28080e1146e04fc1f9927f206e3a1c08e81431316074c840407385961bfc5808027027e100c09d83f30f522274515850101c20c9c81b82ed05c601cc4cf430b80b604fc085815f004e0e7418580e501be23845308501094628cc24a8a3694c3016c09f802701ca1a6e37e839f08d10c2e085869b14020c2c2358a3113e7129424889372ac228ca185c15f00d6042c02d8a6113e6293c3d38a370a020c2a530cdaf14861a8e351800093e71ce438992d50dfa0c2e1858a308d37057c1cf87a90d361bf4236469b80d61a6c3ba423b827e0fcc11d469b80b604fc20183f30a1a3f4c09f8403004e1a6c9108137243627cc17689ff018e28624f9c987018e263234dca75018e2852061c05b027e042c0af8027148e1a6c3ce850114de030c50880e50617031c7e940c382be016c0858a470d361404537806b0c260c2c3b8894501863f4a3b8c6ff28d90c2e09f802706160382309c6ff0e7e1dc2185c3270dfe1a6c09f840307e6009c09d8a2705c640dc08e899900e7074c583908100e6050c743423ba4fe05f202dc10b02be0c2c53f805b04762a3428386130d3727cc54a461382be042c1858a7f00b608ec546850709471f043df8a9085531a6c3e187ad153908ee53082a904760c2a154c10b02be128c1548613150e284487081ff15c92a1e251861302be016c3da8a1321c207fc4e34a1f93e62a1c54849f38f861f04560461382be016c154830b14fe141c28484a313e61f0450890e103fe184a4f9ca63152a1294248893d2ac229da44ec89d153a1ea454a489d8f821ebc5674613936a1f044e242a980b629fc185806b02be0aa42838613113a26d43d789c88d372b1c3d78a908c270aa41858a7f0a0e128c02d806b02be227458d8aa28553128c2c6805b0216057c4f98a130d360aa41ce89c703fe16341d087a31586184c15992130586434234dc9c700b60c4c035815f03fe43ec34d90eb0c1a2b0c55d82b30d164a5a34dc15f0d362b0a4f9c4a300b6057c4f987b91636283a4f9c05b15fe057a251c05b14fe0c2c035815f09460e8428389f31baa2a243e08aa893e727cc54487af113a2ac2251c05b02be128c55687b915491ece00e93cc8947042c035815f13e62a3202dc10b00d6057c1d0805b0f6616dc2d989f30df61c0458b8a47094628c23d9c10b1352042c51d805b02161ecc525830b14fe141c51b8a1f1636280250fc10b00d6057c37f95750ee2291c39c87a7149d1ece02d8a7f0616042c0af8a1f148e1ecc51b8503146226a487081ff14020b842528936943f042c02d89a921c207fcaba8a0080b72c64085805b02be287c5464b1994fe0c2c085806b02be141c51b8a430f561ef4527889d148d016e53f830b021601ac0af805b0a0e1bec3b88a370e722be652787ab1485016e085806b02be0e8400e805b151929fe085806b14fe235c3ba8a4a94ff01ac5c08a7e93770e7c1ce89ba94ff01ac3ba8a7f15f12c0e1d081fb03fa284c55687030b6d2be60af8af782162a3253fc79d14c255d45308a130626284c03589f3155a1bbc0af839f073a271c0ff90fb21ee29fc19783ef14e61caca898a83091e117452e82db0c1a212c5618abb15db233434588fe94ff0e7c53f8add8dee11a253fc947004e29cc4648af893e70e844f94a6180d60e8400e8a1f00b71bd402d85b0943f00a4ac349f38dea16da3cec06b0ee90c2e3ce830a91af01ac5c042e783720b9a3cec10b12be057c3ce89790f7e25d23cec10b12be1b24035815f0f3a25b43d7889d12fd1e76085895f0d924b7c497850112ca100c1f9839f073a447417c8487092625a2364c15f08060fcc1cf802712fa144c3da897907de200437b865781be11b2185c06b0eea2e044be410b8616042c1c8c1dd04af007402a416595822b1c3ce8ac28217057c08582570d92195c0b2839115222b1c28487a11585195e12b86c900d6057c3ba8b8115862a643d58ad087230c2c08581cd08060fec12b86c90a7e075c0b1833902ca2a444cb894314d6283c56380c50a423fa20b2c2570616042c0b1833902ca1b24035815f0722195a12bc30b0216075c035815f158a1dd40b1850925a6235c12b8a95127a129453142578f7a28444a2825714dd235e5488ac1093e29aa364c30b00d6227419683f30216075c201802710c655d4441850b01c62e045618a131532251c5398257888203147f2410b861601ac0af840507f6009c36488d70cae31cc4f982cb064a042c070944125aa095c39c88831589095e0af806b07e60fec46b86570e6627cc192838b004e1b24185810b27624a0c2028029073a19fc34282570c120ae410949f382be01ac1f988d70cae1b241859283004e037c07287f10656)))) (q (q (ReplayFast.packedGroup 6 0xf6ca6444618fae2f8a223c28d1e85101e37988dc877f114429a43bb86b63e8a061c74d01850e469e795ee83e74c14230404b806a07ca024c04b00910dbe17c948a86170f8427f42db87b618da150c52315b5073606189c7003a01cc5258ac30cbe10141f9802907f60e740e686310cb2194c15c89fb0d06182456583230bfe0a8421f8a5d19463122150c29b0d6623bc41a875c839b073406182a113f601cc52580c115a2016c16d830b003a4d243d9930f1c0201ec4cd81d50a6615ea185c0c300e6292c0608ad106b6007418542db81860a844fd801d269207340398a4b01822b4402d8ac306b6057c350843f261e0b6c185c5c103b6432216dce0916ce01ec72b81d513350a8600e9349018607340398a4b01822b4402d829b00022b0c389815f07e60ae4038800d0d4210fc9878b671cae0774af541cd818601cc5258ac302be10141f98a991566073415c865908820a8437a866b0c1e12aa150c9e1138e00a455682130c7607f488341cd82be030c54c8ab3080a0fec34183f3073a18243298ac3018611041ce8609155a00744e385f5039a183402c41cd80b600a447b91e9042a509a063c1ff1561030e0af81cd018e0304150835b0186007486442b3803a0fec1959396846300fc11842a1959e1ec456341cd818e0cb438880c301820e841ce8841071a0bf4181835b0e664b5440085db0dba1bd40e642018eaa26e44d282011341073656389c9157a2ac450a8639062a07fc1dd40df8436087c4fa40c780e6057c06380df00e6073450086eb02be290c1508a2f132a183c2ee860d135228ec51e831503fe087c31c857f291e1a5c46042a180e6030452789bb146603ac2478a3082ff05fc80841d3892228c20e6c80101bd04f64dd84911465030e039815f027a030c063ca370f6e290a061c0c100e604f452780c3137628cc06380eb146207640e640c7827a01cc06180eb1462030452789bb1466016c20183f3003a0fec013895f0a2613bc15088011b362f3c0e98a0101ca1bd42ee808924fe031c51d8eed1c3e0e8c049803f1f8d0a8651881cd892624da09ec3910182100c1cf83fb073a04f4182835b06b22a744cf853f09162eac542413d827a030c196838a827b007409e85c103ae015209ec15f01820a841bd80c3065a04f432e859a827b030c20283f307f60e7409e82b90d06182432980c3027a218c137413d839a04f2150cac70f6e2a720e6c0c3100254b209ec40507e61964061832d0182100c01395750566508c15081d7039a04f4441840307e6009c16d42a1818210141f98659018655d41599423080614443f882a085b7038c285816e856711e44f142a18806009c09d8479090a2552061c0c301bd059626e846e8187057c1c88ac48183057c3bd80c10186059211dc0e1090908de12b810b873e23ea076c8370eb9030e3d2879f1595030602d815f018603b407582371002030450986f115c22b5c2ee8aad0746042c52e40c182be03b407582370dd21e7c061805b15c22b5c2ee80c114b2042e306810a846f29cc3cf8a6a8217016c0af810b155a2b0c50989c715760c540ff866511fe233c22f884d05b5042e385879f0e5e283c55289c1156a0b1c18a81ff0afe087c085956114fa111c3fa884b05ad042e5078237128503b6076879f0f422a42076cac30f562a62061c07302be292c3cf8a4280e7057c039877b0f4501ce061807315a2057c1d0839f073a042c37a8609138e4a6c55d83bf15860c6c159821f14521c342f489bb1b360b241a18a83128e03b4a00410b80e6016c0af8aad077e2b0c0758a730dda0e8c52e89950bba18344e3880115760c6c159821f142615fc0ff8233291e2bb441840eb873e009c1f786f71106042c194865680e7057c1df80eb00e6030c11d82a102be1ee41d0839d0f4629ac55289bb24261ba453e8ab50e1e111c2f1857f1382200450782c703fe101c42588510fea23143a7859c8543057c3dc86f51b361e8c53589431376124c53e40eb80e6030c0af80eb054208ec3d1815f0f72016c20283fb073a3c941b7830b0c121a0a1b7c3fb132a183494e430b81822962150c3bf02bd03ae0af80eb077d08ee1cf86f702161b2423440eb8186057c3dc83a1073e1e8c4fb899713760d1453e870f01e208ec55286f51382366c94d831b04360a844a18a25036e0b24075836e8477057c3dc89c110020c6c10d8a0f03fe13c2085c39f0a062b7206fca8d02bd01ce0af836900e62a3409f802701be0fbc40080e481bf04fc0138cac80e701cc061c15f06d22a32039c073027e057c3dc80290c2611ac40089950cd6183c552821514d6283c4e081ff09de3eca060caa5074629aa039c0731002057c3da805b0182030c22f8a6e81870e7c382846e818304fc20183f3073e030a039c13f02be0da40398613151901ce0af87b908d601ae53580c7141d016e0af823b09461e8c02d813f00e6128c06f86130616042c035815f149628048b887531fce0304063893707de28c23b7c2a915f1128e3ce80730de6037c388805b027e100c1f98027223a49fc17992d50e7e04ec7e981471d0d037e185807300b604fc01380e507de037a11dc23b00e6016c09f806b08060fcc379873916021dbc179911c847701cc02d813f00d6100c1f984a307de144c5c0805b027e0c2c013807309460fbc07283f30806144c5098a73018e) (q (ReplayFast.packedGroup 6 0x4854687868501d2176c63c80df05da0bc44fc89991422289c983831510ba249a178c3230ead0bb65678a85092229d216cc0c30f361ad416c89fd0cce2af216cc0c30f361cbc445866513e908de47788ed120e4bb431289f9260e2b3a105c0c30f3629f45608ac7132e1b7c4f8872f06a614947e8890283ab1774061879b0c7a18e44c089e313b20d4c397860b14f107460fb86310b6d05163888a6e825b289c2618a10821700bc0618b1f0586034c2ee879b05360e841ce810b0fba484c0968a4315822ad418d86df03a227c2096c10b163e00bc061839d07420b0c3ee921301a6177414d81d528460c6c0a2886d025a082c3ab8a26825b0c6c096420b86360bbc41c41d5948e28f4191862503a3087c9664145920e20d43128239043e2ae2096c3431071042e00e8059053600bc061879b163e034c161810b0f9a1c4400083a1073e1c7c36d840508061d2c096835d0e5a17741f9801d07f60e74307860d002a0154329867f0532558410c8145147a28cc5278a3b0cca1b9c31c8d95041611d48ed414581861f34388829b00020e841cf86db0e5a1e6c18d8239106622e40a2834915621b9c3ac414585360c6c11c883510da20e2096c5dd14862b1c1a4866b0c1a2ad410f94bb037206fc4cb812d12e9042e01780c3163e1c7c16180d30bba1e6c14d83a1073e0e743ef92132536042c55a8a431522289410f81c7068652ea085c3a1005e030c58f871f073e1f7c94d80d30536003421f844114aa28dc50e860f06360d0c4378a8881a7007400a8055028a034c0ec810b039b48c45bc410b81a600bc58f8145003a016402a800d03a20732069c02f01862c7c06982c31352007402a85dd0f360a6c4a981bf05d621b4435884f120e22e408589af0dd213bca58875b0e5a269c1ae833a8217030c3cd810b134a0c4c16c902f017a2714309846a839b030c00e80552ac226c40ec8a39039a26bc3e6849113890746ab089b113820fcc93f8a39135e01e431c84911372183c4e240d3828a007402c83cd163e015400a802f018627042ee879b070e1f643e889c513921cbc06981d109320734118888b0c7a268c15c89a083a3030c3cd83f311f249fc03882e1057226944d1902f123a4c1a0e6c015003a177402c83cd0262270420283fb093208c431c868d1372060e9e4873c81a700bc0a280c30fa227243978015163e00742ee8059079a0e1c09889c10f360a6c20283f307f648c432986590c160ae44de867f1346199439e80d2828b2704acd89b481832704061840507f61f3c307860d139226e44de867f0cca18e48f74073aa6206b2017c9c700e62ab40608145005e43ac2fa8ac2805f05140398aad005e2b2c4e381ff2aee284a0a2c5dd018201cc55689c7080a0fcc0a289e100e2196c0fe866b079a2b0c31d90fb084e39b20a2c0c100e62ab40178acb138e05140ff8182828b03040398aad005e2b2c4e3866b028a060eaba8a12828b0a6c0768831106620d446688ad10da1bbc14d83a1073e18345618abb11ce483447f89fb0d16199415c815f15a2292c38f929b11c628a2076c5dd046903060178acb005201cc10a86f90652271c0fb82132bee0b9406087270f36177438883a1073e1b6c39683f311f20a6c2028403003a0fec56180ed14960b0c0c18ad10e960514687843f2ae229743068abb0cfe199400e93d502621cf20c1c79b07420e7490994230f9a2aec5148a99043e0d0c0e392a4828b0e841ce83491086348c32f9211157503b63cd829b0fb20ae43e78a9913f62b4422080d386a23442060c02f159600a40399577042901ce0178acb080a0fcc1d086f500e622fc32c85b080e700bc565801d0c1e0162017c9c705360c8c0a2802f0f3601cc4fd821b15860b0c15f85ff070602a450992cd178901ce01789c706461c6414d83a1073a2b0c2ff80c105721f749098abb043e4b344e38ac30bfe1e6c191801d0e3a40bc3718a1300e629ca060c9c7158617fc017879b028a0c8c14d840507e60e844f08659030603040e886dd10e1030601789c707e6101432c89e103062b0c2ff879b06460a6ca96823714e61b8c438407382160152017c145138e1c6414d83a1073e00741ce815f00e603040008a4b15a21c4c1ad80ed0572484c5628ac315d6278455d85ff043e060c017883110be0734a968703100e1b6c94d897d02861cb451480d31336075429982ed1e49073620283a117ae0744942870115061244539418383ee2c0a076c9fb01822b440e6874514520d2c164807314960d6c3cb89c70436057c19187090e322b145618f250a5e17fc4cd8a8301e203b41784145938e0c8c384871905362ab42fc814513f6086c29a815f00e607340608a4b15a20d6c3cb87450a2e28a4164834b158a3c94297899b150601ec078849b0fe60bc42488947104620dc5398183005e28e408581b303fe246a29ac9c7028a27ec10d8aad0bf214d20a2c9c7155a17e438c829b07420e740a2879b1412242c478857f0432087c55d85db2426197c56187dd0d620ae431d89e08aff2ab44e387190bf2051429ac79b1412242c41b8323053608e20a2caad138e0e84014839d00e603045258ad10572484c30889e104260512289c3d124a1115e22b940a86df0c041b745118a8a1dba281c49f131113fe058896089e30f742d0428385060002255c4132589128e3d68c5e891f) (ReplayFast.packedGroup 6 0x86c18b8329135a242c478883712064bb419185ff07422a741cd83a3087a0acc545821f0cca08cc0e886b085670e841cf839d0e2a215490886db056627bc396888a887b10141fd865f0cfe1ad430582b287470e841cf839d2626184436d872d0e7e1b8450e89ef069e26dc908439b82ca0bc4371802f056a000410d831706520c8c2ff86fb0dfe2a24503837983fe21c2194c7a50f7a2a7218bc5ff08b20e7c3e58b0102be016c37d86ff08721ef45448a07074607fc52a90eb0c22086424880f914ed0bc610d8165056a0004017801d152a110417887cb07762c0437d86ff08720a945548a1103fe43ac86a867b269227e478f807b13321a1c12b42f184362a542208165056a000401783a1073e2b3c3d5815f05e21c541a685dd06520c5c92e8616869b0e841ce82ef0ba50ca60b282b50002086c54a8acf0f56057c017844105e21c541d0839f0bba182c55483170db61da437f8439142207fc881845b21e90c5e1d0839d0e5a1cfc4458a2713f20d3c68e42f1959e0004017840507e60e841fd867f06962ae4332914f1ba647ac8dc863f0c2a18448f783cd0df6230c2db88f91d7d0abe39f8af2855719a43368ab4843724ac017416582ca086c4da802f13821ef4584421b843627241ad81650f36007402a823983ba545210dc165161600ba0b2c02f02be1f5c3ea89b5093e2712099c63f04d5030e67a8ce7197602546b540c18646087c2f6850f047100be017821a81532b042488a7c805f030420283f301da0c9401789c1055e2684054865313720bc403c402f818203b4192802f080a0fcc15682b5054627744fb80a906ae194c061927f001a028404d8e87000a37ea061c0ed005e00743ca80548183086c23a834d01861e6c58f85dd018210f4817890511722134076802f0742198c55780bd03ee121c24982b5055604cc4988317135e059403c8329073626e20b2c0c30f3610141f9839f0c62194c2d4816506f1124e10d80ed005e2c7c2ee834d018210f4243801d13820a8c4fb813300a9121e061879b08ea2abc0fb848713820ab413489dc890f030c3cd8aaf03ee0abc15a8269134111d64d282b5141d10f64e282b515810f7e17581bf12f10dd6305805886bb07749214353800a39d21a8c03128cd0d364e382b515850aae15a82ab1345080e0b9820285cf27e452382e713310d2e53289bd156a17fc55c432985e207fc507863914250bc64e3863913810bbe2028023003a0fec013839d0db21b5433f40ed81da27041588a4281db0ad415b89a8818310141f9801d073a01641f285dd0c1e03b4306865305de086c06182b5056e26a43ec80c1088226d2177c9c1154a283c55a81ff0dce087c52440ed938e2b0c5098aad056a0c5437781ff07be03b2176c5dd0bd62ba2085c01d07f6042a099c35702650b8638887130fb90b6616c8ac105b22ad42f08aa485b31c942ef85e515510b1e04c907e85670acc548843d14b10ace21f844114a908de04b80931c9d08c673c809120e908b658682a70556290a10dc02f002108664df8219094a128454a4219927a140c4a24167843224ec0b38938843308640b3849714c5086653b84a114bd060e10c818314ee12a45404219927a251424a893a841f100c1cf83fb073a120c24381010a7d082e1cf839d0202122a0eacacf0a3a2a520c1c49b092e2a520b3c493091a24f2099c3f30f2a49fa098c1310386071451b4131926e071c49e410b993e0a52078d2b306e103a618f8c3c81bf04cc1078f71013e381a069c0f52be100be12b802f0186042c1c38b1f0bba1e6c14d840307420e7c1fd956101a61c443ec87cf0e3e14e400082b30db61cb407880df153a29dc4c885250485037e06f80e881e303d430f40e987e60e744cb898f133e110428e888b236647344c283d1007e0ae40388eb881bf06ec783807b0cd60f3409880df088242ac290851f1509037e1f98a7d13ee147c15c80711ca5034e085802f01862c7c06f87db0e260a6c00082b32ac20e1c1c180d30bba00740748183152a11040b380f113f2075442d8999272a03d402c80bd0006182c508834d155107564fc8441053600041c38405005200741fd8683157208b433388d5216203d40dd899881e300bc061810b070e2c7c2ee840507e60e841ce82b9242601c432c80f113bd059e069821b043e059c4fc4183853600bc58f85dd0186034cab080df0fb603a4085871300020acc178821b043e059c4f7849513d9059e01780c302160e1c58f85dd080a0fcc1d0839d0572484c038865913b603c630a84990c7a0f3411840e9952229f424a8ac081bf558408580d3005e030c58f85dd0f360a6c3e8801501be2b04563820b06461b7c4f8872f01ea240c485837525da20dc28b823905de1e0206fc02f02160054061838706fa0e0c1f980df272a03d40d284e716f1037e0178b1f01a6042c06187d12ac217743cd829b01be0c2410c800305e22a04567899914221c3c39780f106a6149416383152a55037e0178b1f01a6042c00a80c3070e177400e8059079a04c43e8829b080a0fcc1fd80e90932037c15c86590462075431e86390d1a060c4ec40df880a0e841fd839d0d0a08dc2ed80df05b20bc439e89f90cce2ae2074cb1f005e034c08580c3070e558420183fb0fa2150c2bb829b0bba10141f983a1073a23e493f807102ce521c1708a390572))) (q (ReplayFast.packedGroup 6 0x26cc00e8367017a1e649a4807316f20074017873906ce1e649a4805b0806009c93d94e1035d01ce00e84a700e605c205ec233005e070414d800116021bfc36e814302be087c39c89b30f8e009c29b8235067a08e40b880bd01c604340964239804e072c0c593a2846b009c07282350b0a062c242423592f212444b44233805e070414d80010286057c02d821f0e7226cc3e38a37148e127c518414380b600bc0de81430389087e02d802f260a18fa10dc00d0022028404d8cbd1d0e37ec31f80048417016c017822d056e222451241fb82ba04320f0c349068628aa0e2ca1f146e291c3de8a428383016c0768010837b14441548a368377082c54041b38cbe19940a2d211147904ee10c810d937e5584086411d952a1234540410d893e2aaa065c7110e260b8a033ca330a3a293a02dc02f07e600a4086927f019605141828359023a019c134826d0c9e016c0f080030429016e01183a1080a051418382fd07f60fcc017810d24fe0d54065806704da481401384030276016c11e81b280cf0074065802f00ce08f402a41b38d36009c11d896480cf051408e835506b2032c1f9810d24fe016c017839f03c2019c37e87f6823b04340a2801d07f6223c1f9927f16f1019e0138403027625944c68a1913a204740338e2f055a26ba0a2c0cb005e00740a287d706ba01520a2c0cb003a05140b2d35500a9051602d814514c60546acd8a6a828b051400e93d4828b205401740cb805e032c3eb83870faa1f2c1f9810d24fe016c00e814515920ae402a8059079a05440b28f070366324498784270c9e0a920d9c1b30882393a0b2c3f3021a49fc01780cb0f961f5c3ea8387028a2b2415c8151038205920d9c40307f60e745358ac712ea23840e0853914fa14747294151803a01641e683fb080a1a1454e8a91152a26d44f785ff0cd21264213873d1d7d051601780cb0fae0e1c3e583f3021a49fc02d840307f6009c1ce814512da298c4ea80671c9206f40d9893d02a226420a2c0cb070e0fcc086927f028a566c4ba416580b604344b280cb005e1f5c3e5840307f6009c1ce81c5037624bc4a7815191c214e4a708150828b070472480672b362772065c0cb02be051410d81650f561e9454a416591962a420a2c0cb0536000401781450dfa2c040af8a9d158e1ef44958ace828b032c14d800102be016c0178a6314d61eac3de8a7514de050e3798b0081970fcc086927f00b600bc00e80270196038453a896506b60eeca51814304664d2407284850ade2de2070c02f000f0e7c00340cb82be05943d2802f019603843ba40cb80b600bc28080ca81c30a6c000805b005e10141f983a100460fec0708501028a4812070c29b00020fcc086927f00b600bc201802703f629bc4b292df08ca038409d848483f71a6c017416580b600bc08cc39f16090436017839f004e046411a829b021a00040fd850708c20594529821f100e545432480e283f707ec017805b003a298c0ae8054821b07ec017805b073e043211ac1fb023200bc02d839f071e04363eb810d14c5087e202840307e60e8401183fb060e0d541ac92052ba907ee12b8545023200bc02d815d03f6087c3ea89be843f29d42a2840307f61a1c29f898d0376148484441fb8f96546a0aec0db02b90776290824282bb1bf403b4119805e075c0ed839f12560864086c6fd0a1211a2065c92b14dd01de1cf850908dd016e00e805b005e01dca53805480ef00bc02d92d308b2009c070806b821a000a02dc459004e057407281190b4a0fcc93f805b005e00744ba806b1522070427581dd1c3e3fc403b8fa11a12342c04a89010702032c776415d8232016c01781dd003a057402a41dd8faa2a4424f8ac082bb075c1958687071a0d6c536835b06ae0c0c1fd801d0112046402d83a1073a27dc4cb8733158e2a440dd85db0556433442d411988b200bc20180270fae04640ed850708c20594529816d2782057208cc459005e009c08c92d30466038418280028233116400e802701ca015401787d70656077408c41d1941e07ec4ee405b805e24ac02d4165805e1f5c0ed850708c2294c0b840c7846a22ba02dc165005e074402d85dd056a0004063821f0472284418a82b5053a08d6428883704690a7637882d6847300bc0e88459003a08cc182800300a908ce96987d7004e201c93381dd01c1087e01781d10fae057c3d287d7043e0d6ca60823912f5031e3eb815f074207dc4b78233018e1bec2db8b010c9e27ac0fd8a9e846707dc1d08a1103fe07ec55489df0df619ba02dc165056a00bc0e887d70002057c203805b03ee25bc11986fb018e28440ff8aa8818f07dc4b787d702be1e9406394c1053a07fc2488a7a853b124450240c7818e27aa119c1f707422c042da89eb03fe167c558405b805e059415a81d10fae0004203812302be08cc02d412387420e7c1a582a50e2a0d3437d929e80b700bc3eb87b3080e00040af83f321d610e45808acf05de0d34578866522c623e476b802f16020bbc6f487d700b600741fd88c3007e4804447829d1592499c09142338bfe1e9487584391602087e25289490922558454241d182ca0ad4017800104360bc42ff83230dc60c5c1948871005e059415a800104360bc418b81d1069a0ca437183a103ee25bca1f82b501822a840ff8a0c83a30bc424f816505e21b8c01782b50002) (q (ReplayFast.packedGroup 6 0x1e6c0528903121a4bb495983770e2a1bfc1d0839f05961b6c39f81e10e5a0e740df81c3037202f4a5389490dc21dfc1e08932817b1cb44bf892f129e1b8419380f5249a255a052c02f0e2a1bfc1d0839f05961b6c3b18027063e1e6c00e8d390e3a1b8c56f837514cd025e0338027063e008c01787c90f362af415b834901d2283404b837710da241c38e86e3000e29a2039c067004e0c7c011802f0f921e6c1a68abd056e0d240748a0d0dfe01cc48692b306ee025e0df81c312e2529c4a040738f360e8469c871d15421b8c2d88a690ed61a6a033c023005e1f242ee85ff069a26f2013c05b0f3600bc0118a430f92293c01387d3148e01cc1d0839f012e1b6c3b189f300cd025e3cd805b004600bc3e98a4714861bfc50086fb14760c642f886dd01da0de44d4407385960b345008a170dca01cc4918907135a26a2039c735069e0e841ce86e10efe06cc4f4402780b6008c01787c9149e290c20283fb0e2a31cc51e86651b6a009c6f0805b005e116c033c69b1461009e02d8023005e1c5c51987d3148e14040e94023805e019c039815f0ec61da4011805b004e28dc1d0839f14864c1422086db1b46000414d8283000a01bc67980970a5501ce011802700b6290c0a186a30889008e033805b005e10141f983a100460fec318876b02be032c1699204804f009c039836d0002050a039c073004e050c033802f0a12100c000852b296a13a40064073804e1e6c02d802f014a01cc2958f1d038901ce017806708060fcc28686fd00b6009c3cd801d16020b8c1f78054804f019c02d802f07420e7c0af87690ec601cc36d80270a120294699914508d902960df81c712d901ce033802f0ed60dfc141402782be009c3888717021a04744df4027804e01cc38b871111e501ce013805b026200bc03387630ed2100c1d0839f0db60004295829b296a086a013c07300ce00bc3b4839f004e142432b4073805e019c3b1876907420e7c16586db0e2e0bec3888a710306100c1f994a72585019e01783f300e649fc03382cb0dfe529c58080e280cf00bc039805b014a019c527871300ee02f409d9231038a057c31f878705fe3584085822c8277016c052802f07e601cc93f8067149e01dc52387390275051602d80ec817b0e7c1ce848300b602941f98073005e49fc0338a4f0e72051405e8a36828b016c0528a01005e0fcc039807100ce293c03b8a4706321ce440f8a3b146e18c45218441038a057c2f88d39043e242c17e88f10f32197c35740778e721bcc9b6406780b6029451b802f08060fec3bd8145037a057c3b3820f0a72019c03b41458ef6016c0528a3707e601cc93f840307f6083c29c8067017a1afc03bc05b146e00bc1f9807324fe290c220814500ee057494181312155051602d8145146d02f6017805b10260512052c0a5017a281a09dc8130275045618988e305ae0a6c20540bd8376057c08a8313005e2a4415b8167143a0d0c03c800d0d3a30f454a86f30f8e1ddc05e8a9c82cf06ec0af8115005e016c39f816726b906ee01780730f361dd40a18a9124620adc6b040a5805e02943cd87af0f821f0c563867d1581029601783f300e649fc0af8115014a1ce43e38813001a110456081fb0431059e02d836122b905460a88a0e81c7083c34d8166814b095c0af8115014a038a08ac63105a6087a052c02f00e6071c03283a1073a1cb439f81e1014a0c4c08a820b144a28ac1bb886925da1b843bf89e70cbe19949088a22814b071c5078a15056e110409689251016029208ac1c706260dcc006886908824bb45638acd041e147453e40e3838e00bc1f9807324fe016c00e83fb0eee1bcc0718a11022a289c19e888901120b9c0ab833e822b0c4c56794ab10d24bb456689930a2e07540dd899881c700bc37983f300e607ec93f40bd8e5a0452039c1c10536016c01780010286057c10f807326ba1cb439f80bd03ba28dc5488a9d132207840dc80e283bb100c03980bd07f614fc0068441132e077456341459466123451840bd805e070414d80010286057c02d821f074201cc9ae873f0e5a1f84379839d017a08cc5218a4f142e11041a782350bba222c4218d2313d2197c0a24235949e290c1d0834d0b6228f46948a3a84670704039829b0002050c0af805b043e00bc9ae872d0e7e02f4119820f0d36286c2468a1884670704039829b0002050c0af805b043e00bc9ae872d0e7e02f40e3800d05d611044348ac725da153c5664151942a04b61d0839d0dc21dfc4f2865f0cca484450640bd853600040a1815f00b61f84982821f146e2a4454e81e1017a038e00680e305d50456471800d01c701e4434868d2b0102f602d829b000200741fd81b102620cbc07a931716f101ce0e0829b0002050c0af805b005e1f1c58086fb0dfe08cc0398a951522281c5448885121a4acc4718a1d11120b0a039c02f03820a6c000814302be087c39c89b3017a01cc0a840bd805e070414d800116021bfc0a1815f043e1ce44d9840307f6009c05e81150a7604b40b8956101c504b620183fb0a76016cab081e4822b02f40e0829b0002050c0af802f00b64c1410f8739136604540f2811128462afa08ac02f0536000458086ff00b6100c01381712baa038ca98811506c2500c96340bd87f60074044805b03c62de2039c02f03820a6c0008b010dfe050c0af821f0e72) (ReplayFast.packedGroup 6 0x3c6076841300e2092c078810d21022b644228621112a12fc843410d95b2496c3108397202255a408a83cf0219045684b88592131043656c925b113e1a6413a81c90e1a11242218d3b0a9234fa078c41324fe04fc84f90bb079e00dc0789011021712fc07540f1a4fe04fcab484e7218616047d440eda4fa416a075c45b0ab65342074c69f2139038e44c883d15b1031e0038627082634bc21a805f0ff6031c1fe85c5047e50346b186b881c3189c21a84f918e6171406340bd817a2062065c4c927e9031e0038627086a018420786d3245902f621a86270ffe0a2c1318685057a1ce43e592b6815318740f5925f10f621cc92d8857024a1f92052d137000a3cd204bc097226a117c7e3409788b611747e0409387b6110a048c40f0c8901ce03980910142024c84a80051e15024603990750a5241c2039c091013e0274798869f226501a67278e4b1c8e026c34f8df480cf001c112822b0055016e00383652be500b6016814700d100be1cb84b9270900a604a8f2e804f01349ec842f04e217541e5402385f24dfa00ec4b91791001e02d8027148600bc00e8023004e2b04014800702be016c3d48ac7160203b400040298bba1b140914027804600742ee800702be00bc35480010245008e00e85dd000e265200ec027000e008c02d802f012e00745008a3b005203ac96f8a31126e03b403389a88053016c00e8029000e057c0118a97148e01cc09e8a30803b00a4003815f0f7e00bc0118027012e029491082b700022c043798999155228441fd801d0112016c1d0839d087227140ff90eb0c22484c4fc82c300f63c5a052c2b7000e057c3d6802300b600bc54b8ab1142a03ac96f8a751292019c4e440978052001c0af802300b600bc00e86fb028a00045808a9725be0152014c05b1486008c003815f00522b043d48ac700e629ac4dd80a880e703840114029804e283c003802300b600bc07592df14d6250c0148aa501da2704033c1ff018d00a6017802325be250c00380eb14d61bcc3888027141e016c1d0839f01da270400080c70db607dc0e8864f17ad009e003815f0046016c01782cb0dfe2c040138a43158e1ea46e08ac0804f00bc37f82cb1602001c0af802300b6370454b4007805e008c3e9802914ca05140138067063e1e6c003834906e221a4976886d120e009c1a48067063e00a401780230f361c7435b86e30efe199408c400780e6009c033831f004600bc3e4879b158e0adc04b8007121a4acc1bb81bf038625fca538948800f019c0148023005e1f2456385e5004e0c7c3cd871d0dc6001c53a4097805e009c01187c9068a078444489fc80e7019c0148027004600bc3e4879b00e62b1c50a85e5056e40bc48692b311c628ac0748347133e0cf4413897e80e70514013834900e6025c013834900ce0c7c014802f0f360e740528a25017a0ddc436890705da40ba05ec1bf037225d419e8996814b019c0138349063e00a43cd85e51879025e0138067063e00a4011802f0f921e6c50789ff0bca025c0a886b70e3a24349598377037e06e44ac833d130d025e18f8923124e241c959871d06ee1b8c0df81c31406256451c893480e7009c1a48067005216ec011802f0fa61e6c39a8097141e01cc0964097863e0e844718c3d10da177416c884f0df616d40fb887e80e70c7c078892680cf00a40138023005e1f243e9879b15822b3c15b86650692019c5088073144e1cd4ac188e280e7009c011802f0fa6019c50883130f922b3c1a480291582199415b85bb0f360e841cf82cd0e7e22244fc822100e61b6c37d82d915521d7c47388d3256621241bb80990501019e011802f0f921f4c56780291582199401382b70f360e841cf82cb0dfe019c513873f0db601ce183833a80cf0d2439a877f124e4acc1b8831d128a529c1ef4029804e008c01787c90fa61e6c1d0839d00522b045678ab9056e0d24039872d0e7e289c4e2831b00ce0dc2039c023005e1f4c0148ab90e2a0e841cf807314220b2c37f86da80e7008c01787d300522ae438a802715820adc3e48acf0f360e841cf8073144e0b3436d88890052008c01787d30df62aa40138ac1056e1f24567805b080a0fec34289f90cd210e416189c503fe437a039c34907420e74471873500cf21a4976958b0efe0f044fc4029804e008c01787c90f360e841ce8067156a2b1c1a683490bba01cc50786e5205e240c482890d25da2134959809700520b3417f8a250bb61cd44db4029805e283c38a80270f360e841cf863f0db61bec552920b13ba0454512820b111200a204bc027005e1e6c02d873f144a03b44714073805e008c3e4834d0bba009c56383490e2a0c7c3cd805b07420e7c1ce82cb0dfe1b6c396876300e6240c48692ed25661dfc1b8865f242208b2039c71d0dc62b7c5354067804e008c01787c90f36019c0398097014a02f40658a15134a0d240718a0b14121de448181bf03724bb44ac898702a20cf439a89fe81c700741ba40cb8e2a02f4013831f005e1e6c1d0839f0dca40bc48692b311c6032c37d80010c7e1b6c2db873f03ee21c44d340cb8f3602940658201155d032e05e80270f3640bc48692b311c61b9418f802f005222244d38379144100a601482150e2a00bc02d82c31ac204ca05ec2b7004d029602d80ed004600bc3e480270e2a1bfc1d0839f05961b6c39f81e1063e))))) (q (q (q (ReplayFast.packedGroup 6 0x12ec11c845906be05cc1c0858d05860e9413891508253397c1d780d3079e18c4412803b072e00dc1aa835903d63a349c4887324821f94a6b80a708e617f4094824286b300dc1e7803b072e387c0f5845b074e21cc92087e529ae17f405384731c4204a621884d5031604a21aac7f9081e056426782ab2a6a00640128cbf27a20d74a034017801a005c090c0951d0d005e00683af046e026406980950c62209403a86270ff20d5408893d50032005c02183591c62025472f83af0132034c9ea8111079e025401d8423006e3a3425f8121086231cc1e182c304e2116c07583a7027e21cc0ef922f252904861e7812104850d66313840f02c606cc9d881af0702077a1aac00d079e02541ac816f090a11ac1b08e31012a00ec1cb80ab06da0d54733436d88c603c42208b5c86ab00d41aa43619c26387c707803702150d6611b83af001a026406983cf012a18c44128627081e0a1c1b0836d06b20484734436d9c7612bc41543618ff210c40d98c73002e00849e88055021e21dc1aed42927cd0d66055803500760e5c1aac1eb0fca21cc4154287812a385a11bc4d9001908c605981550222463c3fc828682b748fc02e87f92a4e043c08b88772852056a070c237046102f607080bc869f10c426a93a7284643720dec1bd11f905fe3de8b4e821b01bc086417b82f605fa1a6d41b01dd08e605981552761080611c82008177104c05d81c886973bac08a8e1c83e353640f8434789b6162422a802a83e31d4426d86c30b69074603180b30055039e1a3937881af1ff479f404983e201840248dd7042a074406a80d701cd04be10a8bd1066502ee21a80610082531c99b927f051a04bc0b5943d031a1624015845501750d2670a8e190ffa384a1a3c303255628fa1a2d139000a3cda1a1d2bd05890cfe08894cc867b098c15095a305f6510a19dc0150f060f3c7ac432988ce5192191c6ad1c190c7e22d85910749032e4238387260a032c43384bd031e1c84a14949b0b96487218ec2630c4e0a8435e86c718e646243b992ba8457103c115431ba0961d9c10543199c1a338c8154315875e0c5218bc5671d950c561eb8086847f18ac11f4313891e3882183c6212bfd0bc601a8e2080cf019c36a42ef88ba191a176cdfd287a3a7a175c0151c150b9e86c94b31e450b8e00a8f4c85b322340af42d786ce33f216ac16308ae244a166c45b1e650b2e134888c856f3d6ca1e91c08567112c24184cb0a150ab6318882501dd0aae26789288553055c96042a58f1e1a1212bc25707490a762de81428517455c93e90d6850712fc45180788503158c069427b882611ea13cc0151dc509aeadd8cae84af4bdc12b40e781ce180a12bc61d09c6228a11cc431047108fe2698182847b0d9c9d3423b843e2d2a042c01b00860214108423989a618bc0c1423583de2f62119caaf096906961868307034a4cc2077c4350c4e038463980ee845b15ac2ab8ed28457189c9fc40c78c4e031c21a8c72844b3cf4415421f996e00420e9c05f023610cc9c7804126ee0a4c17b822303a6015210dd33726ee163c6bb81a884330bdc0ea420f8b920042105c431037608062188c73249e060a0ffc3dd27dd07ee018813083c3041c18541438076050a003c00712c5077600384c481ff001c07f41d5800e57ca0e9c0070aa5040e003810283a3001c97741c9800e34ba0e3c0072495071600387fa8387001ca2a41c1800e57720dfc007285506f6003931c8377001c39d41b3800e52820c1c0070819059e003921e8057001c01540ed8c3a584c9a980ec82bb1e1c2bb415b90224f9a0a8c2990612000ca994145982e42f20a1c27f0c42108209ed49129c101ae13185ab0ffe575c03594088277005413185ab24de0afc528923481df001c2078d2f07fa09a4a4840d381a62ec407741338142048e09190768263116c69083d881df034c077412d9c960284838412580a6391c04d8df48247141472340ef88e23922069c0d3210503b634e9224815300dc05440d3a102048c07480d3082223e4077812481a7049409180e9246204b409888f9258209841f883f507ee056c84085e7079a04fc1cb86611a66421c7cd80ed0c3a118c01a887b10e621e493c930b24824a3444d851505aa16ec2c6853d211e034c449943b02bd04c68408125024603a4077c3cf00760e5c14d8d311a5a172401b81eb25e61664b0a825509e23064439827904f6494c92087e5062a535c0779400825b049409180e900760e5c20e901121020f3c09692c104c2151c2c69087097e187422d8864825b0e5c1e785c9006e095405441258b7e048a069c6830cfe0b1451f828528460e0c06988d481d303a4783412381d206d2069c0d32811047634a86590ed6057a08cc3d5024103c61e7862281db42049c48f9a81d3005407480f101da04360039487086a163c02087e900be1fec0d480f700a903c6074866101e2424c34f85a30826045408640f181d203c40768115800e1fa42098d2f025e49fa078c0f10b464202078d011210e12fc078410d886a163c045807124fe09ac0b5862718e623f2078d08120b61a7c1e78037082649fc09f80ea81d303a431880ed800a4202074c0e92b5e420c008841300e2017c07680f1211e188434c8ad9107e496c4229279113e420400383cf006e22541d38443096e11642a2850b0c961dac2068433086d) (q (ReplayFast.packedGroup 6 0x381c6fb8dfd07ba589493c889b015a24643188825009e02fc0af86cb1c09045615a80ad022a0b2c5f6894d012a0f6ca7888eb083a026c72e815f006e55540ff4115856a18c441280ad009e2fb420e809502420454748404f885a011c31381c5003e00840aa810f031e013a0aad3d118e65824a148ca2822b0ad45f683db015a4f5c48c80bf022a0c447344115806e07fc93c889b02be1a9cae340bf845615cc3b58387017e1f8c17c86f50e5102fe11585730ed60e1c14387e3035e1bd45e586ba815b045415a8239012a055405f83232c0e2fb405694ef00620f740c4832a817f3d14056803104d60f7405f832b82163bda11cc2b5022a055404a823908e10c8e0508f32847309ac11c8f4484d70f6c2134239808e08e41ee96072b623b9a0aacd59022b055415a8bed085a09ac4a68e5f022a37ea135c627129a09ac12187870cfe16ec72f83db006e13647038df90b2a08bc355860484d70c8c1358df6864710641ed803709b2381c6fc8e030d5604c208ac3db29e21074b12809b24f239ec0af889b02290b9e04d8e0484d7026c72e41559d0e0ad40aa841d1bf50556135804702aa4f541ed848506c200d4746810b1c6105565f683db04862f4c7488e8d1cbe05540af426b97da011c135824b23120b9a188d0eb1ce2384c3538cb884d709ac173ce911d1a397c0af918302ab1a9c0aa426b8f360b9c7468e31230609ac9ea8e1685cf08e47488e8d1cbe385ca8391830b2a58942a484b908b600dc65c8dbf24a621e407585ff1156333a11cc11127a208e215ac00d002e3a2400b82b4814f029c6dd42b5812a3d02156d2ab0d0100a60149365227900a60148dff013639da014c0a100510aae20c841d1ec5029e665809519e1005e1d7801728de029a07bc0f72811073604295a2814f029c0da80a703990a1e144837d0585029e053800c835715c40d540a78c4e18c441280a704b310d4120cc732055087698086ca814f029c10e8470837b058c08884cf0166273460e9408814f0904053927d03790906008821d814e005c1d78203867e0cf20dec09b1bf506ae2188627102e1e1c35c822918f60a420a3c463006a534205fc2530311029e05380bf082601bc94180ba817f003405f80170022028472f80a1062a3a1c06bc7fd1d2102fe00a80a6815b052c77d40a7802e029c08880ac814f029c00b80d7246202fc006833b1bf63c641eb83af1e7e3b9c12995b11e8a080c00c95a2817f48c400b80bf06760f5c6fd80f3828e03cc78c4147828e3b9a079c25303123cfa05fce011dfe3d4c7b88f1f04a606aa053c03b0846005c06b9231072e06f4053800d012a0c5474895071cbe385c74380330b2a07fc079887324f23a343f2889b022a02fc0af925303db0e1c9cc40f383fe21f40798202814f00ec211801724620e5c0068095062a3a44a838e5f1c2e3a1c01981ed10e621e493c87e524c6226c05382031d1a04540af8bd308c625741214203881e056415541bd8076005c06b9231072e003404a82871d22541c72f8e871c6200cc055880503d906ae1e981898b2a0d4206bc017046e00341ea80111e92035c78c41158ac21a9c22140c381860032079c0a703d61fba061c471117a37ea04bc65103764ada03fc655292240e200bc07f0b561c1c989801704c6087493782bf051201aa00bc07f0b564c4c383927d03ee005c2ee83af0186062421a808b2836010493a80550112223c227839106220cbc195832708d616140b884fb012e2d7c5998b4916ba2bec37287bf10e1030e03f80170e0e16ac989902b24fa37ec04ec471001901fe03f9231176201fc14d8001002a005c79f815b079a005491885dd007e37ea03fc07f013a045461a81b4813b01fc03183af0c4e030c21a8d6d2ad2022c0208c73111e04a4079809d01a6028c04f8e751cf6385473e83cf1fc5027603f80630186022c313843518e6010444780f3025255a46b6809d20ea43548998e79228e3f148a48253269e4994a2f409d80fe018c061808b0c4e10d46398041111e03cc6b6809d035503ce02081bc813b01fc06181292ad235b400b809d1c9e3ae4289834a813b55a404e824f215642a40798f9e8253103c26781c8818701fc00b83af129a0624061812904b237e478b8f3304823b9408887490976080c79a4241879e090212cc129002e08c2094c94d01860ebc00b818900fe380478f8f311eda09647af95b11dd604443a484bb04063dba061c3af002e06244a68ce5018601fc0318159038a0eb47af800d025211c46fc4129814204a46fb8e051c1a243c01b8cb9113237c479e8ddb231d06ae84a809d1d3501fe03f83af001a034c0c6c0a3002106262c5938b02df028c069412981420c8a03fc00d002e01fc209928300de02ec79f841300de4a0c1e781291e89055601b813082533bec4598ee680ff003400b807f279e055203fc18902de121403f84c104d204a203fc189090a05bc0068017075e0f3c0aa8435287a4ce4134818d091204a423581ab00fe0d84231836d16ae11dc71d407f81424214129807f05cd08c60508dfa8313003400b82ad02ab11c46fd412988d62c5457a8b0f056a025a06ec111231e055425d818901b9005e00b85ab0e0e4c4c11b8263043a49bc15f835700d5005e11b9231001a02547438017046e003404c8095079e0ebc069803b084604a4088918f0462) (ReplayFast.packedGroup 6 0x4d619380548057114c01541338d1e04cc64687bf186504ce3dc87b70f6230c2092c3e1024904b638b95a4824b0f6c8b7410d813608c2085c2cf205503860708053824a014c05181f48117022c9b140fb87b644e207ac36706c61a12031c00d009e0c7403140c580420842059c7870ae21f82058c8d91936321c3d48c2e80ff0a249d387892569018e03195450536000402782630b9e10b431393bb02da02e494380b100fe16bc062804708d603eca1b8211133a0ce432092bd00ae0af407a820103860fd42298d57016503ee216862718e60094010820107ea19346e5907c818b013c03f85af0162018c21680b904c603ec9dd816d018a15f42bb8b11166a2f2c5b88b6f058a545457e879b0f2503ee19c86410afa04d207ac92d12ee25cc4a5895112b617fc0db908a818b15f4235857716b22b4c59a80c51fa6116c7ec407f816201fa059c42d0cfe0ef42a1407f80fe013a058c063009e10b4aa280b9250e05b49dd862718e60a6c0008263025a02c409980f5008e1b5c27f810b016650a401093e281eb013c131829b000210b43138c73017202c44ce8a9327ca0c24240836f01ea03ec0868277038631644bb8967093624b2099c1a7026502c600c80250162084416e830f28524f8a099c29b00021b5c085857d0aee25aa096c04f085a02e4031816d0c4e31cc14d800104c613d4aeb83f927ca5074553810b0cee0c3a085caa7016502e6096804e81670c3c23f882c80c710b43138c730536000402782630b9e05140e380630e922f4c03f85af0c9a02cc0c480b906724af43c680e5845e057a059c18b09aa10b463981372316508c13281db058901fe11581ac80c7013c0a2842d0c4e31cc031817109aa0a6c000813d05a21e3436c868504c60b14190891e80c7013c0a2819900c610b43138c73053600040598aa700fe04cc027829b000210b43138c7300c605140cc80b3154e01fc2e7826309aa0394108801b040e052a072c0b302160b4456f80e480ff02cc13195d700fd0666144819f069d01fe0cc807e828b013c18e8144845f30fc2e18c3909461ec4620412d84c604b2115c2632bb219520d6c263042d0626131960e828b013c0a28171031206b409ec263283a04f20d6c2630b5e0d0a09ec13d0ca906260a281712a8a10b43138c730536000402782630b9e54cc108812d042e00942d79417026e0bd4a4d81ad08d603d42bb872911e50516031842d0c4e31cc14d8001009e098c0598aa7025a051416e8188828b10b40278263025a011c0e8806301662a9c3138c73053600040a5804f0b9e0a6c000842d0c4e31cc13182170b5e505c0a28047040f036c02a414baa3a54c49a841458166081c072413582e21614235857716b22dc42528ad2826733dc0e1412d85124e9c1ad82c0821b10b43138c73021a0a2411e410da9364f949fe410b8166018c16f82dd282e2734a7093e503861952077cf9d028903a6313891126f9035e0509140817711cc293404f801a013c00a843500ea005c318882501ae03bc209810d24fe531c2c780bb02c20a3409980e90146434a077c04f025a042c318882500c2573c0208015086a03ba085c0d7009e005c085827d026a02847338e2d2bd2010421a943d267239a40b9854910424f547094135814235b4af4412d802e013c06b810b0142398a085c631104a00548698e5d17da43ac09690d107ba042c00a8d4b008210d403080ef81de4ce2085c01521a200c480c90d70296042a096c0151ada461206bc631104a013c21a80d708260434a63858f01760a349418115025a04ceae788fc825b01d405180e881f3028c08a408989be0222077c0cd077e03e206bc0d7009e028408a40d781de013c7438bed022a0f6c06b4115802a004207cc40f0c4e4cac9028269294903be00b804f01de04b406940ef822a013c00a801701f203bc0508435267205cca1e8015227e40a4a0293cf1f8503be00b804f022a04cca1e8631104a00547568e771c6a04d407793cf1d56386c0f8c3db0c6504d67578e4d0ff904ce00a8e99014244c208ac04f2ad207c408a804f025218c441281330456028c5f68d6d002a04d2115c03703fe21e493180a3002a08ac04f8e7a8457027c1ee95cf0082005421a8e7d28be0d24045888f11f904ce08a8133009d07c608a804f002a028c04f8e748267005c096c0a3002a027c73b4115809e04a46b68015025a034c5f6801503e20f74099811483e339540508134822b1ff472340e181c24e2c2c5404f809e045491881b4831f027c7834189abf60c3a0aace692c4a3b32090c587079504560278b7881f3094c1268e7681e70e3c2bd823a817f005c01440ad87c24d1c8d740598132034a027c04f082649fc09f928300de30d4918805f0c4e18c40568bed27b612dc02c800d017e43ac47590e107ba03cc145809b1e4103ce2ad845b028e131c20e8ee2817f02fc00880f307b6026c3fe8f7681e700dc075c3db01d502fe008809b1e7d016631393db17da10b402380bf09a215c43c381ab00b21ae40e580f90a8102fe31393db085a07c43298761068e136c2288050815b00340279231002e004404d8f40809f00340278471009e045415a80ad12322fb49eb80bf04d63d6205fc3e101e5013e08a80ad056a2fb47038df71bfa0f742ca962510f61fb402782cb1bf23834475822f27c1013e15a8bed022a))) (q (ReplayFast.packedGroup 6 0x164c01480bd00fa0e3c3138049086a31cc05c95292ad205b409e407d805250f40244077886a0a3c1524049800600a400f8631002e164c313843518e6013c05e862d0b560124366807700fa1d9c3b087d70faa1b6c045838926aa0c9410b86510392113422888f280fb000c027801f0c62005c2c98029017a16ac03b8627086a01243668c730172022c1c4878b065a507c2bb807d01d1022e3138077003e18c400b8593005210d4045804880ef000c0148049009e007c31880170b2602f406b4049800600a400f8631002e164c313843518e602e402785ab017e0104024807700fb19ec93a4049800600a400f8631002e164c313843518e602e403e80630aee1ae402487e080fb02fc0018029003e18c400b85930c4e10d463980b9009e02f422380612a5216ac03180ef034e15e40e393a7051e03d410f8bef0ca2025c0dd821500fa052c0b8858501e502fe0278003005210d4313801f0c62005c2c98c730172111c05f8911021604dc39080f7061d02fe02780030c4e00a421a8c73088e007c31880170b2616ac05f804100aa03dc16b9275061e0cbc33d40bf81ca00a400184350d72012630693748053007c00b80490c4e000c027840f024e54a401440498006013ca948017003e012401440b9818e0d3205ac55f05dd02c61ea8920815b0f6c0fd40a787b604c203fd27102fd01ae12a80ec80cf10ac1b74063838240aa02bc417055501463cd8b808093012402780030b56098c40c87ff26d601fc001804f0ffe16ac989881925a618c400b801f0b2601aa024c003009e54a405f40079d12109c8b34003809e49f400f801700ae013c93e804f04c6007c00180070c4e067c3e5804926d619fc5e882128093001c0cf8017003e000c3e5862711ca10d405380070c62005c00f859300061f2c31388e50802013c1c1837d04c61d8433a806310221a040338bd1016a50da003c04f24fa007c31880170b26012402780c5000d012600180b1081e001c203804f00920714010805109ea0332028c1c50c62005c00f85930006013c32783e5015a02e44e7805101e9012600b801f0162103c027804909ea00a2024c01f000602c43b28007033606240248aef25560a443404049803e013c10180488163013c3188017003e164c00380b1018b031406bc4350c4e31cc815838e818b098ca5940b1802e007c01480b10862001c00f804f0c4e098c3668c73063a018c933868317a2084205cc6270b4e16bc326820114b64b444d540b1802e007c0148007009e189c131831d00924dac10b86cd24cd01260278263000e005c00f80030312528c933821117a21a040538062800f013c93e8049002e007c0278007038a0184062933507ca02b45168a5b0f7e295a003c04901ce005c00f8003009e02c405c8061000e035c2188333025e2f4404b82128173005c00f80b10051001e47b86f3042e1dcc32880068163039c00b801f009e098c00a8213042e2f4447b8333015a0142024c0e7002e007c001804f0c4e06b40d581af00c210d463981b702be071c36c93a70cfe175c14786c10d9e01243b9812903ba05a4058815d1f1e02e20e3d4a306ce0d949f941b7886a0184027800311ee2b543798217283e0be432881bb0ee604a404441af8c4e013c07380bf035b104c13341ab8c62005c00f85930c4e096405fc0bf033f49bc02740e78c4e18c400b801f0b26000c326804f0b4e16bc073820100c206ac0d6802881cf013c00f8017000606b4326819f0c4e10d40e480e711c906b6a16800281af473c06b8eae8357189c02f84130401069e06990a2833f49f4014418986060d6c1ab82ac81171b346398385011503de020888f05f20c3407b4003809e49f4001410b886a189c1204003803e51bc00140f58022093c7444003800602fe00f80be818b475475a80951ed502b60569347235902e675685551d51015e00684711d11000e00f804f0c4e098c95d865518e6169c16280630d062f442eb874704220c241f2800300ad018e0278263003e0732028ceaf007e46ba00fcbed0c620b4c03180b9038a013c062876b266a10b448c87650eda007c03084c9008e04b42e786db08fa515c280853b00a2221c08540518c4e10b405c8047025a018c06287650eda013c2e786db08fa132407a8051280d031603180b9038a0184207804f2a16017c0708063081e013ca8580b9038a0184023930327a203140d581cb10cd0316423856f081e013ca8581c5266a0e2c522815e8173018c48c86310172031418082fd05fe209400081c109c2371c68f8cf3041a06bc1488982821728d40af40c58216017c062410b80c6103c313842d008e04b402785cf240a4f6c26684cb0cea013c31384ab018b042c05cc42d008e04b40278063081e173c31382630a460a84a8580c50172223490294a30af61c8c52682d8819b19cc1c7884707150316207842d0c4e098c27a8c730d9a22342d7838d0b9e0bcc19293c3018a03320bfc8f7042d03be077817f031215948554199821e000ca99887681eb03d43c7854281df03bc20a90b2831315642a590a882ff15ac60b8555216905760ae817f170e1f045a6417f8f8605fa0aecb7116de1efc5a541458412155c80a4063809e49f40314125824a003209ed3bb11a104de3f1815d0fb9035606a960e80c7018c085c42d008e04b4006801101860284051810b1c91) (q (ReplayFast.packedGroup 6 0x27400680630092442c06b80fb05ce0f6c2a780f311323cf441594f502071dac2b981631bc60ed491440f388861a6407940fb813a00341738063013a003402480f481ef03cc34c8cb929e903d61ed80f31aea1a64a398d37112d03ce04d8e0a81df0e5c25c824729ce220445d83b30cca149a076c04107c6573c0c840e78d321aac8e340e5872e2f2206bc9cb1d8103167e0809109fa409a017c0c5007600ba048c3e101f501a625c80ae80c7004406b809100c6054c8db806f2a99018e04880d7001a018c03786610146026ca4380d31e1210bc01f821a80c7003404880d70486028c050894d00d23a9c05088df1d320f5466380631d4a186c1cb85730d4a106407288a51c6503960ac84cf030e3524ae68d2707e222248d540918122003400280d701ce0392048c551001a024406b8005014601bc7834091801a0014048805281d34c040494091801a035c121815f0d4a15cc2a780908107153c04140e780de04e2021c573228a010c9ea40e58146146a06bc0d700f1038e35583dd188d035e06b916b01ae003435282430a92038c051809b1e124dd42bb83cd151e02ea071c00d0136090c25c80d70d4a106479f88df26ea0f348b0889911460e5c8b340d781ae00142ae40d7801a090c35282da819b0f8c49f953d0b0e040a063c3d117c100be31a802e818b00ec20f83d11a0600bca1881a0817f187401740bd809a10bc74b8d6f27522a9a05dc61d048d02e618a83e11d5d0246128826d17ed010e022804326410236801863510c9020e1ed8c46807f10d43f4858f290e03dc0d440238046027c04a80151e29008e72c809905d5007e121800d003e028c011841300be007c3568555003a1e6c00180d3007e1df4041842f02261d043c887430305020e00e801f053606d201fc01d0006423a018c09b1e29008e00f801d0006028c35684190aaa034c0118b13014200fc72c40238536014a00fc011002a48c4011801f003a1e6c001873d0efa39242bd803080ef37ec0c08e5e806315543cd803080cb37f404c8e4a8063322c05f879706ce06e45d24023803a007c00181150d2a008c1638f3a80471a54918873c803f0074001801f0062019400a8023013e10642aa80d3007f024c217804d0efa10642aa803e80cb007c00e8015013e41c201fc897010605d444882710b764fb4a7483ca8063007c00e80030d2a02e200fc091003a007c01f808d013e019402980310efa103c2aa879b012a02ec13180771e0502ee00183370225023600e809f17b9007e032801d00a6007c34a801d00060232048c555003a1e6c001857901221df434a8c8b017e1e5c963879125ae5644182830306820d9c61386d10d9e32246098ba5059202ec9f680d30916176c1b5817902ee31c464195930e1e08843f340bb8aaa1a543be8c8b06ce2e943a1806521ba05ec0c74091803a000c04880b9802a008a048c01d007f000c04f95de8047027c83f401f8d4e10fc01f401d84860034011801f003a1a543be83db121e227c4748425060d020e217804d0d2a1554212877d113e225c0ba88e9112216ec3e283cb07da02ea011c023003e01bc0508e868047007434a85550efa1e6c0018575017e322c1b492d7298604ca00ec00d003e0074001808322e6024403786ad01424f3c0114091806e1ab420c8003014e465a041c0a121de49f474a407d806e029c76440239972389a00fc115003b0034121807d00de008c20c8631104a007c05c809b1e7e0e5478c801d1e89008e03e806f00fa008c0018f4d0aaa026c209913b22b23cec61a92832066020c7e7407d8046000c03e80910172028404d80bd1bf902fe6459281185d02f61ed80e32b9102e601180108123008c3188825003e024478b80a11bed02460118631104a007c04d80951cb901f603e8f3b01170284705407d812a026c7414023a4620034045800300460244743807d19aa3b4405c831280fb000c3cd8e950d2a1df403e8beb230602f465380b9091e37c205ec695006e243c44c883d1e7a0ea40fe8180817304440b1845727aa0b0c0ef822713ad0246045829b0002007c72f408b801a022c6ac85dd230600fa045c00300460a6c000801f0116024405c80bd017e02547bf40bf80620f7485281fe817b02547c040b9812a3c8a048c03100ee0e5487583dd0d96226444b8f3d2a46116405c80950c4256642478ef701223b8a05cc0951e51022e04580951ead022e3cd840f01722b9c34a877d012a022a05cc7410f224b5c5f9408b9eb21e6c38d8c9d15c21cac6e782c28047003414d8001003e000c011910b01163b4474f8e691d861a5404bc037014d022e011879b0006155474a86950efa15d4645807da50256441614023800602540118f571f023dd401886950836029a011c0950536000400f800305c6356401880231e4201de014804f87b600fa014c3dd043a07fa011c0310d2a1064053401fa4fa030c0018263058a0dec00f825d057d007e1bd801787020664a0440038c62189c027801f0006005c2d5862d0b2600a40308435088e31cc024807700fa008c3b3820b0ca222d41879393026a085a011c017003e000c02785ab0c5a18c42c98029009201f404580bd086a1e1c35c8627102e01dc6398097004617bca0f8164812f1e1c223939f116a0c3a045c78700c2189c2b881931212099418d407d8006013c00f8631002e) (ReplayFast.packedGroup 6 0x1a64349907a8203156c2b48e508113425c81a90a0809b3cf41ca85910d3a095a013c68d08364c9c217804d01120404013951711d20f34a404175897202362ad845b072a00dc2cc808d014d05c62b5905281f7188413f80fa82db4fa4439887924f24904946889b093a024a0a4c4c9081e10cc03081830c52573c993804d1ade0ca40a483ca82d3107420c80a482cb123c0af40498092497a0b0c56f1d66032c75a41218ade39bc0658e7081ff013421793270112040409080fe82bb3bb42478f7c82af05642b7818b297e4c0c15781e282a707ac12a818100661faa0a4c4c908fa14c40df876d0a1504f62b688d503e504e609c86931bdd04e600f8ed8826f08b472985551cb504d62a7931882570134217932727b23a5c447819702560862099c4dd0ac621d2098cd77085e0134ae7806105260bdc11483cb255a0752097c6a100c504a6349854d07ae3612093d3592b3e3b62057c01f02bd023e54780ae807b01040ce803d03a208d4047411b8866010403084132466046c9bb927f04f60a4c9ce822302cd020620e80811012110a089c03704b504360378e86821720ac980936e81f71f14a3e890e81e7389c65c8ed081cf32e476640d79da632e4714408b82224d9a028c1f9063d004e00880510006004c00e943d001a035c03782950ade1ab404d808b0ace09d460940d78026003435680d700a20074a1e800301f6104c93e927f25060a54235809b01ce09cc7748f5508ba303a073c6ad08d6026c07980e7091e3bb2073c29501ce118c13a8c0e81e73dec0798ef281f7004c0068051003a50f400180fb0216559447a841b0d5a0e5404d8e030ac20f6c24786211be2135c06e84bf1be5042e07d841b0d5a50f428b80a101360bb407ecdf7012e380a07dd43d0136022a06bc01100a2004c00e943d01ae01bc06140d780a2004c00e943d01ae49f406140d7801a026c0288013003a50f400180d708264a0c7a68f451e823b9c79f83cf2a5d035e006809b0142004c3568051003a50f4001894d020a035c6fb40f5979e2004938950c81e3105c14f40ef883a106470240e5883a37fa028c01100f2003400986ad01ca01bc3cd877501de0144078943d01e903c63cd80f081df039403780130f361dd400686ad0d3e026c07780f597d20a8c1588c1518760d5c54d40f1a62a15d43cd80510eea3222077c7531e890396072801081db105c1e7904525e5039607295651d0d039634f80e3821a0032024c87b2616190a009c15f046e03b402484132506000c009857100de0034a1e8f3f08d600447a280ef0d323d32024c0130ae203b4037800d287a145c072823701c603c48a6804881e311ac79682b71eaa3ba435280f48093004c076823700de03942358011002650f4076857100920394037800d1e8a03bc2ad86a51ece3bc40788f0081c708dc076806f002603942b8800d287a038ca2383cd002211ac07e80fb1eaa03d477440fd8d561a947c240fb88d603bc7bc8f770c0e3bb2071c23701da01bc00980e508d615c4006943d0a2e01241f280fd01c63ce47968345059a1a7462240e388d6038c15b8f511eaa3bf477486a5082e03ea071c0e302160e4c62240e39e92156c071410b8d561a948fb40fd87aa03f2081c3db07c2471a07ecf5107ba3d9207dc55b08ba12fc0a484c681ef4ef4aa740ef872603ba07ac45d01df156c63040ed802650f4061402b878a54fc015404982ae1a4426a818b009217ea072c571250604440b0881d07e20fd499781e726660e14a04409d8ae2062c5ea8159013a03f40f187cb0a810276264818b17aa46ac024c0fd22c9004e03180490026104c61a927d24fe4a0c037800d013a03bc0768011232e1a6407240edab7a03b47e340ef88d603bc00840ed81da3ff2077c0e701de1a64079c55b08ba31840ed81cf18560a541538c0e81df090c8b981f12085039e2148fe10d323f4c04b8fac813b00440318049118e0034009841324fe04fc037928324fa30d40738699013a03b4072c243197245aa04ec699048612e4072809d01de459a04ec4b9072e02745e490e081cb3f540728fac81df00d405340ed9fce3fe47d98f91072a13b2073c24322e6465c8c08fe1013b152425c83cf028d020e2a780ee80270044009809d00c60124318800d104a039c20780831d4e3a9474f85730ed61a642a7894d01da3a6423b82b318e1020e12183950c6220940798e950d320f6c65c9473195638a444b83ad0ae605640418e0f07c656640c28e1a81e718c4412816301e61a641ed947311323cf4081815e81e7337c1d68ede81cf02740318049001a442c31888250026039c7528e9f1d3a153c4a680ed1d3203be23b83d5030a03ba073c09d00c60124006910b01ce3b447618699014e00d404d8e21279e3812073c395013a018c024800d0c62209400980e701e603b41ed8e950d3232e470f8e1b030a091a079c04901ee039e088939d01e9035e01b80a71ae9004e008809d00c6012400680d701ce3a9c74f8ea10a9e0f844a680130ae6139462340139d420f8474f854f1d4a442c74e93cf1932004c25c8e99098e10bc6a4817c81af003404e80630092035c07d824301e63b7c76c801311be3ad2079c573279e03cc34c84e5010503ee88580fb1da23b0c9e7869905e2029a07dd3cf07b6326423580f30d32139462240f39c4e3b5c3558cb881af)))) (q (q (ReplayFast.packedGroup 6 0x7640eb81cb0576099429d845300b500ce14d803280f7005c015807b002a02cc8a6916b013a044c06940858536000400a81a502d6151c06a82c5057e0d5c042805502ce070c06d81ef0295027600a914d013a4b0413091890bce0f342ad80cb0192110a065c68d0d420b148b98db706f60432059c0e1010f23e41f8826125820a6c0008cc50bce0f94023812d00aa4f440ec81d7039602048a182bb06ca099203dc01700f603d400a80cb002a453404e829b0002459c2ad83d5019203c4043868d016645ca064d14d22ce0e5c00a8f3f013a226444b924129ae11cc0649257206d03d603d914d002a0a6c0158f55013200ca03dc01701ea01ea082cf590132426a07ac1250ab603d42e480b722dd03d600a841d1e7d039634e916e813b105c20e8f5080f700ac8b5404988b612b200bc0491d0e0a6c000802b020a10c400b804717da04b4746809d01524f54144837b032a1e3c63e846b07321dd465880f5182230b45cf8c6d18d601ec3d48318813b00ac7438105002e2fb4746826f0f0a30dc2d98775196211e46004017802a039404e81051d0e00ac14d800107b60cc43fc8121016632c465f8893010e005c30e889904964d5a072c41701c9048614d800104de4624162877519620cd41e193d518fa11ac4498c68820b00540828e87072a0f6c04e8e950d1a029c1ec803511320a0c70b87491c6102760158e8c80e3044463d94088073029c01b8e5e805700e40158121013a017c20881b30c32521c9c7807104960534002814117da0ba42fb803502c23b840518ee482c3026404d8f988283034c05180991dca050477c414d831a420204ec09d024300ac01c812100be1044a43938f00e2092c070814d0132054e00a8ee702823bea0a6c1b30c32034c5f6908b0bee00d47cd40e1802a032e0899080805700e401580e1019500c6051803081c3074c0da40cb807200ac070409d8072032c01c809c81c30274065c00501c10276725805380a6028c1a94067860a0c2403385b9048a084a035c3dd013215a46fb85d9012500ae00a80390196011c215812100be521c9c78411229a01c447c802b04960f340358f4d0132423a035c015013a01ac79f409d8d1a509c4e1809d075600d47cb406b8132426c035905c80cb005403240cb819612c4090c0390091032e01c80d3002a012408980cb082201c412580150b920eac08fc3cf01323d02089c0991e7d032e04c8f4c813b47cc46d927907520eac04c803504f1012600a8b548073004c01c8047085604b40248847013a02a6023829b00024f449019142813b012401c8bed002615bc03785b30f0a3a1c61b847904de05ec5fa4049807245340098039008e012402a93d1085604b416a806f0216004c16a829b000201bc264933322863a1c040824b1d22385c01a861d0bed02060f782130c8254ca024c06f00923a841ed815321d500e6009829b000215bc037943d099202742188847265a02a440d83cd019602cc08682c304e20a148a1887727a2079401c81731bf6224c040815e821b005c14d800107020f0c15c95f5228502062b38080802f0a6c00080170589032e04e88470ade1324218932d00260a6c0008204813b004c054809d0ade01bc26480cb02160b540b186c7267e4cb2085c0ab1c2d032e009856f00de50f41c38399277a244c6e782e502163a540098387122601bc74383db0196385a085c3052afd032e346861b00264624125839904e215bc1c393050536000401a91690b1a08540f481ef027a1d3441788b0813b027400940a980260a6c0d884dd00650126024806f09e23a1a024c06f1cbd00ce00080d3002600cc346869d0d4210fc21d80490152464c44980b38ff20e1c1cc8571260a02cc1428721228502a621886a10d3a1a34a1e801300de15bc085810d02c2032c1cb8ea71c1a497c01d88732482535c23994d52b2a02a4721410d80de004c3c281868093465c009806f1d4a39bc8398ede8067034c009800100660124086811f2326056c12a83cd22d61664089411f809213c48b5410d841e399a024c01300de15bc0c5810b0092032c0ad83cd00de3a1c2cc803724be49e444d847925fa0fac043d36f02bd012655b8ea1010e0122085c013099210c42b7932d05aa01bc32f943d21d6384c7308df710a610740858120813b01bc198403381a600cc04e811f19824f4c12583cd232e04341d5916a823f043408f916b07b60eac8cb411f8026092c8c48fd9232e057c247916a821b1724009409d80263a747648eab1cce03b41e783ab03da0622019c013099215bc019811105aa058c363932d20c64cfa019c06f0026027408680331c32389c70d80ed07b6047a019c06f287a09540198e990b060532019c25519422f54037943d072e0f5401941539dae097c1d5410d821a027208fc3ab0ace092c8c48e28821b09540864033806624546268dfd1d4a054c719410d879a043403783ab1d2902ae74a81651d0d0276a1e806f020a004c7378e131cc237dc7318395006a0f6c01d848f105639c44398399013a48bca7582711c5a53b4055811f02d9062e03785dd0662004a0c4c55b062d061e34e86a11db10616875869d1cd9060e34e8e9082ff1dac2b9850a829b3da404a8eb2808301044148433034649d40a682928253106c094417da4620254748417b8ace057a0a9c0ab02a501ae13f806a82f3) (q (ReplayFast.packedGroup 6 0x6c1f3402f84c23e240254007801200540008027229a015c003824300b201bc01a85c9005e12e48c1808c806b031c2e4402fa29a45e2003c015229a015c1218099229a034c003914d22cd001e003843f0d4201bc017803b017d00be87b91bf0bfa0e643008880800f45340589166800300fc34f80c3007e1a7c6fd8099004e01440048027007e1a7c12180ef000200d46fd914d0bba0f6c024804d005e001a026c3db1d5617f408c88811c723cf406e882b1c3d012616d80b11d5500d6004803f0d3e03bc1ed8e8d0972023472f4001801200fc34f82431bf6009c01f8049229a0f6c14d80010bba32fc003804d0d1a1a844498043053600042fe811911023cf44158cab1c4e38a401a8e0e809b45341ed829b00020e5465c80b128e6332c70d8897037a092471a4049801200fc34f80ef009237dc1ed854f0b2e1a848398e0c8093009c004803f0d3e03bc024868d0d420cd4add82c304e2018c14d8001009a031c02980431ce1018e5f68e94809b0f6c026405387b617f40638881044a384a026d6151cc501261ed854f197201242cb808b1c2501261ed85970162398a01fc02700123a7c01f8e4b00a6019401fc013002a37f401f80b1009100fe01f8e9d0972004c00a8dfd0832330c3468ea517da056c74c83cd072e14642fe403f807e01268a68e98807f004c00a8dfd1986331c05881190d1a1a847198ea51d4e00d60ac83990ff2551c831403381464e3c77240278012009c01980350d3e004c0da4035807e00d434f80f4807f00d434f869d07ba00fc47c8411048610642be844311320134064403f89e2172201ac06f048600d401f92c1198a003c09f83cd23263f7425c8549028d00fe20c806f284e464c25c803f25123f7201fc39517ca290201ac24300de1a7401a8cc505b632e47ec4035a512090c037869d19721a7416d83dd0d3a10647d9854f0b2d00ce013869f01c6009c34f8001018600cc69e8026806700cc01a868d0d3a3b5c66c87f9103602a41f24035a51200fc01383db0d3e002407780490b2200d409a8c7d2c05012670380e70162388c9eb8eae806b00fc01383db0b221a7c00480ef0a9e110c44c8f3d07520e9401a845927ba385a01fc009048500ce0138c370d3e002407783db006600fc09a804924f2226c221869d030a05d47624049a4be0e9422d8e66807f00cc0138c370d3e0024077818307b600fc024806b01bd01262a785971c8900fe1ed854f0886226479e925f07520e9401a845927ba384a019c02700123b342788e6880570a6c009816e804f002401580330536004c35280a30136012484c8f090a9e51cc44c92f7004e018c3cd8088804f034c3309487007e009c84f403380560a6c00980a31c9500ae004802b1d0e00cc0368013028a04bc89b809102d244d42bb84430972023c44b406d81c200cc023806d258209841f3406da2de00540368419083a3d5a036c06d07c202dc2e4406d8ab6153c8de403380de521c9c78033025e44dc0629070806701bc070402b801200ac03680150066015c03d8f551eae3d647a884b90d3a0f841cb94cf28e501ee8b380e50162090a036c3e5025e44dc89880b126ea3cb2019c06f01a60f9400a800f00ae041404c83e10ad200ca015ce751d423a6474f80150d3a02c46fe40098056028c004801080570024015801300a3453406940178026005c069402b801201ec002802b031a01b41ed8085002601441744085802641dc1ed81331e0a41ec18f841d0d3a03a203dc0090022028c009908080db004c450404987c2426a019c0b71e35005e0519134801300ac00b807b001223e41fa83f104c24b0402f8033009201b4042804b801e0f348a6828101a61774960813f03ee005422d80991dce4e24084804b21ca21e43a988ab0465012601988f907ee0fc4960813f04c2017c14d8001010e003c1e683e5008e04b402a8107013a3e2406a816701b2036c2a38aa7029616342ad845b074a13dc43c87531156057c02488b708e609141e5409d801e0f34960813f013a029c00a80991dcd029e2b180152712051c04c927907d2226c221869d1e910276960813f1f3600d4089403391f20fd41f892c1027e098402f8033229a01b4069809d010b3e24042409d802a45342b483db0bba07dc04c8f611dda0e4c20b84090212012c43c92791156226c25a936f155d01b647c83f104c24b0402f82a9198a006c02a809d03b24cba00dc01b272608442d683428067021c078400f84c2179c9604009802e01b48a6807b002a00ac01980d301960a042e4811f24be21ec43c925b24c60264004845b2bfa0ee426a8f891a8a092c88c4009a4be49e444d809910f222ac9468873248216648a6801505363d04773841701da053c084933b016a43940b880cf001e0024372863d183203041db4033802e01b48a6807b053606c401985c9006e200c8c180a724be224c43d91f1073100ce0d8806d229a00ca036c07b002e005401580b301e20434036813f0b92048407580991e9103ae01b80ea824300dc036813f0227422c075c69d014e0fa4075410da84e005412585c92306156c92f887b24f24c2c44d93eb0d3a03d67a4809921150326064908681e3421c065c015019302647a240b38b6601eca13802b01664a24235855b08b631742b885d0816701ec01590e709e2464a04ec3f527a20a6c0008055021e) (ReplayFast.packedGroup 6 0x7c03f8027004a00a40af8e551ca604dc2bd871b0efa323cac89281057500a6000800524fa011c00f914d000604e41ed93d501ae03ec18940279ca23b2c9ea848f1c3d0096002914d0002000c1318047085604b4033801f00aa041c93e841d0042057c00b8e550ace1c6cae4862104fe227c44d88e9115219c4a1a84b28043015400082630c6220949ea93d1286e0204012802110ee0dec0ca82bb00b640b200fc00500aa0004131807500060afc162837d02a10076000800524fa3a1a00dc005000249f403a800301a6030c131813b001f4a241f2800ba6c25112003cea71d32159c094400581320254000801d2462001c0058003001e000400e92310826001c002801f0016034c00d83e300ea000c34c905920f241c40af854f07b60a5406683ff04fe302c2bb811d281a092c296401d800e002c7244005800e002c00d800100060014918800f000e002c069842b003624fc23e804707c60f1c2e380010c622094096800500be104c11f86db0e6e1a540af871f0c2d0016069842b008e0f8c1e385cd0b8e24fc23e848108e604b40008631104a000c7228e4b1cb200dc34c869507b6391c72d80051ca2040422d8297114d006e003800b0002005c91881790035005e00080031cb21a4c72a400b8002004c91880030016007474a8001003e057c00b839500260004918841d07324624138824b1d1a090ca83928a803b002c00e8027015e0002013c001081e004c0018387073215cc3b59145277a1f7c1b287990da21d0c236817e803b0004009923100063a543498e9080170004009923100063a5400b80750d2a057c00980012462000c1c3857107324c148c48dcf0496002c70b8077107620aa005c0010c622094038400789b2001c00580012462392c7228e5301a610742a783db0126226479e9625229a3952005c01d001600040099231002e009c1f193d308d631f48c18c44804f107400080132462007400b8027026a0f6c2218899112e3cf40aa80291a6e399a014c0370055007600580470002004c91880750c622094001802907c601749e9801d021e045c00b80d70ed60e1c1cc85730fbe0d943cc82990e621b4448b83c8805300040099231000600bc7528e6f1da23b5c01b802900723b7a017c0170002004c918841d07b600d4017803900661df4487889f0c4209fcaa040398002004c91883870ae6451465c8e16805f0004009923107b63b34017827f03da521201ac001002648c47348cb92512384a019c3db1db242dcb12402f87b63b3476990a52c49002e000801324621074001802f0016009c752400b8002004c918802f001600d409a841d00660f6c01b844311323cf41d383a908b231f42c681111b0655d43088e890b76050a019c41d1d323a740418e9e805f00040099231000600cc009800100ea0074918801707b600e43b5838705c200ba01cceb501623b4a017c013000248c431888252312010c125802f1c2d00d673180b11cd1002e00080132462000c00580339da202c4759400b802e002c000801324623a2401d83b102f9002e00b8001002648c4726800321d6398c14e8e6e800f001c8a6800a80370004001800e8033391404b8e508017001c00580011c9248c403a81b48017107400080132462002c00b802707b60064944801a805758941d3845b1d89006e01b8001002648c420e8c7d074e21ec93c925b1136110c0c491890496060200cc001002648c401c8e66801700040099231008e10ac096800305aa3a54000801324623a1c70b8001002648c41ed80750006117c00d824b231202aa003c41d0002034c0099231000e005c1ed800b004e006401c8eaa804f0004001807d1cdd00660098001246201d4001802702224f5400c80451cbe050c2dd802b2c360b12015c27f006e092c0c08cb3107e163493c8611074e1164464402780260004918841d18fa009c125802b0072387a015c41d177a21ec93c925b11360604221855b1ccd009e00980012462000c8c4810a8017004c0158027001500be22f801a8057044416a816327aa0bec00c93b0804f000400b80132462385c000801324620f6c20e80751056117c93c801b1136092c221918902f5006e5de887b24b601da00bc01315c60002003c013000248c400580071d11002e00980012462000c74a40078026000491880b9053a3a42000c0790002001c00580730002001c34f85f28017002c0094007800e028400040078002027c0038009006a004a004d071002a3c22003c0950001001646a856d01ee04f2000c027229a00ac013914d007e002400380a5000204bc00d800526ea44c400b83cd072e02ea00dc61d1e5a3cbc7998395079e091a000c027229a00ac0138001000e00fc0178009014a05a430e801b072a1a7c4308032807f0264003801300a2009a017c01301a65844782401b9e5a58449c7948722623f040689026801f026c83f40078002009c0048007007e006c1218049001e0f348a680d3006a0a6c01784f302ee4022024c01511f210447a2401b804e000401f826100364b0201fc009004e00040038243229a005402b8035007e17247a08395002a4bcc43980691e8900fe00480270002001c121914d002a015c01a803f01a6521c9c78152807f453400a8f41002a01bc1ca8f45097233ec2e44035802a3cfa003c027229a0164000800725820984013801b998a))) (q (ReplayFast.packedGroup 5 0x404728959f1a56226444b8e110c4234dc4068e53007a404200cc41b00120a6c34c800f0036005c009801e802f004c06980010c6220940018019003a10bc00b401d800a3c0c04b8f0c8037002414d801301a6006c00f806100260004001801d008202f200fc005000249f46fa401b801e002400d829b0026034c2178047000218c4412800327b2223c6b983cd003e074c098401f9caa1ff4722401b801e002414d8013000a3c441ed87fd1e05003e00480a10036002414d80a3002600140008631104a000c0698d351e12392c030811b0826003c07f812b24fd006e004829b0146004c00280010006034c7848e4b002310bc0e99487043500260048010801f49f400040098012027c00d400b800248c40028dfa801300140008631104a000c0058013012205e400480d320f63c14217800f0246005e08d93770b1e04c2007c00500263c14069800f20b2005c00ec061000218c44128003029202f200bc00500263c14004800100063e6465c804120f1003e002801300123c14069800100061654b12927927b2226c138947320f2074c72382531965002e20d800500020054918800f07b61e0c349800b002e37d40568f0c802f00049188005002a0f6c3c186930836007413192892312005c20d8005015a057200ec0012462001400a83db0f061a4c20d801d000a03f200ec0ad1e89005e0028df11c064c94695400b80160014407400b802a0004918801d2512098c8c4800507b61e0c349800b07ca005c7738005091e32e47c1400b8016000200ed289003600049188005002a0f6c3c18693003a3b8cb12927911365724a398ef51dde581c806401d8002103c3498015000a4fa465c887d2696581c01681570485006e0009231000a00546fd400f802a001e79f8005812a026c002800124fa003c00380050002000c09d8e82801f0014000927d0002000c0038e830cf2001c0008003001e3b242ad800504c63b5c7528103083a4a248c48e271dbe1a9c695400f800e000400180750e7a003c000800504c6001c0018ea52512462400b813901e5003e000800504c6001c001800f0045001e04c8095000d005e009804708560154096810f0041001e0028075000249f40618005000249f400d841d000604ec00383db003a034c00b8e55008e116c1ec8055003e226c0838e5b11520c2a00ec00124fa000c09d83db04c613748c49289031231f4093889911363cf44549389074a388c714858d06164e4c94940078002000c002813b04c649f400d84dd1c963a848c4928919321a240038ea71136011c45481e100a9006e0028075000249f40618005000249f400d914d003a0f6c023800304c6) (q (ReplayFast.packedGroup 3 0x2002c003013e001c001800b000a000a005c0090bba013a002c0a1001d000e00180f90009000e002801500260024000c0d307c600040018d72800b001400581b103690016002800b00263c1a007c00500263c12004c009001e004400a809f0026000400180a120fd004600080050012000c7a6400f8012003c0088115014600540098061000218c441280031a8e034c72c842f082649fc08d812b043500460078009002e028c00a80130002000c06980111cb1005e08a800f8012001400080031c1648c400980311e75002600480a10012028c007839500120a6c009869908360004001801b002e00642d183db1caa) (ReplayFast.packedGroup 0 0x68003013e002400280150026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42847 : (runProg 6 (evenMask 217) (s42847,get4 s42847 0) p42847).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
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
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3951 := (m.poolC true [49] [4, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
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
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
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
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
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
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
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
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [24, 58] 0 1 (by decide))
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
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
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
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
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
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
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
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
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
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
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
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h30 h38 h44 h66 h68 h84 h85 h94 h98 h104 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s42847 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3380,Z7284,(R u1 Z3 1)⟩,⟨Z901,Z4428,Z7849,Z901⟩,⟨(R u101 Z1897 101),Z5497,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2666,(R Z6893 u104 104),Z2666,Z2666⟩⟩,⟨⟨(R Z326 u5 5),Z3644,(R (R (R Z7434 u30 30) u94 94) u98 98),(R Z326 u5 5)⟩,⟨Z1173,Z4640,Z1173,Z1173⟩,⟨Z2214,Z5841,Z2214,Z2214⟩,⟨(R Z2854 u120 120),Z6979,(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨(R u91 Z557 91),Z3854,Z7537,(R u91 Z557 91)⟩,⟨(R u91 Z1385 91),(R Z5083 u84 84),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2367,(R (R Z6190 u30 30) u94 94),Z2367,Z2367⟩,⟨(R u121 Z2980 121),Z7065,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z744,Z4196,(R (R Z7703 u30 30) u94 94),Z744⟩,⟨Z1649,(R Z5183 u120 120),Z1649,Z1649⟩,⟨Z2511,(R (R (R Z6502 u30 30) u94 94) u104 104),Z2511,Z2511⟩,⟨Z3234,Z7165,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3449,Z7316,(R u65 Z29 65)⟩,⟨(R u27 Z954 27),Z4492,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1970 37),Z5673,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6912,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R u8 Z369 8),Z3696,(R Z7452 u98 98),(R u8 Z369 8)⟩,⟨Z1206,Z4676,Z1206,Z1206⟩,⟨(R u44 Z2236 44),Z5872,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨Z2873,(R Z6997 u98 98),Z2873,Z2873⟩⟩,⟨⟨Z628,Z3882,(R (R Z7634 u30 30) u94 94),Z628⟩,⟨(R u27 Z1402 27),Z5106,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2392,Z6270,Z2392,Z2392⟩,⟨Z3096,Z7089,Z3096,Z3096⟩⟩,⟨⟨Z768,(R Z4256 u84 84),(R (R Z7726 u30 30) u94 94),Z768⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5286,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2567,(R Z6536 u98 98),Z2567,Z2567⟩,⟨Z3267,Z7196,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3522,(R (R Z7350 u30 30) u94 94),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u21 (R Z1063 u5 5) 21),(R Z4539 u120 120),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u8 Z2031 8),Z5751,(R u8 Z2031 8),(R u8 Z2031 8)⟩,⟨(R Z2774 u38 38),Z6930,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z471,Z3756,Z7480,Z471⟩,⟨(R (R Z1251 u72 72) u120 120),(R Z4712 u120 120),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u37 Z2287 37),(R Z6061 u98 98),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 Z2932 121),(R Z7015 u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z672,Z4104,Z7656,Z672⟩,⟨Z1553,Z5132,Z1553,Z1553⟩,⟨Z2433,Z6336,Z2433,Z2433⟩,⟨(R u121 Z3142 121),(R (R Z7119 u30 30) u94 94),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u8 Z792 8),(R (R Z4300 u84 84) u120 120),(R Z7760 u98 98),(R u8 Z792 8)⟩,⟨Z1811,(R (R Z5378 u84 84) u120 120),Z1811,Z1811⟩,⟨Z2616,Z6586,Z2616,Z2616⟩,⟨Z3283,(R Z7228 u98 98),Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3591,(R Z7403 u104 104),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1133,Z4594,Z1133,Z1133⟩,⟨(R u44 Z2133 44),(R Z5798 u120 120),(R u44 Z2133 44),(R u44 Z2133 44)⟩,⟨Z2807,(R Z6949 u98 98),Z2807,Z2807⟩⟩,⟨⟨(R Z507 u66 66),Z3817,(R (R (R Z7512 u30 30) u94 94) u98 98),(R Z507 u66 66)⟩,⟨(R Z1354 u94 94),Z5039,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2332,Z6098,Z2332,Z2332⟩,⟨(R u57 Z2948 57),Z7038,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z708,Z4150,Z7682,Z708⟩,⟨(R u91 Z1592 91),Z5163,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2449,(R (R Z6450 u30 30) u94 94),Z2449,Z2449⟩,⟨Z3186,Z7139,Z3186,Z3186⟩⟩,⟨⟨(R Z825 u72 72),Z4364,(R Z7807 u104 104),(R Z825 u72 72)⟩,⟨(R u44 Z1835 44),(R Z5405 u84 84),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2649,Z6668,Z2649,Z2649⟩,⟨(R Z3315 u120 120),(R (R Z7246 u30 30) u94 94),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3390,Z7288,(R u1 Z9 1)⟩,⟨Z914,Z4446,Z914,Z914⟩,⟨(R u101 Z1902 101),Z5507,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2675,Z6898,Z2675,Z2675⟩⟩,⟨⟨(R Z348 u72 72),Z3651,(R (R Z7439 u30 30) u94 94),(R Z348 u72 72)⟩,⟨Z1183,Z4652,Z1183,Z1183⟩,⟨(R Z2221 u108 108),(R Z5848 u120 120),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z2860,(R (R Z6983 u30 30) u94 94),Z2860,Z2860⟩⟩,⟨⟨(R u44 Z578 44),Z3861,(R Z7544 u104 104),(R u44 Z578 44)⟩,⟨(R u91 Z1390 91),(R Z5087 u84 84),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2374,Z6210,Z2374,Z2374⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7072 u98 98),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z753,Z4206,(R (R (R Z7708 u30 30) u94 94) u104 104),Z753⟩,⟨(R Z1653 u94 94),(R Z5188 u120 120),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u121 Z2532 121),(R (R Z6512 u30 30) u94 94),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3246,Z7176,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3488,Z7334,(R u65 Z33 65)⟩,⟨(R u91 Z980 91),Z4508,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1974 37),(R Z5702 u120 120),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u101 Z2732 101),Z6916,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u1 Z408 1),Z3727,(R Z7462 u104 104),(R u1 Z408 1)⟩,⟨Z1210,Z4684,Z1210,Z1210⟩,⟨(R u44 Z2242 44),Z6034,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨Z2877,(R Z7001 u104 104),Z2877,Z2877⟩⟩,⟨⟨(R Z640 u5 5),Z3891,(R (R Z7639 u30 30) u94 94),(R Z640 u5 5)⟩,⟨(R u91 Z1424 91),Z5110,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2404,Z6282,Z2404,Z2404⟩,⟨(R Z3102 u108 108),Z7093,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z773,(R Z4272 u84 84),(R (R Z7731 u30 30) u94 94),Z773⟩,⟨(R Z1735 u38 38),(R Z5307 u120 120),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2578,(R Z6550 u98 98),Z2578,Z2578⟩,⟨Z3271,Z7200,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3543,(R Z7356 u98 98),(R u65 Z125 65)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z4546,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u57 Z2070 57),(R Z5775 u120 120),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R Z2779 u38 38),(R (R Z6935 u30 30) u94 94),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z481,Z3780,Z7484,Z481⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4722,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2304 101),Z6066,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2936 121),Z7025,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z678,Z4120,(R Z7662 u104 104),Z678⟩,⟨(R u27 Z1560 27),Z5139,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2437,Z6354,Z2437,Z2437⟩,⟨(R u121 Z3150 121),(R (R Z7124 u30 30) u94 94),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z800,(R Z4312 u84 84),(R Z7765 u98 98),Z800⟩,⟨Z1815,(R Z5384 u84 84),Z1815,Z1815⟩,⟨Z2626,(R Z6614 u104 104),Z2626,Z2626⟩,⟨Z3293,Z7233,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),Z3614,Z7408,(R (R Z272 u5 5) u38 38)⟩,⟨(R (R Z1142 u85 85) u94 94),Z4604,(R (R Z1142 u85 85) u94 94),(R (R Z1142 u85 85) u94 94)⟩,⟨(R (R Z2164 u98 98) u108 108),(R Z5812 u120 120),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨Z2815,Z6954,Z2815,Z2815⟩⟩,⟨⟨Z512,Z3824,(R (R Z7517 u30 30) u94 94),Z512⟩,⟨(R Z1358 u94 94),Z5065,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2341,(R (R Z6126 u30 30) u94 94),Z2341,Z2341⟩,⟨(R u57 Z2952 57),(R Z7043 u98 98),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z718 u94 94),Z4160,(R (R (R (R Z7689 u30 30) u94 94) u98 98) u104 104),(R Z718 u94 94)⟩,⟨Z1606,Z5169,Z1606,Z1606⟩,⟨(R u44 Z2453 44),(R Z6462 u104 104),(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3196,Z7143,Z3196,Z3196⟩⟩,⟨⟨Z830,Z4380,(R Z7812 u104 104),Z830⟩,⟨(R u37 Z1879 37),(R (R Z5413 u84 84) u120 120),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2654,Z6696,Z2654,Z2654⟩,⟨Z3321,(R Z7252 u98 98),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3417,(R (R Z7296 u30 30) u94 94),(R u1 Z16 1)⟩,⟨(R (R Z930 u66 66) u84 84),Z4460,(R (R Z930 u66 66) u84 84),(R (R Z930 u66 66) u84 84)⟩,⟨(R u101 Z1940 101),Z5557,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R (R Z2695 u84 84) u120 120),Z6902,(R (R Z2695 u84 84) u120 120),(R (R Z2695 u84 84) u120 120)⟩⟩,⟨⟨(R u8 Z355 8),Z3666,(R (R Z7443 u30 30) u94 94),(R u8 Z355 8)⟩,⟨(R Z1195 u85 85),(R Z4660 u120 120),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u44 Z2226 44),(R Z5853 u120 120),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨Z2864,(R (R Z6988 u30 30) u94 94),Z2864,Z2864⟩⟩,⟨⟨(R u68 Z602 68),Z3868,Z7555,(R u68 Z602 68)⟩,⟨Z1394,Z5095,Z1394,Z1394⟩,⟨Z2379,Z6224,Z2379,Z2379⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7078,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z758,Z4228,(R (R Z7718 u30 30) u94 94),Z758⟩,⟨Z1657,Z5192,Z1657,Z1657⟩,⟨Z2553,(R (R Z6522 u30 30) u94 94),Z2553,Z2553⟩,⟨Z3258,Z7182,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3508,Z7340,(R u1 Z42 1)⟩,⟨(R Z1010 u4 4),Z4520,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨(R u101 Z1998 101),Z5735,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2753,(R (R Z6921 u30 30) u94 94),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z434 65),Z3743,(R Z7466 u104 104),(R u65 Z434 65)⟩,⟨(R u8 Z1218 8),Z4692,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u44 Z2247 44),Z6042,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z2881,Z7006,Z2881,Z2881⟩⟩,⟨⟨Z656,(R Z4060 u84 84),(R Z7643 u98 98),Z656⟩,⟨(R Z1446 u84 84),Z5114,(R Z1446 u84 84),(R Z1446 u84 84)⟩,⟨Z2415,(R (R Z6307 u30 30) u94 94),Z2415,Z2415⟩,⟨(R u57 Z3112 57),(R Z7110 u104 104),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z777,(R Z4284 u84 84),(R (R Z7742 u98 98) u104 104),Z777⟩,⟨Z1773,(R Z5322 u84 84),Z1773,Z1773⟩,⟨(R Z2588 u98 98),(R Z6560 u98 98),(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3275,(R Z7207 u104 104),Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3568,Z7385,(R u65 Z130 65)⟩,⟨(R u21 Z1099 21),Z4556,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u121 Z2102 121),(R Z5783 u120 120),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2799,Z6940,Z2799,Z2799⟩⟩,⟨⟨Z486,Z3787,(R Z7502 u98 98),Z486⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4732,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2313 101),Z6078,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2940 121),Z7029,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z686,(R Z4126 u84 84),(R Z7666 u104 104),Z686⟩,⟨(R u27 Z1571 27),Z5148,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u44 Z2441 44),(R Z6362 u98 98),(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3166,(R Z7128 u98 98),Z3166,Z3166⟩⟩,⟨⟨Z809,Z4336,(R Z7773 u104 104),Z809⟩,⟨(R u44 Z1820 44),(R (R Z5393 u84 84) u120 120),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2639,(R Z6622 u104 104),Z2639,Z2639⟩,⟨Z3300,Z7237,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u72 72),Z3620,(R Z7424 u98 98),(R (R Z296 u66 66) u72 72)⟩,⟨Z1148,Z4614,Z1148,Z1148⟩,⟨(R (R Z2169 u98 98) u108 108),(R Z5819 u120 120),(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨Z2829,Z6958,Z2829,Z2829⟩⟩,⟨⟨(R u27 Z531 27),Z3829,(R (R Z7521 u30 30) u94 94),(R u27 Z531 27)⟩,⟨(R u27 Z1377 27),Z5070,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2350 u38 38),Z6136,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u57 Z2956 57),Z7050,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z723 u94 94),Z4172,(R (R (R Z7694 u30 30) u94 94) u98 98),(R Z723 u94 94)⟩,⟨(R Z1628 u30 30),Z5175,(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨Z2471,Z6474,Z2471,Z2471⟩,⟨(R Z3206 u94 94),(R Z7148 u104 104),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R u65 Z866 65),Z4398,Z7834,(R u65 Z866 65)⟩,⟨(R u101 Z1889 101),Z5474,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2658,Z6884,Z2658,Z2658⟩,⟨Z3339,(R Z7266 u104 104),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3443,Z7308,(R u65 Z25 65)⟩,⟨Z936,Z4480,Z936,Z936⟩,⟨(R u37 Z1960 37),Z5618,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2700,(R Z6907 u98 98),Z2700,Z2700⟩⟩,⟨⟨(R u8 Z362 8),Z3690,(R Z7448 u98 98),(R u8 Z362 8)⟩,⟨(R Z1200 u85 85),Z4668,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u44 Z2231 44),Z5866,(R u44 Z2231 44),(R u44 Z2231 44)⟩,⟨Z2869,(R Z6992 u98 98),Z2869,Z2869⟩⟩,⟨⟨(R Z614 u108 108),Z3876,Z7560,(R Z614 u108 108)⟩,⟨(R u27 Z1398 27),Z5100,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2383,(R (R Z6250 u30 30) u94 94),Z2383,Z2383⟩,⟨Z3052,(R (R Z7084 u30 30) u94 94),Z3052,Z3052⟩⟩,⟨⟨Z763,Z4244,(R (R Z7722 u30 30) u94 94),Z763⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z5205 u84 84),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2560,(R (R Z6528 u30 30) u94 94),Z2560,Z2560⟩,⟨Z3263,Z7190,Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z88,Z3515,(R (R (R Z7345 u30 30) u94 94) u104 104),Z88⟩,⟨(R Z1014 u4 4),Z4530,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u8 Z2018 8),(R Z5747 u120 120),(R u8 Z2018 8),(R u8 Z2018 8)⟩,⟨Z2764,Z6926,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z450 65),Z3750,Z7476,(R u65 Z450 65)⟩,⟨Z1229,Z4700,Z1229,Z1229⟩,⟨(R u37 Z2278 37),Z6054,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z2916 57),(R Z7011 u104 104),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z668,Z4088,(R Z7648 u98 98),Z668⟩,⟨(R (R Z1494 u85 85) u94 94),Z5124,(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨Z2429,(R Z6320 u104 104),Z2429,Z2429⟩,⟨(R u121 Z3132 121),Z7115,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u8 Z785 8),(R Z4292 u84 84),(R (R Z7746 u98 98) u104 104),(R u8 Z785 8)⟩,⟨Z1791,(R Z5356 u84 84),Z1791,Z1791⟩,⟨(R Z2593 u98 98),(R Z6570 u104 104),(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3279,Z7212,Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z190 u66 66) 68) u72 72) u84 84),Z3575,Z7399,(R (R (R u68 (R Z190 u66 66) 68) u72 72) u84 84)⟩,⟨Z1107,(R Z4576 u120 120),Z1107,Z1107⟩,⟨Z2117,Z5793,Z2117,Z2117⟩,⟨(R Z2803 u120 120),Z6944,(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨Z497,Z3811,Z7507,Z497⟩,⟨(R Z1330 u30 30),Z5022,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u101 Z2322 101),Z6088,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2944 121),Z7033,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z701,Z4140,Z7676,Z701⟩,⟨(R u91 Z1585 91),Z5158,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2445,Z6382,Z2445,Z2445⟩,⟨(R Z3180 u30 30),(R Z7133 u98 98),(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩,⟨⟨Z816,Z4348,Z7789,Z816⟩,⟨(R u44 Z1826 44),(R Z5400 u84 84),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2645,Z6658,Z2645,Z2645⟩,⟨Z3309,(R (R Z7242 u30 30) u94 94),Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u8 Z306 8),Z3637,Z7429,(R u8 Z306 8)⟩,⟨(R u21 Z1160 21),Z4626,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u44 Z2177 44),Z5829,(R u44 Z2177 44),(R u44 Z2177 44)⟩,⟨Z2845,(R Z6974 u104 104),Z2845,Z2845⟩⟩,⟨⟨(R u91 Z548 91),Z3835,(R Z7527 u98 98),(R u91 Z548 91)⟩,⟨(R u91 Z1381 91),(R Z5077 u84 84),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2356,Z6156,Z2356,Z2356⟩,⟨(R u121 Z2976 121),Z7056,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z731,Z4180,(R (R Z7699 u30 30) u94 94),Z731⟩,⟨(R Z1632 u30 30),(R Z5179 u120 120),(R Z1632 u30 30),(R Z1632 u30 30)⟩,⟨(R Z2485 u104 104),(R (R (R Z6494 u30 30) u94 94) u98 98),(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨(R Z3210 u94 94),Z7160,(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨Z888,Z4412,Z7840,Z888⟩,⟨(R u101 Z1893 101),Z5491,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2662,Z6889,Z2662,Z2662⟩,⟨Z3373,Z7278,Z3373,Z3373⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3382,Z7285,(R u1 Z5 1)⟩,⟨Z904,Z4436,Z904,Z904⟩,⟨(R u101 Z1898 101),(R Z5499 u120 120),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2667,Z6895,Z2667,Z2667⟩⟩,⟨⟨Z345,Z3645,(R (R Z7435 u30 30) u94 94),Z345⟩,⟨Z1180,Z4644,Z1180,Z1180⟩,⟨(R Z2217 u108 108),(R Z5843 u120 120),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R Z2855 u120 120),Z6980,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u91 Z558 91),Z3858,(R Z7540 u104 104),(R u91 Z558 91)⟩,⟨(R u91 Z1387 91),(R (R Z5084 u84 84) u120 120),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2368,(R (R Z6192 u30 30) u94 94),Z2368,Z2368⟩,⟨(R u121 Z2981 121),Z7068,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z749,Z4198,(R (R Z7704 u30 30) u94 94),Z749⟩,⟨Z1650,Z5184,Z1650,Z1650⟩,⟨(R u121 Z2516 121),(R (R (R Z6503 u30 30) u94 94) u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3236,Z7166,Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3463,Z7317,(R u65 Z30 65)⟩,⟨(R u91 Z973 91),Z4496,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1971 37),(R Z5676 u120 120),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u37 (R u21 Z2719 21) 37),Z6913,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨(R u8 Z373 8),Z3718,(R Z7453 u104 104),(R u8 Z373 8)⟩,⟨(R u8 Z1207 8),(R Z4678 u120 120),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u44 Z2237 44),(R Z5914 u98 98),(R u44 Z2237 44),(R u44 Z2237 44)⟩,⟨Z2874,(R Z6998 u98 98),Z2874,Z2874⟩⟩,⟨⟨Z630,Z3883,(R (R (R Z7635 u30 30) u94 94) u104 104),Z630⟩,⟨(R u27 Z1403 27),Z5107,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2394,Z6272,Z2394,Z2394⟩,⟨(R Z3099 u108 108),Z7090,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z770,(R Z4260 u84 84),(R (R Z7727 u30 30) u94 94),Z770⟩,⟨Z1726,Z5292,Z1726,Z1726⟩,⟨Z2568,(R (R Z6538 u98 98) u104 104),Z2568,Z2568⟩,⟨Z3268,Z7197,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3524,(R (R Z7351 u30 30) u94 94),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R Z4540 u120 120),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R Z2032 u38 38),Z5752,(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨(R Z2776 u38 38),Z6931,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z472,Z3763,Z7481,Z472⟩,⟨(R (R (R Z1252 u72 72) u84 84) u120 120),(R Z4716 u120 120),(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R (R Z1252 u72 72) u84 84) u120 120)⟩,⟨(R u37 Z2290 37),(R Z6062 u98 98),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z2933 121),Z7022,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z673,(R Z4108 u120 120),Z7657,Z673⟩,⟨(R u27 Z1554 27),(R Z5134 u120 120),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2434,Z6338,Z2434,Z2434⟩,⟨(R u121 Z3143 121),(R (R (R Z7120 u30 30) u94 94) u104 104),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u8 Z794 8),(R Z4302 u84 84),(R Z7762 u98 98),(R u8 Z794 8)⟩,⟨Z1812,(R Z5379 u84 84),Z1812,Z1812⟩,⟨Z2618,Z6594,Z2618,Z2618⟩,⟨Z3284,Z7229,Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3593,Z7405,(R u101 (R u65 Z238 65) 101)⟩,⟨Z1134,Z4596,Z1134,Z1134⟩,⟨Z2135,Z5799,Z2135,Z2135⟩,⟨Z2808,Z6950,Z2808,Z2808⟩⟩,⟨⟨(R Z509 u66 66),Z3818,(R (R Z7513 u30 30) u94 94),(R Z509 u66 66)⟩,⟨(R Z1355 u94 94),Z5059,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2335,Z6100,Z2335,Z2335⟩,⟨(R u57 Z2949 57),Z7039,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z710,Z4154,Z7683,Z710⟩,⟨(R u91 Z1596 91),Z5164,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2450,(R (R Z6452 u30 30) u94 94),Z2450,Z2450⟩,⟨Z3187,Z7140,Z3187,Z3187⟩⟩,⟨⟨(R Z827 u72 72),Z4368,(R Z7809 u104 104),(R Z827 u72 72)⟩,⟨(R u68 Z1854 68),(R (R Z5408 u84 84) u120 120),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2651,Z6674,Z2651,Z2651⟩,⟨(R Z3316 u120 120),(R (R Z7247 u30 30) u94 94),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3395,Z7290,(R u1 Z10 1)⟩,⟨Z916,Z4448,Z916,Z916⟩,⟨(R u101 Z1903 101),Z5544,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2676,Z6899,Z2676,Z2676⟩⟩,⟨⟨(R Z349 u72 72),Z3661,(R (R Z7440 u30 30) u94 94),(R Z349 u72 72)⟩,⟨Z1184,Z4656,Z1184,Z1184⟩,⟨Z2222,(R Z5849 u120 120),Z2222,Z2222⟩,⟨Z2861,(R (R (R Z6984 u30 30) u94 94) u104 104),Z2861,Z2861⟩⟩,⟨⟨Z592,Z3862,(R Z7545 u104 104),Z592⟩,⟨(R u91 Z1391 91),Z5088,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2376,Z6212,Z2376,Z2376⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7074 u104 104),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z754,Z4212,(R (R (R Z7709 u30 30) u94 94) u104 104),Z754⟩,⟨(R Z1654 u94 94),(R Z5189 u120 120),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2537,(R (R Z6514 u30 30) u94 94),Z2537,Z2537⟩,⟨Z3247,(R (R Z7177 u30 30) u94 94),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3491,Z7337,(R (R u65 Z34 65) u66 66)⟩,⟨(R u91 Z982 91),Z4512,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1995 101),(R Z5721 u120 120),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u101 Z2734 101),Z6917,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u1 Z411 1),Z3729,(R Z7463 u104 104),(R u1 Z411 1)⟩,⟨(R u8 Z1211 8),Z4686,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u44 Z2244 44),Z6036,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z2878,Z7003,Z2878,Z2878⟩⟩,⟨⟨Z645,Z3951,(R (R Z7640 u30 30) u94 94),Z645⟩,⟨(R u91 Z1426 91),(R Z5111 u120 120),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2406,Z6294,Z2406,Z2406⟩,⟨(R Z3103 u108 108),(R (R Z7107 u30 30) u94 94),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z774,(R Z4274 u84 84),(R (R Z7732 u30 30) u94 94),Z774⟩,⟨Z1736,(R Z5309 u120 120),Z1736,Z1736⟩,⟨Z2580,(R Z6552 u98 98),Z2580,Z2580⟩,⟨Z3272,Z7203,Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3563,(R Z7373 u104 104),(R u65 Z126 65)⟩,⟨Z1095,Z4548,Z1095,Z1095⟩,⟨(R u121 Z2093 121),Z5776,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2788,(R Z6936 u98 98),Z2788,Z2788⟩⟩,⟨⟨Z483,Z3783,Z7486,Z483⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4724,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2307 101),Z6068,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2937 121),Z7026,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z680,Z4122,(R Z7663 u104 104),Z680⟩,⟨(R u27 Z1564 27),Z5141,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2438,Z6356,Z2438,Z2438⟩,⟨Z3155,(R (R Z7125 u30 30) u94 94),Z3155,Z3155⟩⟩,⟨⟨Z804,Z4318,(R Z7766 u98 98),Z804⟩,⟨Z1817,(R Z5387 u84 84),Z1817,Z1817⟩,⟨Z2627,(R Z6616 u104 104),Z2627,Z2627⟩,⟨Z3294,Z7234,Z3294,Z3294⟩⟩⟩,⟨⟨⟨Z293,Z3615,Z7409,Z293⟩,⟨(R (R Z1143 u85 85) u94 94),(R Z4608 u120 120),(R (R Z1143 u85 85) u94 94),(R (R Z1143 u85 85) u94 94)⟩,⟨(R (R Z2165 u98 98) u108 108),Z5814,(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨Z2817,Z6955,Z2817,Z2817⟩⟩,⟨⟨(R u27 Z518 27),Z3825,(R (R Z7518 u30 30) u94 94),(R u27 Z518 27)⟩,⟨(R u27 Z1363 27),Z5066,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2342,(R (R Z6128 u30 30) u94 94),Z2342,Z2342⟩,⟨(R u57 Z2953 57),(R Z7045 u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z720 u94 94),Z4162,(R (R (R Z7691 u30 30) u94 94) u98 98),(R Z720 u94 94)⟩,⟨Z1625,Z5171,Z1625,Z1625⟩,⟨Z2455,(R Z6464 u104 104),Z2455,Z2455⟩,⟨Z3198,Z7144,Z3198,Z3198⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4388,(R Z7813 u104 104),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u37 Z1880 37),(R (R Z5414 u84 84) u120 120),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2655,Z6702,Z2655,Z2655⟩,⟨Z3325,(R Z7255 u98 98),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3418,Z7298,(R u1 Z17 1)⟩,⟨(R (R Z932 u66 66) u84 84),Z4464,(R (R Z932 u66 66) u84 84),(R (R Z932 u66 66) u84 84)⟩,⟨(R u101 Z1941 101),(R Z5568 u120 120),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R (R Z2696 u84 84) u120 120),Z6903,(R (R Z2696 u84 84) u120 120),(R (R Z2696 u84 84) u120 120)⟩⟩,⟨⟨(R u8 Z356 8),Z3668,(R Z7444 u98 98),(R u8 Z356 8)⟩,⟨(R Z1196 u85 85),Z4662,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u44 Z2227 44),Z5854,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨Z2865,(R (R Z6989 u30 30) u94 94),Z2865,Z2865⟩⟩,⟨⟨Z603,Z3873,Z7557,Z603⟩,⟨(R u27 Z1395 27),Z5096,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2380,Z6226,Z2380,Z2380⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7079,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z759,Z4230,(R (R Z7719 u30 30) u94 94),Z759⟩,⟨(R Z1658 u94 94),(R Z5199 u84 84),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2554,(R (R Z6524 u30 30) u94 94),Z2554,Z2554⟩,⟨Z3259,Z7183,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3509,Z7341,(R u1 Z43 1)⟩,⟨Z1011,Z4524,Z1011,Z1011⟩,⟨(R u101 Z1999 101),Z5736,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2754,(R Z6922 u98 98),Z2754,Z2754⟩⟩,⟨⟨(R u65 Z437 65),Z3745,(R Z7467 u104 104),(R u65 Z437 65)⟩,⟨Z1219,(R Z4694 u120 120),Z1219,Z1219⟩,⟨(R u44 Z2248 44),Z6044,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z2882,Z7007,Z2882,Z2882⟩⟩,⟨⟨Z660,Z4068,(R (R Z7644 u98 98) u104 104),Z660⟩,⟨Z1447,Z5118,Z1447,Z1447⟩,⟨Z2418,(R (R Z6308 u30 30) u94 94),Z2418,Z2418⟩,⟨(R u57 Z3117 57),Z7112,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R u8 Z779 8),(R Z4286 u84 84),(R (R Z7743 u98 98) u104 104),(R u8 Z779 8)⟩,⟨Z1786,(R (R Z5323 u84 84) u120 120),Z1786,Z1786⟩,⟨(R Z2590 u98 98),(R Z6562 u98 98),(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3276,Z7209,Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u68 Z176 68),Z3570,Z7389,(R u68 Z176 68)⟩,⟨(R u21 Z1101 21),Z4562,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u121 Z2106 121),Z5789,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R Z2800 u120 120),Z6941,(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨Z488,Z3792,Z7503,Z488⟩,⟨Z1307,Z4914,Z1307,Z1307⟩,⟨(R u101 Z2316 101),Z6082,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2941 121),Z7030,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z689,(R Z4128 u84 84),Z7673,Z689⟩,⟨(R u27 Z1572 27),Z5150,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u44 Z2442 44),Z6366,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3172,(R (R Z7129 u98 98) u104 104),Z3172,Z3172⟩⟩,⟨⟨Z810,Z4340,(R Z7774 u104 104),Z810⟩,⟨Z1821,(R Z5394 u84 84),Z1821,Z1821⟩,⟨Z2641,(R Z6624 u104 104),Z2641,Z2641⟩,⟨Z3302,(R (R (R Z7238 u30 30) u94 94) u98 98),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3632,Z7425,(R Z298 u66 66)⟩,⟨(R u21 Z1151 21),Z4616,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z2170,Z5820,Z2170,Z2170⟩,⟨Z2830,(R (R Z6971 u30 30) u94 94),Z2830,Z2830⟩⟩,⟨⟨(R u91 Z541 91),Z3830,(R Z7522 u98 98),(R u91 Z541 91)⟩,⟨(R u91 Z1378 91),Z5072,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2351 u38 38),(R Z6138 u104 104),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z2973 121),Z7051,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z724,(R Z4174 u120 120),(R (R (R Z7695 u30 30) u94 94) u98 98),Z724⟩,⟨(R Z1629 u30 30),Z5176,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2477,Z6476,Z2477,Z2477⟩,⟨(R Z3207 u94 94),(R Z7149 u104 104),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R u65 Z872 65),Z4400,Z7835,(R u65 Z872 65)⟩,⟨(R u101 Z1890 101),(R Z5484 u120 120),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2659,Z6885,Z2659,Z2659⟩,⟨Z3340,(R Z7267 u104 104),Z3340,Z3340⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3445,(R (R Z7309 u30 30) u94 94),(R u65 Z26 65)⟩,⟨(R u27 Z941 27),Z4484,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1961 37),Z5619,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u37 Z2703 37),Z6908,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u8 Z363 8),Z3691,(R Z7449 u98 98),(R u8 Z363 8)⟩,⟨Z1201,Z4670,Z1201,Z1201⟩,⟨(R u44 Z2233 44),(R Z5869 u120 120),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨Z2870,(R (R Z6993 u98 98) u104 104),Z2870,Z2870⟩⟩,⟨⟨Z618,Z3879,Z7564,Z618⟩,⟨(R u27 Z1399 27),Z5101,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2385,(R (R Z6252 u30 30) u94 94),Z2385,Z2385⟩,⟨(R u44 Z3069 44),(R Z7085 u98 98),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z764,Z4248,(R (R Z7723 u30 30) u94 94),Z764⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5278,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2561,(R (R Z6530 u30 30) u94 94),Z2561,Z2561⟩,⟨Z3264,(R (R Z7191 u30 30) u94 94),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3517,(R (R Z7347 u30 30) u94 94),(R u1 Z101 1)⟩,⟨(R Z1015 u4 4),Z4532,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u8 Z2021 8),(R Z5748 u120 120),(R u8 Z2021 8),(R u8 Z2021 8)⟩,⟨Z2766,Z6927,Z2766,Z2766⟩⟩,⟨⟨Z455,Z3752,Z7477,Z455⟩,⟨(R (R Z1248 u72 72) u84 84),Z4704,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R u37 Z2281 37),Z6056,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 Z2929 57),(R Z7012 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z669,Z4092,(R Z7650 u98 98),Z669⟩,⟨(R (R Z1495 u85 85) u94 94),Z5125,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2430,Z6325,Z2430,Z2430⟩,⟨(R u121 Z3136 121),Z7116,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u8 Z786 8),(R Z4294 u84 84),(R (R Z7747 u98 98) u104 104),(R u8 Z786 8)⟩,⟨Z1797,(R Z5360 u84 84),Z1797,Z1797⟩,⟨Z2594,(R Z6572 u104 104),Z2594,Z2594⟩,⟨Z3280,Z7213,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z191 u66 66) 68) u84 84),Z3577,(R (R Z7400 u30 30) u94 94),(R (R u68 (R Z191 u66 66) 68) u84 84)⟩,⟨Z1108,Z4578,Z1108,Z1108⟩,⟨(R u44 Z2128 44),Z5794,(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨Z2804,Z6945,Z2804,Z2804⟩⟩,⟨⟨Z498,Z3813,Z7508,Z498⟩,⟨Z1331,Z5026,Z1331,Z1331⟩,⟨Z2325,Z6090,Z2325,Z2325⟩,⟨(R u121 Z2945 121),Z7034,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z702,Z4146,Z7678,Z702⟩,⟨(R u91 Z1586 91),Z5159,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u44 Z2446 44),Z6384,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨(R Z3181 u30 30),(R Z7134 u98 98),(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩,⟨⟨Z819,Z4352,Z7794,Z819⟩,⟨(R u44 Z1829 44),(R Z5401 u84 84),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2646,Z6662,Z2646,Z2646⟩,⟨(R Z3311 u120 120),(R (R Z7243 u30 30) u94 94),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3639,Z7430,(R u8 Z308 8)⟩,⟨(R u21 Z1162 21),Z4628,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z2196,Z5831,Z2196,Z2196⟩,⟨Z2850,Z6976,Z2850,Z2850⟩⟩,⟨⟨(R u91 Z550 91),Z3839,(R Z7528 u98 98),(R u91 Z550 91)⟩,⟨(R u91 Z1382 91),(R Z5079 u84 84),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2358,Z6158,Z2358,Z2358⟩,⟨(R u121 Z2977 121),(R (R Z7057 u30 30) u94 94),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z733,Z4182,(R (R Z7700 u30 30) u94 94),Z733⟩,⟨Z1640,Z5180,Z1640,Z1640⟩,⟨(R (R Z2486 u104 104) u108 108),(R (R (R Z6496 u30 30) u94 94) u98 98),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨Z3211,Z7161,Z3211,Z3211⟩⟩,⟨⟨Z894,Z4416,Z7843,Z894⟩,⟨(R u101 Z1894 101),Z5493,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2663,(R (R Z6890 u30 30) u94 94),Z2663,Z2663⟩,⟨Z3375,Z7280,Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3384,Z7286,(R u1 Z6 1)⟩,⟨Z906,Z4440,Z906,Z906⟩,⟨(R u101 Z1899 101),(R Z5503 u120 120),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2670,Z6896,Z2670,Z2670⟩⟩,⟨⟨Z346,Z3647,(R (R (R Z7436 u30 30) u94 94) u104 104),Z346⟩,⟨Z1181,Z4648,Z1181,Z1181⟩,⟨(R Z2219 u108 108),Z5845,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R Z2856 u120 120),Z6981,(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨Z560,Z3859,(R Z7541 u104 104),Z560⟩,⟨(R u91 Z1388 91),(R Z5085 u84 84),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2369,(R Z6196 u98 98),Z2369,Z2369⟩,⟨(R u121 Z2982 121),Z7070,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z751,Z4200,(R (R (R Z7706 u30 30) u94 94) u104 104),Z751⟩,⟨Z1651,Z5185,Z1651,Z1651⟩,⟨(R u121 Z2525 121),(R (R (R Z6504 u30 30) u94 94) u104 104),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3240,Z7167,Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3472,(R (R Z7332 u30 30) u94 94),(R u65 Z31 65)⟩,⟨(R u91 Z977 91),(R Z4500 u120 120),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1972 37),Z5677,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z6914,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨(R u8 (R Z379 u4 4) 8),Z3725,Z7458,(R u8 (R Z379 u4 4) 8)⟩,⟨Z1208,(R Z4680 u120 120),Z1208,Z1208⟩,⟨(R u44 Z2239 44),Z6030,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨Z2875,(R Z6999 u98 98),Z2875,Z2875⟩⟩,⟨⟨Z637,Z3884,(R (R Z7637 u30 30) u94 94),Z637⟩,⟨(R u91 Z1421 91),Z5108,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2401,Z6274,Z2401,Z2401⟩,⟨Z3100,Z7091,Z3100,Z3100⟩⟩,⟨⟨Z771,(R Z4264 u84 84),(R (R Z7729 u30 30) u94 94),Z771⟩,⟨(R Z1733 u38 38),(R Z5294 u120 120),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2571,(R (R Z6540 u98 98) u104 104),Z2571,Z2571⟩,⟨Z3269,Z7198,Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3525,(R (R Z7352 u30 30) u94 94),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4542,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨Z2064,(R Z5757 u120 120),Z2064,Z2064⟩,⟨(R Z2777 u38 38),Z6932,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z475,Z3773,Z7482,Z475⟩,⟨(R (R (R Z1253 u72 72) u84 84) u120 120),(R Z4718 u120 120),(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R (R Z1253 u72 72) u84 84) u120 120)⟩,⟨(R u37 Z2291 37),(R Z6063 u98 98),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2934 121),Z7023,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z675,Z4112,Z7658,Z675⟩,⟨(R u27 Z1558 27),Z5135,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2435,Z6340,Z2435,Z2435⟩,⟨(R u121 Z3144 121),(R (R Z7122 u30 30) u94 94),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u8 Z795 8),(R Z4304 u84 84),(R Z7763 u98 98),(R u8 Z795 8)⟩,⟨Z1813,(R Z5382 u84 84),Z1813,Z1813⟩,⟨Z2621,(R Z6606 u104 104),Z2621,Z2621⟩,⟨Z3285,(R Z7230 u104 104),Z3285,Z3285⟩⟩⟩,⟨⟨⟨Z247,Z3596,Z7406,Z247⟩,⟨Z1137,Z4598,Z1137,Z1137⟩,⟨Z2150,(R Z5803 u120 120),Z2150,Z2150⟩,⟨Z2811,(R Z6951 u104 104),Z2811,Z2811⟩⟩,⟨⟨(R Z510 u66 66),Z3820,(R (R (R Z7514 u30 30) u94 94) u104 104),(R Z510 u66 66)⟩,⟨(R Z1356 u94 94),Z5063,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2336,Z6122,Z2336,Z2336⟩,⟨(R u57 Z2950 57),Z7041,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z712,Z4156,Z7685,Z712⟩,⟨(R u91 Z1597 91),Z5165,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2451,(R Z6454 u98 98),Z2451,Z2451⟩,⟨Z3192,Z7141,Z3192,Z3192⟩⟩,⟨⟨(R Z828 u72 72),Z4372,(R Z7810 u104 104),(R Z828 u72 72)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),(R Z5409 u84 84),(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨Z2652,Z6680,Z2652,Z2652⟩,⟨Z3317,(R (R Z7249 u98 98) u104 104),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3412,Z7293,(R u1 Z11 1)⟩,⟨Z918,Z4452,Z918,Z918⟩,⟨(R u101 Z1904 101),Z5552,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2681,Z6900,Z2681,Z2681⟩⟩,⟨⟨(R Z350 u72 72),Z3663,(R (R Z7441 u30 30) u94 94),(R Z350 u72 72)⟩,⟨Z1193,(R Z4658 u120 120),Z1193,Z1193⟩,⟨(R u44 Z2224 44),Z5850,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨Z2862,(R (R Z6986 u30 30) u94 94),Z2862,Z2862⟩⟩,⟨⟨(R u68 Z593 68),Z3864,Z7552,(R u68 Z593 68)⟩,⟨(R u91 Z1392 91),Z5090,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2377,Z6218,Z2377,Z2377⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7076,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z755,Z4220,(R (R (R Z7710 u30 30) u94 94) u104 104),Z755⟩,⟨(R Z1655 u94 94),Z5190,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2541,(R (R Z6516 u30 30) u94 94),Z2541,Z2541⟩,⟨Z3251,(R Z7178 u98 98),Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3495,Z7338,(R u1 Z40 1)⟩,⟨(R Z985 u84 84),Z4514,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u101 Z1996 101),Z5723,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u101 Z2738 101),Z6918,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u1 Z415 1),Z3739,(R Z7464 u104 104),(R u1 Z415 1)⟩,⟨(R u8 Z1213 8),Z4688,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u44 Z2245 44),Z6038,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z2879,Z7004,Z2879,Z2879⟩⟩,⟨⟨Z647,Z4050,(R (R Z7641 u30 30) u94 94),Z647⟩,⟨(R u91 Z1427 91),Z5112,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2407,(R (R Z6305 u30 30) u94 94),Z2407,Z2407⟩,⟨Z3105,(R Z7108 u98 98),Z3105,Z3105⟩⟩,⟨⟨Z775,(R Z4278 u84 84),(R (R Z7733 u98 98) u104 104),Z775⟩,⟨(R Z1737 u38 38),Z5310,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2582,(R Z6554 u98 98),Z2582,Z2582⟩,⟨Z3273,(R (R Z7204 u30 30) u94 94),Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3564,(R Z7374 u104 104),(R u65 Z127 65)⟩,⟨(R u21 Z1096 21),Z4550,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u121 Z2096 121),(R Z5779 u120 120),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2796,Z6937,Z2796,Z2796⟩⟩,⟨⟨Z484,Z3784,Z7488,Z484⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4726,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2310 101),(R Z6070 u104 104),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2938 121),Z7027,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z682,Z4123,(R Z7664 u104 104),Z682⟩,⟨(R u27 Z1565 27),(R Z5144 u120 120),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2439,(R (R Z6358 u30 30) u94 94),Z2439,Z2439⟩,⟨Z3158,(R (R Z7126 u30 30) u94 94),Z3158,Z3158⟩⟩,⟨⟨Z806,Z4320,(R Z7771 u104 104),Z806⟩,⟨Z1818,(R Z5388 u84 84),Z1818,Z1818⟩,⟨Z2630,(R Z6618 u104 104),Z2630,Z2630⟩,⟨Z3296,Z7235,Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u72 72),Z3616,Z7410,(R (R Z294 u66 66) u72 72)⟩,⟨(R (R Z1145 u85 85) u94 94),Z4610,(R (R Z1145 u85 85) u94 94),(R (R Z1145 u85 85) u94 94)⟩,⟨(R (R Z2167 u98 98) u108 108),Z5816,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨Z2824,Z6956,Z2824,Z2824⟩⟩,⟨⟨(R u27 Z522 27),Z3826,(R (R Z7519 u30 30) u94 94),(R u27 Z522 27)⟩,⟨(R u27 Z1364 27),Z5067,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2345,(R Z6130 u98 98),Z2345,Z2345⟩,⟨(R u57 Z2954 57),Z7047,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z721 u94 94),Z4164,(R (R (R Z7692 u30 30) u94 94) u98 98),(R Z721 u94 94)⟩,⟨Z1626,Z5172,Z1626,Z1626⟩,⟨Z2464,Z6470,Z2464,Z2464⟩,⟨Z3201,(R Z7146 u104 104),Z3201,Z3201⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4392,(R Z7814 u104 104),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u37 Z1885 37),(R Z5427 u120 120),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2656,Z6704,Z2656,Z2656⟩,⟨Z3326,Z7262,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3420,Z7304,(R (R u1 Z18 1) u5 5)⟩,⟨(R (R Z933 u66 66) u84 84),Z4468,(R (R Z933 u66 66) u84 84),(R (R Z933 u66 66) u84 84)⟩,⟨Z1958,(R Z5582 u120 120),Z1958,Z1958⟩,⟨(R (R Z2698 u84 84) u120 120),Z6905,(R (R Z2698 u84 84) u120 120),(R (R Z2698 u84 84) u120 120)⟩⟩,⟨⟨(R u8 Z357 8),Z3670,(R (R Z7445 u98 98) u104 104),(R u8 Z357 8)⟩,⟨(R Z1197 u85 85),Z4664,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u44 Z2229 44),(R Z5857 u120 120),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨Z2867,(R (R Z6990 u30 30) u94 94),Z2867,Z2867⟩⟩,⟨⟨(R u68 Z605 68),Z3874,Z7558,(R u68 Z605 68)⟩,⟨(R u27 Z1396 27),(R Z5098 u120 120),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2381,Z6246,Z2381,Z2381⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7080,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z760,(R Z4239 u120 120),(R (R Z7720 u30 30) u94 94),Z760⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5201 u84 84),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2557,(R (R Z6525 u30 30) u94 94),Z2557,Z2557⟩,⟨Z3260,Z7185,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3510,Z7342,(R u1 Z44 1)⟩,⟨(R Z1012 u4 4),Z4526,(R Z1012 u4 4),(R Z1012 u4 4)⟩,⟨(R u101 Z2000 101),Z5737,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2755,Z6923,Z2755,Z2755⟩⟩,⟨⟨(R u65 Z441 65),Z3746,Z7474,(R u65 Z441 65)⟩,⟨(R u8 Z1220 8),(R Z4696 u120 120),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u44 Z2249 44),Z6046,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z2884,Z7008,Z2884,Z2884⟩⟩,⟨⟨Z665,Z4072,(R Z7646 u98 98),Z665⟩,⟨(R u21 Z1461 21),Z5120,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2421,(R Z6312 u98 98),Z2421,Z2421⟩,⟨(R u57 Z3118 57),Z7113,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u8 Z782 8),(R Z4288 u84 84),(R (R Z7744 u98 98) u104 104),(R u8 Z782 8)⟩,⟨Z1787,(R (R Z5336 u84 84) u120 120),Z1787,Z1787⟩,⟨(R Z2591 u98 98),(R Z6564 u98 98),(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3277,Z7210,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z188 u66 66) 68) u72 72) u84 84),Z3572,Z7392,(R (R (R u68 (R Z188 u66 66) 68) u72 72) u84 84)⟩,⟨(R u21 Z1102 21),Z4564,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u121 Z2109 121),Z5790,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R Z2801 u120 120),Z6942,(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨Z491,Z3799,(R Z7504 u104 104),Z491⟩,⟨Z1321,Z5001,Z1321,Z1321⟩,⟨(R u101 Z2317 101),Z6084,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2942 121),Z7031,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z698,Z4132,Z7674,Z698⟩,⟨(R u91 Z1580 91),Z5155,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2443,(R Z6370 u104 104),Z2443,Z2443⟩,⟨Z3175,(R Z7131 u98 98),Z3175,Z3175⟩⟩,⟨⟨Z813,Z4344,(R Z7775 u104 104),Z813⟩,⟨(R u44 Z1823 44),(R Z5397 u84 84),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2642,Z6654,Z2642,Z2642⟩,⟨Z3303,(R (R Z7239 u30 30) u94 94),Z3303,Z3303⟩⟩⟩,⟨⟨⟨Z300,Z3633,(R Z7426 u104 104),Z300⟩,⟨(R u21 Z1152 21),Z4620,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u44 Z2172 44),Z5821,(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨Z2831,(R Z6972 u98 98),Z2831,Z2831⟩⟩,⟨⟨(R u91 Z544 91),Z3832,(R (R Z7523 u98 98) u104 104),(R u91 Z544 91)⟩,⟨(R u91 Z1379 91),(R Z5073 u84 84),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2354 u38 38),(R Z6140 u104 104),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 Z2974 121),Z7052,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z726,(R Z4176 u120 120),(R (R (R Z7696 u30 30) u94 94) u98 98),Z726⟩,⟨(R Z1630 u30 30),Z5177,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R (R Z2482 u104 104) u108 108),Z6482,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨(R Z3208 u94 94),Z7158,(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨(R Z878 u85 85),Z4404,Z7836,(R Z878 u85 85)⟩,⟨(R u101 Z1891 101),Z5488,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2660,Z6886,Z2660,Z2660⟩,⟨Z3341,(R Z7269 u104 104),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3446,(R Z7312 u104 104),(R u65 Z27 65)⟩,⟨(R u27 Z944 27),Z4488,(R u27 Z944 27),(R u27 Z944 27)⟩,⟨(R u37 Z1962 37),(R Z5634 u120 120),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R Z6909 u104 104),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R u8 Z367 8),Z3692,(R Z7450 u98 98),(R u8 Z367 8)⟩,⟨Z1202,Z4672,Z1202,Z1202⟩,⟨(R u44 Z2234 44),(R Z5870 u120 120),(R u44 Z2234 44),(R u44 Z2234 44)⟩,⟨Z2871,(R Z6995 u98 98),Z2871,Z2871⟩⟩,⟨⟨Z621,Z3880,Z7566,Z621⟩,⟨(R u27 Z1400 27),Z5103,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2388,(R Z6256 u98 98),Z2388,Z2388⟩,⟨Z3074,Z7086,Z3074,Z3074⟩⟩,⟨⟨Z765,Z4250,(R (R Z7724 u30 30) u94 94),Z765⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5282,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2563,(R (R Z6532 u30 30) u94 94),Z2563,Z2563⟩,⟨Z3265,Z7193,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3519,(R (R Z7348 u30 30) u94 94),(R u1 Z104 1)⟩,⟨(R u21 Z1044 21),Z4536,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u8 Z2029 8),(R Z5749 u120 120),(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨Z2768,Z6928,Z2768,Z2768⟩⟩,⟨⟨Z459,Z3753,Z7478,Z459⟩,⟨(R (R Z1249 u84 84) u120 120),Z4708,(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨(R u37 Z2284 37),(R (R Z6058 u30 30) u94 94),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2930 121),(R Z7013 u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z670,Z4096,(R Z7652 u104 104),Z670⟩,⟨(R Z1496 u94 94),Z5129,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2431,Z6328,Z2431,Z2431⟩,⟨(R u121 Z3137 121),Z7117,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u8 Z788 8),(R Z4296 u84 84),(R Z7754 u98 98),(R u8 Z788 8)⟩,⟨Z1799,(R Z5376 u84 84),Z1799,Z1799⟩,⟨Z2600,Z6582,Z2600,Z2600⟩,⟨Z3281,Z7214,Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z193 u66 66) 68) u72 72) u84 84),Z3579,(R Z7401 u98 98),(R (R (R u68 (R Z193 u66 66) 68) u72 72) u84 84)⟩,⟨Z1111,Z4584,Z1111,Z1111⟩,⟨(R u44 Z2130 44),Z5796,(R u44 Z2130 44),(R u44 Z2130 44)⟩,⟨(R Z2805 u120 120),Z6947,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨Z501,Z3814,Z7509,Z501⟩,⟨Z1347,Z5029,Z1347,Z1347⟩,⟨Z2329,Z6094,Z2329,Z2329⟩,⟨Z2946,Z7035,Z2946,Z2946⟩⟩,⟨⟨Z704,Z4147,Z7679,Z704⟩,⟨(R u91 Z1590 91),(R Z5161 u120 120),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u44 Z2447 44),Z6394,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨(R Z3182 u30 30),(R Z7135 u98 98),(R Z3182 u30 30),(R Z3182 u30 30)⟩⟩,⟨⟨Z822,(R Z4356 u120 120),(R Z7803 u104 104),Z822⟩,⟨Z1830,(R Z5403 u84 84),Z1830,Z1830⟩,⟨Z2647,Z6664,Z2647,Z2647⟩,⟨(R Z3312 u120 120),(R (R Z7244 u30 30) u94 94),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩,⟨⟨⟨(R u8 Z309 8),Z3641,Z7431,(R u8 Z309 8)⟩,⟨(R u21 Z1163 21),(R Z4636 u120 120),(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨Z2207,(R Z5834 u120 120),Z2207,Z2207⟩,⟨Z2852,Z6977,Z2852,Z2852⟩⟩,⟨⟨(R u91 Z554 91),Z3840,(R Z7531 u104 104),(R u91 Z554 91)⟩,⟨(R u91 Z1383 91),(R Z5081 u84 84),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2361,Z6186,Z2361,Z2361⟩,⟨(R u121 Z2978 121),(R Z7058 u98 98),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z737,Z4184,(R (R Z7701 u30 30) u94 94),Z737⟩,⟨Z1641,Z5181,Z1641,Z1641⟩,⟨(R (R Z2487 u104 104) u108 108),(R (R Z6498 u30 30) u94 94),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨Z3219,Z7162,Z3219,Z3219⟩⟩,⟨⟨Z896,Z4420,Z7844,Z896⟩,⟨(R u101 Z1895 101),Z5494,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2664,(R Z6891 u98 98),Z2664,Z2664⟩,⟨Z3376,Z7281,Z3376,Z3376⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3385,Z7287,(R u1 Z7 1)⟩,⟨Z908,Z4444,Z908,Z908⟩,⟨(R u101 Z1901 101),(R Z5505 u120 120),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2673,Z6897,Z2673,Z2673⟩⟩,⟨⟨(R Z347 u72 72),Z3649,(R (R Z7438 u30 30) u94 94),(R Z347 u72 72)⟩,⟨Z1182,Z4650,Z1182,Z1182⟩,⟨(R Z2220 u108 108),(R Z5847 u120 120),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R Z2857 u120 120),(R (R (R Z6982 u30 30) u94 94) u98 98),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z565,Z3860,(R Z7543 u104 104),Z565⟩,⟨(R u91 Z1389 91),(R Z5086 u84 84),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2371,(R Z6202 u104 104),Z2371,Z2371⟩,⟨Z2999,(R (R Z7071 u30 30) u94 94),Z2999,Z2999⟩⟩,⟨⟨Z752,Z4204,(R (R (R Z7707 u30 30) u94 94) u104 104),Z752⟩,⟨Z1652,(R Z5187 u120 120),Z1652,Z1652⟩,⟨(R u121 Z2529 121),(R (R Z6510 u30 30) u94 94),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3245,Z7174,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3475,(R Z7333 u98 98),(R u65 Z32 65)⟩,⟨(R u91 Z979 91),Z4504,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1973 37),(R Z5689 u120 120),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u101 Z2729 101),Z6915,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z406,Z3726,Z7459,Z406⟩,⟨(R u8 Z1209 8),Z4682,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u44 Z2241 44),Z6032,(R u44 Z2241 44),(R u44 Z2241 44)⟩,⟨Z2876,(R Z7000 u98 98),Z2876,Z2876⟩⟩,⟨⟨(R Z639 u5 5),Z3886,(R (R Z7638 u30 30) u94 94),(R Z639 u5 5)⟩,⟨(R u91 Z1423 91),Z5109,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2403,Z6276,Z2403,Z2403⟩,⟨(R Z3101 u108 108),Z7092,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z772,(R Z4268 u84 84),(R (R Z7730 u30 30) u94 94),Z772⟩,⟨(R Z1734 u38 38),Z5296,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2574,(R Z6548 u98 98),Z2574,Z2574⟩,⟨Z3270,Z7199,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3539,(R Z7353 u98 98),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4544,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u57 Z2067 57),(R Z5770 u120 120),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R Z2778 u38 38),Z6934,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z478,Z3776,Z7483,Z478⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4720 u120 120),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2299,(R Z6064 u98 98),Z2299,Z2299⟩,⟨(R u121 Z2935 121),Z7024,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z676,Z4116,(R Z7661 u104 104),Z676⟩,⟨(R u27 Z1559 27),Z5136,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u44 Z2436 44),Z6344,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨(R u121 Z3149 121),(R (R Z7123 u30 30) u94 94),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u8 Z797 8),(R Z4308 u84 84),(R Z7764 u98 98),(R u8 Z797 8)⟩,⟨Z1814,(R Z5383 u84 84),Z1814,Z1814⟩,⟨Z2623,(R Z6610 u104 104),Z2623,Z2623⟩,⟨Z3291,Z7232,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u8 Z261 8),Z3613,Z7407,(R u8 Z261 8)⟩,⟨Z1140,Z4600,Z1140,Z1140⟩,⟨Z2162,Z5805,Z2162,Z2162⟩,⟨Z2813,Z6953,Z2813,Z2813⟩⟩,⟨⟨(R Z511 u66 66),Z3823,(R (R Z7516 u30 30) u94 94),(R Z511 u66 66)⟩,⟨Z1357,Z5064,Z1357,Z1357⟩,⟨Z2339,Z6124,Z2339,Z2339⟩,⟨(R u57 Z2951 57),(R (R Z7042 u30 30) u94 94),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z715,Z4158,(R (R (R Z7688 u30 30) u94 94) u98 98),Z715⟩,⟨(R u91 Z1598 91),(R Z5168 u120 120),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u44 Z2452 44),(R Z6456 u98 98),(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3195,Z7142,Z3195,Z3195⟩⟩,⟨⟨(R Z829 u72 72),Z4376,(R Z7811 u104 104),(R Z829 u72 72)⟩,⟨(R u37 Z1878 37),(R (R Z5412 u84 84) u120 120),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2653,Z6682,Z2653,Z2653⟩,⟨Z3319,(R Z7251 u98 98),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3415,Z7295,(R u1 Z15 1)⟩,⟨Z927,(R Z4456 u120 120),Z927,Z927⟩,⟨(R u101 Z1939 101),(R Z5555 u120 120),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2687,Z6901,Z2687,Z2687⟩⟩,⟨⟨Z352,Z3665,(R (R Z7442 u30 30) u94 94),Z352⟩,⟨Z1194,(R Z4659 u120 120),Z1194,Z1194⟩,⟨(R u44 Z2225 44),Z5851,(R u44 Z2225 44),(R u44 Z2225 44)⟩,⟨Z2863,(R (R Z6987 u30 30) u94 94),Z2863,Z2863⟩⟩,⟨⟨(R u68 Z596 68),Z3866,Z7554,(R u68 Z596 68)⟩,⟨(R u91 Z1393 91),Z5093,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2378,Z6222,Z2378,Z2378⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7077,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z757,Z4224,(R (R (R Z7711 u30 30) u94 94) u104 104),Z757⟩,⟨(R Z1656 u94 94),Z5191,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2544,(R (R Z6521 u30 30) u94 94),Z2544,Z2544⟩,⟨Z3257,Z7179,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3496,Z7339,(R u1 Z41 1)⟩,⟨Z1002,Z4516,Z1002,Z1002⟩,⟨(R u101 Z1997 101),(R Z5734 u120 120),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u101 Z2740 101),Z6920,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u1 Z417 1),Z3742,(R Z7465 u104 104),(R u1 Z417 1)⟩,⟨(R u8 Z1217 8),Z4690,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u44 Z2246 44),Z6040,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z2880,Z7005,Z2880,Z2880⟩⟩,⟨⟨Z648,Z4052,(R (R Z7642 u30 30) u94 94),Z648⟩,⟨(R u91 Z1430 91),Z5113,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2414,(R (R Z6306 u30 30) u94 94),Z2414,Z2414⟩,⟨(R u57 Z3106 57),Z7109,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z776,(R Z4280 u84 84),(R Z7737 u98 98),Z776⟩,⟨Z1765,(R Z5321 u84 84),Z1765,Z1765⟩,⟨Z2585,(R Z6558 u98 98),Z2585,Z2585⟩,⟨Z3274,(R Z7205 u98 98),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3566,Z7383,(R u65 Z129 65)⟩,⟨(R u21 Z1098 21),Z4552,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u121 Z2100 121),Z5780,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2797,(R Z6938 u104 104),Z2797,Z2797⟩⟩,⟨⟨Z485,Z3786,(R (R Z7501 u30 30) u94 94),Z485⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4728,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2311 101),(R Z6072 u104 104),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2939 121),Z7028,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z684,Z4124,(R Z7665 u104 104),Z684⟩,⟨(R u27 Z1566 27),Z5145,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u44 Z2440 44),(R (R Z6360 u30 30) u94 94),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3160,(R (R Z7127 u30 30) u94 94),Z3160,Z3160⟩⟩,⟨⟨Z807,Z4330,(R Z7772 u104 104),Z807⟩,⟨Z1819,(R Z5390 u84 84),Z1819,Z1819⟩,⟨Z2632,(R Z6620 u104 104),Z2632,Z2632⟩,⟨Z3297,Z7236,Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u72 72),Z3619,(R (R Z7423 u30 30) u94 94),(R (R Z295 u66 66) u72 72)⟩,⟨(R (R Z1146 u85 85) u94 94),Z4612,(R (R Z1146 u85 85) u94 94),(R (R Z1146 u85 85) u94 94)⟩,⟨(R Z2168 u98 98),Z5818,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨Z2827,Z6957,Z2827,Z2827⟩⟩,⟨⟨(R u27 Z528 27),Z3828,(R (R Z7520 u30 30) u94 94),(R u27 Z528 27)⟩,⟨(R u27 Z1371 27),(R Z5069 u120 120),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2348,Z6134,Z2348,Z2348⟩,⟨(R u57 Z2955 57),Z7048,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z722 u94 94),Z4166,(R (R (R Z7693 u30 30) u94 94) u98 98),(R Z722 u94 94)⟩,⟨(R Z1627 u30 30),(R Z5174 u120 120),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨Z2465,Z6472,Z2465,Z2465⟩,⟨Z3205,(R Z7147 u104 104),Z3205,Z3205⟩⟩,⟨⟨(R u65 Z859 65),Z4396,(R Z7815 u104 104),(R u65 Z859 65)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5457,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2657,Z6708,Z2657,Z2657⟩,⟨Z3327,Z7263,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3441,Z7305,(R u65 Z24 65)⟩,⟨(R (R Z935 u66 66) u84 84),Z4472,(R (R Z935 u66 66) u84 84),(R (R Z935 u66 66) u84 84)⟩,⟨(R u37 Z1959 37),(R Z5583 u120 120),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R (R Z2699 u84 84) u120 120),(R (R Z6906 u30 30) u94 94),(R (R Z2699 u84 84) u120 120),(R (R Z2699 u84 84) u120 120)⟩⟩,⟨⟨(R u8 Z361 8),Z3689,(R Z7447 u98 98),(R u8 Z361 8)⟩,⟨(R Z1198 u85 85),Z4666,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u44 Z2230 44),(R Z5863 u120 120),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨Z2868,(R (R Z6991 u30 30) u94 94),Z2868,Z2868⟩⟩,⟨⟨(R u68 Z608 68),Z3875,Z7559,(R u68 Z608 68)⟩,⟨(R u27 Z1397 27),Z5099,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2382,Z6248,Z2382,Z2382⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7083,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z761,(R Z4240 u120 120),(R (R Z7721 u30 30) u94 94),Z761⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z5204 u84 84) u120 120),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2558,(R (R Z6526 u30 30) u94 94),Z2558,Z2558⟩,⟨Z3262,Z7188,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3512,(R (R (R Z7343 u30 30) u94 94) u98 98),(R u1 Z45 1)⟩,⟨(R Z1013 u4 4),Z4528,(R Z1013 u4 4),(R Z1013 u4 4)⟩,⟨(R Z2009 u104 104),(R Z5739 u120 120),(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨Z2758,(R Z6924 u104 104),Z2758,Z2758⟩⟩,⟨⟨(R u65 Z443 65),Z3749,Z7475,(R u65 Z443 65)⟩,⟨(R u8 Z1221 8),Z4698,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2276,Z6048,Z2276,Z2276⟩,⟨(R u57 Z2915 57),(R Z7010 u104 104),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z666,Z4080,(R Z7647 u98 98),Z666⟩,⟨(R Z1470 u30 30),(R Z5123 u120 120),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2427,(R Z6318 u104 104),Z2427,Z2427⟩,⟨(R u57 Z3124 57),Z7114,(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z783,(R Z4290 u84 84),(R (R Z7745 u98 98) u104 104),Z783⟩,⟨Z1788,(R Z5354 u84 84),Z1788,Z1788⟩,⟨(R Z2592 u98 98),(R Z6568 u98 98),(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3278,Z7211,Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u66 66) 68) u72 72),Z3574,Z7395,(R (R u68 (R Z189 u66 66) 68) u72 72)⟩,⟨(R u21 Z1105 21),(R Z4574 u120 120),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z2112,(R Z5792 u120 120),Z2112,Z2112⟩,⟨(R Z2802 u120 120),Z6943,(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨Z495,Z3810,Z7506,Z495⟩,⟨(R Z1329 u30 30),Z5021,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u101 Z2320 101),Z6086,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2943 121),Z7032,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z699,Z4136,Z7675,Z699⟩,⟨(R u91 Z1584 91),Z5157,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2444,(R Z6372 u104 104),Z2444,Z2444⟩,⟨Z3179,(R Z7132 u98 98),Z3179,Z3179⟩⟩,⟨⟨Z815,Z4346,Z7787,Z815⟩,⟨Z1824,(R (R Z5399 u84 84) u120 120),Z1824,Z1824⟩,⟨Z2644,Z6656,Z2644,Z2644⟩,⟨Z3306,(R (R (R Z7240 u30 30) u94 94) u104 104),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u8 Z305 8),Z3635,Z7428,(R u8 Z305 8)⟩,⟨Z1158,Z4624,Z1158,Z1158⟩,⟨(R u44 Z2175 44),(R Z5824 u120 120),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨Z2832,Z6973,Z2832,Z2832⟩⟩,⟨⟨(R u91 Z546 91),Z3833,(R Z7525 u98 98),(R u91 Z546 91)⟩,⟨(R u91 Z1380 91),(R Z5074 u84 84),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2355 u38 38),Z6146,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u121 Z2975 121),Z7054,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z728,Z4178,(R (R (R Z7697 u30 30) u94 94) u104 104),Z728⟩,⟨Z1631,Z5178,Z1631,Z1631⟩,⟨(R (R Z2483 u104 104) u108 108),Z6490,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨(R Z3209 u94 94),Z7159,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z883,(R Z4408 u120 120),Z7837,Z883⟩,⟨(R u101 Z1892 101),(R Z5490 u120 120),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2661,Z6887,Z2661,Z2661⟩,⟨Z3372,(R Z7270 u104 104),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3447,Z7314,(R u65 Z28 65)⟩,⟨(R u27 Z945 27),Z4490,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1969 37),(R Z5639 u120 120),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u37 Z2714 37),Z6911,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u8 Z368 8),Z3694,(R Z7451 u98 98),(R u8 Z368 8)⟩,⟨(R u8 Z1204 8),Z4674,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u44 Z2235 44),(R Z5871 u120 120),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨Z2872,(R Z6996 u98 98),Z2872,Z2872⟩⟩,⟨⟨Z622,Z3881,(R (R (R Z7633 u30 30) u94 94) u98 98),Z622⟩,⟨(R u27 Z1401 27),Z5105,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2389,(R Z6262 u104 104),Z2389,Z2389⟩,⟨Z3089,(R Z7087 u104 104),Z3089,Z3089⟩⟩,⟨⟨Z766,Z4252,(R (R Z7725 u30 30) u94 94),Z766⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5283,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2564,(R Z6534 u98 98),Z2564,Z2564⟩,⟨Z3266,(R Z7194 u104 104),Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R Z113 u4 4),Z3521,(R (R Z7349 u30 30) u94 94),(R Z113 u4 4)⟩,⟨(R u21 Z1053 21),(R Z4538 u120 120),(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨(R u8 Z2030 8),Z5750,(R u8 Z2030 8),(R u8 Z2030 8)⟩,⟨Z2771,Z6929,Z2771,Z2771⟩⟩,⟨⟨Z465,Z3754,Z7479,Z465⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),(R Z4710 u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,⟨(R u37 Z2285 37),(R (R Z6060 u30 30) u94 94),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2931 121),(R Z7014 u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z671,Z4098,Z7655,Z671⟩,⟨(R (R Z1498 u85 85) u94 94),Z5131,(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨Z2432,Z6329,Z2432,Z2432⟩,⟨(R u121 Z3138 121),(R (R (R Z7118 u30 30) u94 94) u98 98),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u8 Z791 8),(R (R Z4298 u84 84) u120 120),(R Z7758 u98 98),(R u8 Z791 8)⟩,⟨Z1801,(R Z5377 u84 84),Z1801,Z1801⟩,⟨Z2606,Z6584,Z2606,Z2606⟩,⟨Z3282,(R (R Z7227 u30 30) u94 94),Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3589,Z7402,(R u101 (R u65 Z227 65) 101)⟩,⟨Z1114,Z4592,Z1114,Z1114⟩,⟨(R u44 Z2132 44),Z5797,(R u44 Z2132 44),(R u44 Z2132 44)⟩,⟨Z2806,(R (R Z6948 u30 30) u94 94),Z2806,Z2806⟩⟩,⟨⟨(R Z506 u66 66),Z3816,Z7510,(R Z506 u66 66)⟩,⟨Z1353,Z5033,Z1353,Z1353⟩,⟨Z2330,Z6096,Z2330,Z2330⟩,⟨(R u57 Z2947 57),Z7036,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z706,Z4148,Z7680,Z706⟩,⟨(R u91 Z1591 91),Z5162,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u44 Z2448 44),Z6396,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨(R Z3184 u30 30),(R Z7137 u104 104),(R Z3184 u30 30),(R Z3184 u30 30)⟩⟩,⟨⟨(R Z824 u72 72),Z4360,(R Z7805 u104 104),(R Z824 u72 72)⟩,⟨(R u44 Z1832 44),(R (R Z5404 u84 84) u120 120),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2648,Z6666,Z2648,Z2648⟩,⟨(R Z3314 u120 120),(R (R Z7245 u30 30) u94 94),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩,⟨⟨⟨Z319,Z3642,Z7432,Z319⟩,⟨(R u21 Z1164 21),Z4638,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2211,(R Z5839 u120 120),Z2211,Z2211⟩,⟨(R Z2853 u120 120),Z6978,(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨(R u91 Z555 91),Z3841,Z7536,(R u91 Z555 91)⟩,⟨(R u91 Z1384 91),(R Z5082 u84 84),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2366,Z6188,Z2366,Z2366⟩,⟨(R u121 Z2979 121),(R Z7060 u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z739,Z4188,(R (R Z7702 u30 30) u94 94),Z739⟩,⟨Z1642,Z5182,Z1642,Z1642⟩,⟨(R u57 Z2490 57),(R (R (R Z6501 u30 30) u94 94) u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3233,Z7163,Z3233,Z3233⟩⟩,⟨⟨Z898,Z4424,Z7846,Z898⟩,⟨(R u101 Z1896 101),Z5496,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2665,Z6892,Z2665,Z2665⟩,⟨Z3378,Z7282,Z3378,Z3378⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42847 ok42847)
