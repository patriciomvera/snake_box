import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1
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
private def s36264 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178785) (lf 8191093043734633545754) (lf 57349)) (node (lf 1297089473536032792) (lf 125355869429860) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 1728707) (lf 7379454319987958022172) (lf 1728707) (lf 1728707)) (node (lf 1099008066820260004) (lf 1071955127135223822) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 7305658333200028598407) (lf 3277151) (lf 9445624781828193304636) (lf 7305658333200028598407)) (node (lf 101166412513416) (lf 1008913531800387648) (lf 101166412513416) (lf 101166412513416)) (node (lf 1695943) (lf 8264952079822667284510) (lf 1695943) (lf 1695943)) (node (lf 110621361574202983892762670) (lf 1071964475467087940) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 83418980732527781374738436) (lf 125353990381668) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 93696104730989123072213014) (lf 1035953267949748324) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14430150809) (lf 963880282963492936) (lf 14430150809) (lf 14430150809)) (node (lf 16712114361) (lf 8117306057544056471560) (lf 16712114361) (lf 16712114361))) (node (node (lf 8043492070650799079562) (lf 1144021518205829148) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 139101174472891) (lf 138550009004156) (lf 139101174472891) (lf 139101174472891)) (node (lf 69825498701911) (lf 9150620998433449492552) (lf 69825498701911) (lf 69825498701911)) (node (lf 70927023841401) (lf 8117450176030667472910) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 1138823) (lf 3326257) (lf 8707755000186771390490) (lf 1138823)) (node (lf 99517145063587) (lf 1026916381881040942) (lf 99517145063587) (lf 99517145063587)) (node (lf 98530627489893313900199942) (lf 1135001674567352348) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6913040425) (lf 1071955127537877012) (lf 6913040425) (lf 6913040425))) (node (node (lf 92919001391241) (lf 3359091) (lf 8191345268403510935620) (lf 92919001391241)) (node (lf 909359) (lf 1008916280780783688) (lf 909359) (lf 909359)) (node (lf 123159128375440) (lf 1135001675372658728) (lf 123159128375440) (lf 123159128375440)) (node (lf 1007699) (lf 1112518865097424988) (lf 1007699) (lf 1007699))) (node (node (lf 7822122132367603810436) (lf 810731505138958360) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1515577) (lf 1144050654123114616) (lf 1515577) (lf 1515577)) (node (lf 16711753881) (lf 1144037462198173792) (lf 16711753881) (lf 16711753881)) (node (lf 16846250171) (lf 8781532959386884407304) (lf 16846250171) (lf 16846250171))) (node (node (lf 499741) (lf 1008913529518686238) (lf 499741) (lf 499741)) (node (lf 7084401006900703232156) (lf 1135017066924834888) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 140202699579551) (lf 666607515064238088) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304359002305) (lf 9445732842930482954254) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 172037) (lf 3326269) (lf 8707709969688055742500) (lf 172037)) (node (lf 8412526040113556504708) (lf 1008905281906409524) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1477220814650114056) (lf 8412616103305648078876) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 893035) (lf 846766893926080548) (lf 893035) (lf 893035))) (node (node (lf 1171471) (lf 3539325) (lf 9445732873716808532038) (lf 1171471)) (node (lf 20401471528) (lf 1026937272601968724) (lf 20401471528) (lf 20401471528)) (node (lf 12544308438262509879316) (lf 8486403086197690269736) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1728691) (lf 5682236760618164142088) (lf 1728691) (lf 1728691))) (node (node (lf 14429708439) (lf 1134990678310223896) (lf 14429708439) (lf 14429708439)) (node (lf 16711688377) (lf 1008892088102420508) (lf 16711688377) (lf 16711688377)) (node (lf 14967087323) (lf 9371846805035894243374) (lf 14967087323) (lf 14967087323)) (node (lf 139105067180253) (lf 9445804897225986129928) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 6375596059) (lf 864783496760524840) (lf 6375596059) (lf 6375596059)) (node (lf 12953575611) (lf 6198808653873847435288) (lf 12953575611) (lf 12953575611)) (node (lf 1843423) (lf 999873890375589896) (lf 1843423) (lf 1843423)) (node (lf 3416479) (lf 8191093040436098662420) (lf 3416479) (lf 3416479)))) (node (node (node (lf 2617319431) (lf 3244363) (lf 9445723847825856102436) (lf 2617319431)) (node (lf 8486285992611741450374) (lf 954870335869190202) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1794255) (lf 774711505487986718) (lf 1794255) (lf 1794255)) (node (lf 200119438647396) (lf 1112518862949941308) (lf 200119438647396) (lf 200119438647396))) (node (node (lf 1543675923) (lf 11543904395) (lf 1543675923) (lf 1543675923)) (node (lf 93091568025198314593337364) (lf 1117010364661170262) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134705007206549) (lf 900815594529030190) (lf 134705007206549) (lf 134705007206549)) (node (lf 16980549845) (lf 8191020976244990836744) (lf 16980549845) (lf 16980549845))) (node (node (lf 828746454143238280) (lf 878307490923020316) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1548349) (lf 1026913083681701928) (lf 1548349) (lf 1548349)) (node (lf 12839366271999406669852) (lf 8265042170506912530496) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 9445872510601273245884) (lf 8781343811501069385742) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 999903581552427150) (lf 1135014319756378152) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 8657575997) (lf 8412499007516312977432) (lf 8657575997) (lf 8657575997)) (node (lf 1876069) (lf 1112470481350590478) (lf 1876069) (lf 1876069)) (node (lf 3162383) (lf 8117459186528457113620) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 155655) (lf 3195173) (lf 7231970438291049119770) (lf 155655)) (node (lf 11208532131) (lf 136350985707640) (lf 11208532131) (lf 11208532131)) (node (lf 55530236715013) (lf 8486258964412544385052) (lf 55530236715013) (lf 55530236715013)) (node (lf 1892455) (lf 1112473780288176148) (lf 1892455) (lf 1892455))) (node (node (lf 9740205143286557491204) (lf 3514795) (lf 9445723861019995635772) (lf 9740205143286557491204)) (node (lf 163834346553390) (lf 1035935129564659776) (lf 163834346553390) (lf 163834346553390)) (node (lf 14966972615) (lf 9371846796239801221150) (lf 14966972615) (lf 14966972615)) (node (lf 17114718439) (lf 1153057307447263300) (lf 17114718439) (lf 17114718439))) (node (node (lf 99516339626131) (lf 136349106659448) (lf 99516339626131) (lf 99516339626131)) (node (lf 1515671) (lf 1135032459752079460) (lf 1515671) (lf 1515671)) (node (lf 16711868617) (lf 1135017068803883080) (lf 16711868617) (lf 16711868617)) (node (lf 8523849851) (lf 9445471630853560107016) (lf 8523849851) (lf 8523849851))) (node (node (lf 1286173) (lf 810734803673841694) (lf 1286173) (lf 1286173)) (node (lf 139100906021037) (lf 1144009972528431150) (lf 139100906021037) (lf 139100906021037)) (node (lf 69825364418591) (lf 9298276022413756923988) (lf 69825364418591) (lf 69825364418591)) (node (lf 70927023808577) (lf 9445615749340171108366) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 1204363) (lf 3506485) (lf 8707854079378573721626) (lf 1204363)) (node (lf 99517413531813) (lf 1116988374428614702) (lf 99517413531813) (lf 99517413531813)) (node (lf 127008023060679) (lf 7084360458003596869660) (lf 127008023060679) (lf 127008023060679)) (node (lf 8121000009) (lf 1153057304226037780) (lf 8121000009) (lf 8121000009))) (node (node (lf 6198790635083801870468) (lf 3252619) (lf 8707863109667572662340) (lf 6198790635083801870468)) (node (lf 7449468943) (lf 1035937878545055816) (lf 7449468943) (lf 7449468943)) (node (lf 14295916691) (lf 8412499016312405999656) (lf 14295916691) (lf 14295916691)) (node (lf 2056437) (lf 1062971569863491678) (lf 2056437) (lf 2056437))) (node (node (lf 7822230220957885309060) (lf 900827138058944536) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 8120639541) (lf 702645114417414168) (lf 8120639541) (lf 8120639541)) (node (lf 1117010369560772760) (lf 1144050656337707128) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 70926889607261) (lf 8707754990291166740488) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 6241361941) (lf 1035935127282958366) (lf 6241361941) (lf 6241361941)) (node (lf 9298010295745849426076) (lf 1008923973939626070) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 9371954918371161129118) (lf 806229004821676040) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 141304358772929) (lf 6051225691885624573972) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 4630683653) (lf 3195205) (lf 8191237164420267802660) (lf 4630683653)) (node (lf 6912548903) (lf 1035926879670681652) (lf 6912548903) (lf 6912548903)) (node (lf 1646791) (lf 9371846795140289593372) (lf 1646791) (lf 1646791)) (node (lf 876643) (lf 999889283538378788) (lf 876643) (lf 876643))) (node (node (lf 1216014783430770703) (lf 3441023) (lf 8707863122861712195676) (lf 1216014783430770703)) (node (lf 1466419) (lf 1117009265149542484) (lf 1466419) (lf 1466419)) (node (lf 14295916741) (lf 9298113868637915480104) (lf 14295916741) (lf 14295916741)) (node (lf 8121131093) (lf 7305550239107557474312) (lf 8121131093) (lf 8121131093))) (node (node (lf 1677910037) (lf 711654512359882780) (lf 1677910037) (lf 1677910037)) (node (lf 9150449853405299277976) (lf 1134992877669023772) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 14967070931) (lf 9150611976940543574062) (lf 14967070931) (lf 14967070931)) (node (lf 141304224719069) (lf 7231790287708884205582) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 6375596047) (lf 954855489308098600) (lf 6375596047) (lf 6375596047)) (node (lf 12819325103) (lf 8264843990133075312664) (lf 12819325103) (lf 12819325103)) (node (lf 17248821469) (lf 1062947927477813256) (lf 17248821469) (lf 17248821469)) (node (lf 3178761) (lf 7231970434992514236436) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4764852231) (lf 3424597) (lf 8781713118765142343716) (lf 4764852231)) (node (lf 2751782921) (lf 1026922978950807610) (lf 2751782921) (lf 2751782921)) (node (lf 1925315) (lf 8412471989217083588638) (lf 1925315) (lf 1925315)) (node (lf 16980484325) (lf 1153057306910392380) (lf 16980484325) (lf 16980484325))) (node (node (lf 10134659219) (lf 107214464483380) (lf 10134659219) (lf 10134659219)) (node (lf 101716973625493) (lf 1144031962425442390) (lf 101716973625493) (lf 101716973625493)) (node (lf 12618104422856248672278) (lf 837768498280611892) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16443416757) (lf 6051225685288554807304) (lf 16443416757) (lf 16443416757))) (node (node (lf 10404368998033204142098) (lf 954870333855924252) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 33539064504349) (lf 1144006673993547816) (lf 33539064504349) (lf 33539064504349)) (node (lf 121510733455517) (lf 8412724209487914467392) (lf 121510733455517) (lf 121510733455517)) (node (lf 115457138711704186634747998) (lf 8117306060842591354894) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 6509813789) (lf 98967590363188) (lf 6509813789) (lf 6509813789)) (node (lf 106115624304824) (lf 9150611964845915668504) (lf 106115624304824) (lf 106115624304824)) (node (lf 7315693605) (lf 806234502782550030) (lf 7315693605) (lf 7315693605)) (node (lf 3293455) (lf 8191345242015231868948) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 548883) (lf 3162411) (lf 8781496940485470027802) (lf 548883)) (node (lf 55528894308389) (lf 139649520590974) (lf 55528894308389) (lf 55528894308389)) (node (lf 1026937276696404162) (lf 810742501396086812) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 131407143297191) (lf 882803943187972116) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 84122371432583) (lf 3244397) (lf 8781713131959281877052) (lf 84122371432583)) (node (lf 15839109284) (lf 1135014321366990912) (lf 15839109284) (lf 15839109284)) (node (lf 14966972559) (lf 864785697729937448) (lf 14966972559) (lf 14966972559)) (node (lf 9372022478413690945710) (lf 1071965574978715718) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 117108525703317) (lf 139647641542782) (lf 117108525703317) (lf 117108525703317)) (node (lf 1466519) (lf 1117019160754192486) (lf 1466519) (lf 1466519)) (node (lf 16711950549) (lf 1117009267364134996) (lf 16711950549) (lf 16711950549)) (node (lf 8255266875) (lf 8191201120230085984264) (lf 8255266875) (lf 8255266875))) (node (node (lf 6241361947) (lf 878307491057238046) (lf 6241361947) (lf 6241361947)) (node (lf 139101174472885) (lf 900825488254632000) (lf 139101174472885) (lf 139101174472885)) (node (lf 105785658228184424664121374) (lf 9298276029010826690656) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 70926889394241) (lf 8781541969884674048014) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 1597587) (lf 3424567) (lf 8781650062872800903194) (lf 1597587)) (node (lf 125905424130181) (lf 878304193998700596) (lf 125905424130181) (lf 125905424130181)) (node (lf 7896134315035445444742) (lf 9297996768450533867548) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1621361843396968520) (lf 891797393312735258) (lf 1621361843396968520) (lf 1621361843396968520))) (node (node (lf 7379454317793767399558) (lf 3449251) (lf 9445795923012080205892) (lf 7379454317793767399558)) (node (lf 104465350049934) (lf 1135017070347386952) (lf 104465350049934) (lf 104465350049934)) (node (lf 1744981) (lf 8264952085320225423400) (lf 1744981) (lf 1744981)) (node (lf 2056439) (lf 1153043562411065438) (lf 2056439) (lf 2056439))) (node (node (lf 5838725143) (lf 1008889888743620632) (lf 5838725143) (lf 5838725143)) (node (lf 8120639529) (lf 1116976280136253464) (lf 8120639529) (lf 8120639529)) (node (lf 6376104027) (lf 7379562416274619760686) (lf 6376104027) (lf 6376104027)) (node (lf 70926889361469) (lf 8707854069482969071624) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 121508719730843) (lf 1144001176099864606) (lf 121508719730843) (lf 121508719730843)) (node (lf 4362592287) (lf 1135030261064368224) (lf 4362592287) (lf 4362592287)) (node (lf 70925010329693) (lf 846751500763291656) (lf 70925010329693) (lf 70925010329693)) (node (lf 17249050817) (lf 8117261028144852451348) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 13221568645) (lf 3342661) (lf 8117459195324550135844) (lf 13221568645)) (node (lf 11745435815) (lf 1135006071473012788) (lf 11745435815) (lf 11745435815)) (node (lf 13490495625) (lf 9150593952646429409308) (lf 13490495625) (lf 13490495625)) (node (lf 16040943843) (lf 1071955128611618852) (lf 16040943843) (lf 16040943843))) (node (node (lf 96217938911367) (lf 107212585435160) (lf 9445795936206219739228) (lf 96217938911367)) (node (lf 417811) (lf 1144030862913814612) (lf 417811) (lf 417811)) (node (lf 14832804037) (lf 9298167911833444024360) (lf 14832804037) (lf 14832804037)) (node (lf 8389566517) (lf 8781289765007005958152) (lf 8389566517) (lf 8389566517))) (node (node (lf 3825410057) (lf 94568470110236) (lf 3825410057) (lf 3825410057)) (node (lf 8254873627) (lf 963857191340261406) (lf 8254873627) (lf 8254873627)) (node (lf 16846119067) (lf 9298194936729743179822) (lf 16846119067) (lf 16846119067)) (node (lf 139104664527069) (lf 8707529813608332689422) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 105014032031887) (lf 1008913530189774888) (lf 105014032031887) (lf 105014032031887)) (node (lf 17114325167) (lf 6420223625954293252120) (lf 17114325167) (lf 17114325167)) (node (lf 6913040483) (lf 1071955126732570632) (lf 6913040483) (lf 6913040483)) (node (lf 3293449) (lf 8781496937186935144468) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10134560903) (lf 3424599) (lf 8117450201319434911804) (lf 10134560903)) (node (lf 466985) (lf 1116999922454822970) (lf 466985) (lf 466985)) (node (lf 1053962173398139018) (lf 1026915283644481566) (lf 1053962173398139018) (lf 1053962173398139018)) (node (lf 1135037413930598572) (lf 990899682174271556) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 14161240211) (lf 109960827592776) (lf 14161240211) (lf 14161240211)) (node (lf 134702322458773) (lf 1035951068926492768) (lf 134702322458773) (lf 134702322458773)) (node (lf 14430134471) (lf 864793394579767354) (lf 14430134471) (lf 14430134471)) (node (lf 974935) (lf 8117261021547782684680) (lf 974935) (lf 974935))) (node (node (lf 87421711769747) (lf 1026927927893983260) (lf 87421711769747) (lf 87421711769747)) (node (lf 68723839311925) (lf 105564660170816) (lf 68723839311925) (lf 68723839311925)) (node (lf 139103322218653) (lf 9298113886230101524552) (lf 139103322218653) (lf 139103322218653)) (node (lf 141304358887647) (lf 9445471634152094990350) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 4362313753) (lf 105564660129856) (lf 4362313753) (lf 4362313753)) (node (lf 140750441922744) (lf 7895918118056491204636) (lf 140750441922744) (lf 140750441922744)) (node (lf 130307497681093) (lf 891811142040076302) (lf 130307497681093) (lf 130307497681093)) (node (lf 3227927) (lf 8707863083279293595668) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 1138821) (lf 3178801) (lf 8707745992987516633114) (lf 1138821)) (node (lf 88255274414891845003001860) (lf 954870335063883822) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1026937276495052932) (lf 954857689472204828) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1108016365720617126) (lf 1112510064172433428) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 110512261111943) (lf 3211631) (lf 8191246189211708604484) (lf 110512261111943)) (node (lf 1433647) (lf 954873085252239432) (lf 1433647) (lf 1433647)) (node (lf 1695889) (lf 1008900885806055464) (lf 1695889) (lf 1695889)) (node (lf 2105581) (lf 1153057307581481030) (lf 2105581) (lf 2105581))) (node (node (lf 117108525670533) (lf 711652313336627224) (lf 117108525670533) (lf 117108525670533)) (node (lf 1368215) (lf 1144040758518464614) (lf 1368215) (lf 1368215)) (node (lf 16711852185) (lf 1117010366875762774) (lf 16711852185) (lf 16711852185)) (node (lf 16980598971) (lf 7305793433487435923464) (lf 16980598971) (lf 16980598971))) (node (node (lf 6241361947) (lf 954870333990141982) (lf 6241361947) (lf 6241361947)) (node (lf 103915996946589) (lf 1144019868133081152) (lf 103915996946589) (lf 103915996946589)) (node (lf 140202833862815) (lf 135802302988339) (lf 140202833862815) (lf 140202833862815)) (node (lf 14167680481138641207360) (lf 8781641049076476379150) (lf 14167680481138641207360) (lf 14167680481138641207360)))) (node (node (node (lf 73733) (lf 3391803) (lf 9445804907121590779930) (lf 73733)) (node (lf 6641602578041397330052) (lf 900827139937992756) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4899528773) (lf 9150449837458353291292) (lf 4899528773) (lf 4899528773)) (node (lf 1925227) (lf 1071955127940530202) (lf 1925227) (lf 1925227))) (node (node (lf 17985404932) (lf 3375485) (lf 8781641079862801956934) (lf 17985404932)) (node (lf 1071961176664227982) (lf 963886877818667092) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 51132995510293) (lf 9298023796645367906344) (lf 51132995510293) (lf 51132995510293)) (node (lf 2056403) (lf 1153051258992459884) (lf 2056403) (lf 2056403))) (node (node (lf 10268893319) (lf 1035911486507892760) (lf 10268893319) (lf 10268893319)) (node (lf 12416622745) (lf 864776900026302492) (lf 12416622745) (lf 12416622745)) (node (lf 8255168603) (lf 8412616113201252728878) (lf 8255168603) (lf 8255168603)) (node (lf 114852675792889672121417788) (lf 8781650052977196253192) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 120958896808090) (lf 783718703467708456) (lf 120958896808090) (lf 120958896808090)) (node (lf 8523341883) (lf 1135043455203901560) (lf 8523341883) (lf 8523341883)) (node (lf 1585337444088922204) (lf 1112497968739041288) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 9482770506747171569856) (lf 6936714443421567451156) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 882795696851320965) (lf 3293511) (lf 9445624768634053771300) (lf 882795696851320965)) (node (lf 15503515811) (lf 864793392365174842) (lf 15503515811) (lf 15503515811)) (node (lf 876623) (lf 9150620974244193681436) (lf 876623) (lf 876623)) (node (lf 1639378441399517284) (lf 999902483382517820) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 7600842271574514024582) (lf 86871083409438) (lf 9445804944504986124382) (lf 7600842271574514024582)) (node (lf 1466515) (lf 1026938372113596502) (lf 1466515) (lf 1466515)) (node (lf 14295802005) (lf 9150620980841263448104) (lf 14295802005) (lf 14295802005)) (node (lf 16712114405) (lf 6936642379230459625480) (lf 16712114405) (lf 16712114405))) (node (node (lf 101715094446217) (lf 878300893853155356) (lf 101715094446217) (lf 101715094446217)) (node (lf 1126004373065261234) (lf 783718703803252776) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 68725987057749) (lf 8412724202890844700724) (lf 68725987057749) (lf 68725987057749)) (node (lf 9445872513900345131228) (lf 7231817309306648477710) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 855771350710796430) (lf 1035935127954047016) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 532543) (lf 9150341748868272947224) (lf 532543) (lf 532543)) (node (lf 15369789603) (lf 1152996279988445192) (lf 15369789603) (lf 15369789603)) (node (lf 3244301) (lf 8191237155624174780436) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11208351879) (lf 3293533) (lf 9445615774628938547260) (lf 11208351879)) (node (lf 828755251310133384) (lf 954868683447631936) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 5302181903) (lf 7379481342685233922078) (lf 5302181903) (lf 5302181903)) (node (lf 13503584176538450182190) (lf 999906877402497092) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 46731190542357) (lf 117660831580246) (lf 46731190542357) (lf 46731190542357)) (node (lf 9002839869819446395028) (lf 1135030260728823904) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798001593970114710) (lf 1144016571477246010) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023639) (lf 9445426594857286320136) (lf 2023639) (lf 2023639))) (node (node (lf 120407194820755) (lf 1116999920441557020) (lf 120407194820755) (lf 120407194820755)) (node (lf 11658900736126696767516) (lf 123156846215264) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 1135030266232520860) (lf 9371954905720602493000) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 9445881521099734106302) (lf 8707709957593427836942) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1297071879068287000) (lf 116559776407636) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 581699) (lf 9371657643955939688476) (lf 581699) (lf 581699)) (node (lf 134706081079461) (lf 1062927584633184270) (lf 134706081079461) (lf 134706081079461)) (node (lf 3195163) (lf 9445795896623801139220) (lf 3195163) (lf 3195163)))))) (node (node (node (node (node (lf 155653) (lf 3211553) (lf 8707601877799440515098) (lf 155653)) (node (lf 1335331) (lf 125357413204068) (lf 1335331) (lf 1335331)) (node (lf 1859779) (lf 7822176177757792567324) (lf 1859779) (lf 1859779)) (node (lf 1062975421309026468) (lf 1071934784626606094) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 1122313) (lf 3318163) (lf 8191345264005464424508) (lf 1122313)) (node (lf 101166412497032) (lf 1026926277485690944) (lf 101166412497032) (lf 101166412497032)) (node (lf 1827023) (lf 8412526032412612132894) (lf 1827023) (lf 1827023)) (node (lf 16040943847) (lf 1153029265336860723) (lf 16040943847) (lf 16040943847))) (node (node (lf 83418980840616371454885892) (lf 125357412974692) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1515699) (lf 1035953271707844708) (lf 1515699) (lf 1515699)) (node (lf 15101255881) (lf 1026930677746794568) (lf 15101255881) (lf 15101255881)) (node (lf 17249018041) (lf 8191093033839028895752) (lf 17249018041) (lf 17249018041))) (node (node (lf 8043618172539944263818) (lf 756691608145297438) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 103916399665325) (lf 139649520631934) (lf 103916399665325) (lf 103916399665325)) (node (lf 53332690001951) (lf 9371981927318366765128) (lf 53332690001951) (lf 53332690001951)) (node (lf 70927023841377) (lf 8191237152325639897102) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 1204359) (lf 3375413) (lf 8781541976481743814682) (lf 1204359)) (node (lf 125905424130211) (lf 1026927929101942830) (lf 125905424130211) (lf 125905424130211)) (node (lf 98531217785703672605851654) (lf 1144008873822109724) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8121016393) (lf 1071938083161489428) (lf 8121016393) (lf 8121016393))) (node (node (lf 110511187435657) (lf 3391859) (lf 8707854102468317904964) (lf 110511187435657)) (node (lf 7449468967) (lf 1026930675532202056) (lf 7449468967) (lf 7449468967)) (node (lf 5839167571) (lf 1144008874627416104) (lf 5839167571) (lf 5839167571)) (node (lf 1007667) (lf 1071977664975962163) (lf 1007667) (lf 1007667))) (node (node (lf 7822230220957885309074) (lf 864774700667502616) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 4362543157) (lf 1144050657881211000) (lf 4362543157) (lf 4362543157)) (node (lf 1117015867253227720) (lf 1035953270164340836) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 16846119099) (lf 9445615746041636225032) (lf 16846119099) (lf 16846119099))) (node (node (lf 761885) (lf 1026907585788018718) (lf 761885) (lf 761885)) (node (lf 9298023808194401697964) (lf 1144024266179592264) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 9371954918371161194702) (lf 806225706286743560) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 17249067257) (lf 8781713106670514438158) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 303109) (lf 3350935) (lf 9445579732637779984420) (lf 303109)) (node (lf 8412526040113757855876) (lf 1008913530995081268) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 13490512069) (lf 8486403079600620503068) (lf 13490512069) (lf 13490512069)) (node (lf 7449960547) (lf 882803944261713956) (lf 7449960547) (lf 7449960547))) (node (node (lf 1215997190170861574) (lf 3359103) (lf 8781713137456840015942) (lf 1215997190170861574)) (node (lf 20401618990) (lf 1026937276360065108) (lf 20401618990) (lf 20401618990)) (node (lf 12544308434414017740820) (lf 9150485872852442087464) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 9224480056518695862450) (lf 6051171642093026263048) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14429642887) (lf 1135014318682636312) (lf 14429642887) (lf 14429642887)) (node (lf 12416524441) (lf 1026906486611935260) (lf 12416524441) (lf 12416524441)) (node (lf 14832853203) (lf 8412724199592309817390) (lf 14832853203) (lf 14832853203)) (node (lf 139105067180221) (lf 5682263785514463297550) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 2080563215) (lf 878307491728326696) (lf 2080563215) (lf 2080563215)) (node (lf 12953575599) (lf 774704908015468568) (lf 12953575599) (lf 12953575599)) (node (lf 17248821471) (lf 999897532694511624) (lf 17248821471) (lf 17248821471)) (node (lf 3514795) (lf 8707601874500905631764) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4764803079) (lf 3260747) (lf 8707863092075386617892) (lf 4764803079)) (node (lf 1384489) (lf 963872584167505978) (lf 1384489) (lf 1384489)) (node (lf 1925327) (lf 6420223629252828135454) (lf 1925327) (lf 1925327)) (node (lf 15906726117) (lf 1071960072789655603) (lf 15906726117) (lf 15906726117))) (node (node (lf 1812111379) (lf 13087637648) (lf 1812111379) (lf 1812111379)) (node (lf 93091568007182266614972436) (lf 1117010368419266646) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 9003002017000365523092) (lf 1008901985586118702) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16980549813) (lf 8707529810309797806088) (lf 16980549813) (lf 16980549813))) (node (node (lf 1269787) (lf 900805696709787676) (lf 1269787) (lf 1269787)) (node (lf 35738222026805) (lf 1035920282936459304) (lf 35738222026805) (lf 35738222026805)) (node (lf 12839492374438441861148) (lf 8486403099391829803072) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2089087) (lf 9445426598155821203470) (lf 2089087) (lf 2089087))) (node (node (lf 8191210140077751713934) (lf 1144006673658003496) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 532537) (lf 8265006119719660945432) (lf 532537) (lf 532537)) (node (lf 7315693667) (lf 693632411363393550) (lf 7315693667) (lf 7315693667)) (node (lf 3211535) (lf 8707754996888236507156) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 286727) (lf 3227941) (lf 8117414153830718210074) (lf 286727)) (node (lf 15235063971) (lf 136352529481848) (lf 15235063971) (lf 15235063971)) (node (lf 11953868501719538221060) (lf 9150341751067296202780) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 7449927751) (lf 738671706172063764) (lf 7449927751) (lf 7449927751))) (node (node (lf 9740205152082650513412) (lf 3309929) (lf 8707863105269526151228) (lf 9740205152082650513412)) (node (lf 163834346553378) (lf 1116998270033264704) (lf 163834346553378) (lf 163834346553378)) (node (lf 16040714439) (lf 9150593953745941037086) (lf 16040714439) (lf 16040714439)) (node (lf 16040911023) (lf 990900775847247923) (lf 16040911023) (lf 16040911023))) (node (node (lf 117108525670547) (lf 136352529252472) (lf 117108525670547) (lf 117108525670547)) (node (lf 2023609) (lf 1135032463510175844) (lf 2023609) (lf 2023609)) (node (lf 14430052505) (lf 1144024268058640456) (lf 14430052505) (lf 14430052505)) (node (lf 8389615723) (lf 7231970428395444469768) (lf 8389615723) (lf 8389615723))) (node (node (lf 1946378261) (lf 878300893987373086) (lf 1946378261) (lf 1946378261)) (node (lf 139100906021021) (lf 1008905282241953844) (lf 139100906021021) (lf 139100906021021)) (node (lf 105785658228184424664186958) (lf 9371972933313251541088) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 70927023611969) (lf 8117459183229922230286) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1335435) (lf 3522869) (lf 8781641055673546145818) (lf 1335435)) (node (lf 95119098552453) (lf 1116999921649516590) (lf 95119098552453) (lf 95119098552453)) (node (lf 118210990497927) (lf 8264952078723155656732) (lf 118210990497927) (lf 118210990497927)) (node (lf 8120999977) (lf 738675004706947098) (lf 8120999977) (lf 8120999977))) (node (node (lf 7379382255801213173892) (lf 3375481) (lf 8781650085962545086532) (lf 7379382255801213173892)) (node (lf 7449468943) (lf 1117002668079775816) (lf 7449468943) (lf 7449468943)) (node (lf 14430134419) (lf 8486285992607378423848) (lf 14430134419) (lf 14430134419)) (node (lf 2007267) (lf 1112518865231642718) (lf 2007267) (lf 2007267))) (node (node (lf 1237015) (lf 954846693215076376) (lf 1237015) (lf 1237015)) (node (lf 4362543145) (lf 756688309945958424) (lf 4362543145) (lf 4362543145)) (node (lf 1117015867253129368) (lf 7379508373079091216430) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 68727732019293) (lf 8781541966586139164680) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 6241624093) (lf 1116979578335592478) (lf 6241624093) (lf 6241624093)) (node (lf 9298023808193998979228) (lf 1144031962760986710) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 9371954918370892693662) (lf 693629117391912968) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 17249050873) (lf 6936669407425293664276) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 4630814725) (lf 3227973) (lf 8707745998485074772004) (lf 4630814725)) (node (lf 3154436131) (lf 1035935128759353396) (lf 3154436131) (lf 3154436131)) (node (lf 13490512009) (lf 8265105201110486532124) (lf 13490512009) (lf 13490512009)) (node (lf 16040960235) (lf 1062947929356861476) (lf 16040960235) (lf 16040960235))) (node (node (lf 87420906365063) (lf 3506559) (lf 8781650099156684619868) (lf 87420906365063)) (node (lf 434227) (lf 1117009268907638868) (lf 434227) (lf 434227)) (node (lf 14295916693) (lf 8412724196293774934056) (lf 14295916693) (lf 14295916693)) (node (lf 8121131061) (lf 8117206978352254140424) (lf 8121131061) (lf 8121131061))) (node (node (lf 1677910025) (lf 878288799225069596) (lf 1677910025) (lf 1677910025)) (node (lf 1531963) (lf 1144000076923781148) (lf 1531963) (lf 1531963)) (node (lf 16846151899) (lf 9298185929530488422446) (lf 16846151899) (lf 16846151899)) (node (lf 141304224719037) (lf 7305577264003856629774) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 6375858207) (lf 954870334661230632) (lf 6375858207) (lf 6375858207)) (node (lf 12819325087) (lf 9150287705672744402968) (lf 12819325087) (lf 12819325087)) (node (lf 17248821469) (lf 1062924286836965384) (lf 17248821469) (lf 17248821469)) (node (lf 3211529) (lf 8117414150532183326740) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4764917767) (lf 3490133) (lf 9445795905419894161444) (lf 4764917767)) (node (lf 2751766537) (lf 1026927929907249210) (lf 2751766537) (lf 2751766537)) (node (lf 1925339) (lf 954857689606422558) (lf 1925339) (lf 1925339)) (node (lf 15906676909) (lf 891820490371940420) (lf 15906676909) (lf 15906676909))) (node (node (lf 10403094675) (lf 107214867136570) (lf 10403094675) (lf 10403094675)) (node (lf 103915996881045) (lf 1144031966183538774) (lf 103915996881045) (lf 103915996881045)) (node (lf 12618104419007622332438) (lf 864790096044884020) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 991351) (lf 6936669400828223897608) (lf 991351) (lf 991351))) (node (node (lf 10404369013426501156891) (lf 1008892087766876188) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 68723570860085) (lf 95669055520814) (lf 68723570860085) (lf 68723570860085)) (node (lf 139103053766813) (lf 9298167925027583557696) (lf 139103053766813) (lf 139103053766813)) (node (lf 115457138711704186634747966) (lf 8191093037137563779086) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 4362330137) (lf 107214464712756) (lf 4362330137) (lf 4362330137)) (node (lf 1153027620231151800) (lf 6198817663272125448220) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852564549) (lf 846754799298174990) (lf 7852564549) (lf 7852564549)) (node (lf 3326223) (lf 8707854076080038838292) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 548899) (lf 3195179) (lf 9445579727140221845530) (lf 548899)) (node (lf 10773132748219717271556) (lf 864786795295408174) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 954873085387358340) (lf 837764099160358940) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1108016365720846534) (lf 882786898811584532) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 92918464454791) (lf 3309933) (lf 9445795918614033694780) (lf 92918464454791)) (node (lf 15839232173) (lf 1144019867797536832) (lf 15839232173) (lf 15839232173)) (node (lf 16040714383) (lf 900814494748966952) (lf 16040714383) (lf 16040714383)) (node (lf 17248936173) (lf 1112519963132674118) (lf 17248936173) (lf 17248936173))) (node (node (lf 99516071190661) (lf 139651064135806) (lf 99516071190661) (lf 99516071190661)) (node (lf 1564839) (lf 1117019164512288870) (lf 1564839) (lf 1564839)) (node (lf 15101239449) (lf 1135023665873649748) (lf 15101239449) (lf 15101239449)) (node (lf 17114833147) (lf 8707709954294892953608) (lf 17114833147) (lf 17114833147))) (node (node (lf 1946378261) (lf 900806796221415454) (lf 1946378261) (lf 1946378261)) (node (lf 106115557073053) (lf 1008911879311720512) (lf 106115557073053) (lf 106115557073053)) (node (lf 140202833862875) (lf 9150621013826612281444) (lf 140202833862875) (lf 140202833862875)) (node (lf 70926620958785) (lf 9445624756539425865742) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 1597603) (lf 3506487) (lf 9445732849527552720922) (lf 1597603)) (node (lf 99517413499013) (lf 864790093830291508) (lf 99517413499013) (lf 99517413499013)) (node (lf 8486430125394151096454) (lf 7379562406379015110684) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1621361843396968488) (lf 990876586591281178) (lf 1621361843396968488) (lf 1621361843396968488))) (node (node (lf 7379454317793767399556) (lf 3539321) (lf 9445804930211334963268) (lf 7379454317793767399556)) (node (lf 130854635823270) (lf 1144024265844047944) (lf 130854635823270) (lf 130854635823270)) (node (lf 51132995625029) (lf 7379562412976084877352) (lf 51132995625029) (lf 51132995625029)) (node (lf 2023635) (lf 1153057309192093790) (lf 2023635) (lf 2023635))) (node (node (lf 84023517438318590189256710) (lf 1008913529116033048) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 8120639513) (lf 711654512695427100) (lf 8120639513) (lf 8120639513)) (node (lf 6241869907) (lf 8412580084404233699374) (lf 6241869907) (lf 6241869907)) (node (lf 68726792364093) (lf 8781641045777941495816) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 121508719730837) (lf 1144021518340046878) (lf 121508719730837) (lf 121508719730837)) (node (lf 8523358271) (lf 1144037460319125600) (lf 8523358271) (lf 8523358271)) (node (lf 6510338141) (lf 882803942382665736) (lf 6510338141) (lf 6510338141)) (node (lf 17249018081) (lf 8191048004439824875540) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 11074183301) (lf 3162439) (lf 8191246171619522560036) (lf 11074183301)) (node (lf 11342766215) (lf 1135014320561684532) (lf 11342766215) (lf 11342766215)) (node (lf 13490495625) (lf 9298167905236374257692) (lf 13490495625) (lf 13490495625)) (node (lf 16846282987) (lf 891816085010481203) (lf 16846282987) (lf 16846282987))) (node (node (lf 7600770206283894702214) (lf 85771571781660) (lf 9445804943405474496604) (lf 7600770206283894702214)) (node (lf 1482931) (lf 1144030866671910996) (lf 1482931) (lf 1482931)) (node (lf 16443482325) (lf 9371954888128416448552) (lf 16443482325) (lf 16443482325)) (node (lf 7852564533) (lf 9445372551661757775880) (lf 7852564533) (lf 7852564533))) (node (node (lf 10330428896601853558792) (lf 107213927710748) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 94905178124558541550665754) (lf 1008893187614048286) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9224371956933029675162) (lf 9371981913024715604014) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139104664527037) (lf 8781316789903305113614) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 122606218076303) (lf 1026913083346157608) (lf 122606218076303) (lf 122606218076303)) (node (lf 17114325151) (lf 6862945483724127797272) (lf 17114325151) (lf 17114325151)) (node (lf 7181475939) (lf 1112519958971924488) (lf 7181475939) (lf 7181475939)) (node (lf 3326217) (lf 9445579723841686962196) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11208302727) (lf 3490135) (lf 8191237177614407335996) (lf 11208302727)) (node (lf 335881) (lf 1135009370007896122) (lf 335881) (lf 335881)) (node (lf 1695823) (lf 1116987276192055326) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 990899678147739716) (lf 1957999) (lf 1957999))) (node (node (lf 7748434236364146507923) (lf 109964250185800) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 6936804533563976614036) (lf 1035951072684589152) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14967038151) (lf 954865387127341114) (lf 14967038151) (lf 14967038151)) (node (lf 2040055) (lf 8191047997842755108872) (lf 2040055) (lf 2040055))) (node (node (lf 102815008792731) (lf 1035913685531148316) (lf 102815008792731) (lf 102815008792731)) (node (lf 68723839311901) (lf 109962706681928) (lf 68723839311901) (lf 68723839311901)) (node (lf 139103053717661) (lf 9371900862525073948744) (lf 139103053717661) (lf 139103053717661)) (node (lf 140204578824415) (lf 7231970431693979353102) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 6509797401) (lf 107215270019136) (lf 6509797401) (lf 6509797401)) (node (lf 140750441906360) (lf 8264852999531353325596) (lf 140750441906360) (lf 140750441906360)) (node (lf 130307497681061) (lf 990869989521514510) (lf 130307497681061) (lf 130307497681061)) (node (lf 3375385) (lf 8781650059574266019860) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1204357) (lf 3211569) (lf 8781532969282489057306) (lf 1204357)) (node (lf 10773348927598900822020) (lf 963865987097739310) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1630279) (lf 1008900885000749084) (lf 1630279) (lf 1630279)) (node (lf 9076870067985174806694) (lf 1112511163684077588) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 84122371432581) (lf 3260783) (lf 8707755023276515573828) (lf 84122371432581)) (node (lf 385063) (lf 963880280748900424) (lf 385063) (lf 385063)) (node (lf 1843401) (lf 1026915284315570216) (lf 1843401) (lf 1843401)) (node (lf 17181819116) (lf 999920075568562268) (lf 17181819116) (lf 17181819116))) (node (node (lf 117110136348821) (lf 756688309610414104) (lf 117110136348821) (lf 117110136348821)) (node (lf 2023591) (lf 1144040762276560998) (lf 2023591) (lf 2023591)) (node (lf 16711950537) (lf 1144031964640034902) (lf 16711950537) (lf 16711950537)) (node (lf 17114816747) (lf 8117450172732132589576) (lf 17114816747) (lf 17114816747))) (node (node (lf 51131384569883) (lf 963857191004717086) (lf 51131384569883) (lf 51131384569883)) (node (lf 139100905971885) (lf 1008916277358231624) (lf 139100905971885) (lf 139100905971885)) (node (lf 140202699612375) (lf 135805658841139) (lf 140202699612375) (lf 140202699612375)) (node (lf 141304359002361) (lf 9445723835731228196878) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 1409359877) (lf 3440955) (lf 7231970443788607258660) (lf 1409359877)) (node (lf 8412526040113757855906) (lf 954862086377865268) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 40136939708425) (lf 9298023790048298139676) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449976939) (lf 1112519960179884058) (lf 7449976939) (lf 7449976939))) (node (node (lf 2195460) (lf 3391869) (lf 9445723866517553774662) (lf 2195460)) (node (lf 1071961176664227982) (lf 963886881576763476) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327135043605) (lf 9371810772940340330536) (lf 64327135043605) (lf 64327135043605)) (node (lf 2056371) (lf 1153052358504087662) (lf 2056371) (lf 2056371))) (node (node (lf 14429659287) (lf 1035935126880305176) (lf 14429659287) (lf 14429659287)) (node (lf 16711622837) (lf 900805697045331996) (lf 16711622837) (lf 16711622837)) (node (lf 6376087579) (lf 8486403089496225153070) (lf 6376087579) (lf 6376087579)) (node (lf 114852565098911132447113276) (lf 9445732839631948070920) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 120958896808084) (lf 810740301231980584) (lf 120958896808084) (lf 120958896808084)) (node (lf 4228243487) (lf 1144050654458658936) (lf 4228243487) (lf 4228243487)) (node (lf 15101321437) (lf 990866690986631176) (lf 15101321437) (lf 15101321437)) (node (lf 3162371) (lf 7231862348601457147924) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1105927) (lf 3490121) (lf 8191345250811324891172) (lf 1105927)) (node (lf 11745419399) (lf 878307492936286266) (lf 11745419399) (lf 11745419399)) (node (lf 876635) (lf 9298275991627431346204) (lf 876635) (lf 876635)) (node (lf 200118431989860) (lf 999902479355985980) (lf 200118431989860) (lf 200118431989860))) (node (node (lf 9731956873) (lf 107212988088350) (lf 9731956873) (lf 9731956873)) (node (lf 1482805) (lf 1026938375871692886) (lf 1482805) (lf 1482805)) (node (lf 16443416725) (lf 9298275998224501112872) (lf 16443416725) (lf 16443416725)) (node (lf 16712114389) (lf 7231790284410349322248) (lf 16712114389) (lf 16712114389))) (node (node (lf 10268876937) (lf 837755301926486044) (lf 10268876937) (lf 10268876937)) (node (lf 9224227824150620029082) (lf 864783497096069160) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332555767837) (lf 8486511179185817124916) (lf 53332555767837) (lf 53332555767837)) (node (lf 9445872513900345131196) (lf 7305604285601620901902) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 999886538786652302) (lf 1116985075893731368) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8657575999) (lf 9297915701458217795608) (lf 8657575999) (lf 8657575999)) (node (lf 15772475619) (lf 1153057303420731400) (lf 15772475619) (lf 15772475619)) (node (lf 3260685) (lf 8707745989688981749780) (lf 3260685) (lf 3260685)))) (node (node (node (lf 13355835527) (lf 3342685) (lf 8191246184813662093372) (lf 13355835527)) (node (lf 101166412513444) (lf 954870336271843392) (lf 101166412513444) (lf 101166412513444)) (node (lf 7449862223) (lf 8264925058224903012382) (lf 7449862223) (lf 7449862223)) (node (lf 13503516619794991923246) (lf 1062957276212330564) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 46732801155093) (lf 123154967126112) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857884217955877012) (lf 1135030264486920288) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101255893) (lf 1008911881190768704) (lf 15101255893) (lf 15101255893)) (node (lf 2039929) (lf 6936714436824497684488) (lf 2039929) (lf 2039929))) (node (node (lf 120409073901723) (lf 1134992877333479452) (lf 120409073901723) (lf 120409073901723)) (node (lf 11658900736126696718364) (lf 125355869470820) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 1135028616763703452) (lf 8486529204579442917448) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 9445881521099733975230) (lf 8781496933888400261134) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1297089471254331416) (lf 116561320181844) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 680003) (lf 774711505353768988) (lf 680003) (lf 680003)) (node (lf 130307497435301) (lf 1062947927880466446) (lf 130307497435301) (lf 130307497435301)) (node (lf 3277083) (lf 9445804903823055896596) (lf 3277083) (lf 3277083)))))) (node (node (node (node (node (lf 286725) (lf 3244321) (lf 8781388854094412939290) (lf 286725)) (node (lf 2617548835) (lf 126455381057638) (lf 2617548835) (lf 2617548835)) (node (lf 1613893) (lf 8264898035527627112476) (lf 1613893) (lf 1613893)) (node (lf 1099004218327990436) (lf 1112519959374577678) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 40134926082057) (lf 3342687) (lf 8707854098070271393852) (lf 40134926082057)) (node (lf 163831125229602) (lf 1026927930309902400) (lf 163831125229602) (lf 163831125229602)) (node (lf 1958095) (lf 7379562407478526738462) (lf 1958095) (lf 1958095)) (node (lf 17114718443) (lf 1153029268759904324) (lf 17114718443) (lf 17114718443))) (node (node (lf 83418980840616371656237060) (lf 126453502009446) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1564857) (lf 1117018061242564708) (lf 1564857) (lf 1564857)) (node (lf 16711950551) (lf 1035937877001551944) (lf 16711950551) (lf 16711950551)) (node (lf 1153058410315284664) (lf 8707601867903835865096) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 8043618171440365453450) (lf 94568604327966) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 139100906021045) (lf 1008901983707070510) (lf 139100906021045) (lf 139100906021045)) (node (lf 69825498701855) (lf 9372081006510169096264) (lf 69825498701855) (lf 69825498701855)) (node (lf 70927023841345) (lf 8707745986390446866446) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 1335431) (lf 3391797) (lf 9445624763136495632410) (lf 1335431)) (node (lf 99517413499043) (lf 1035923581135798318) (lf 99517413499043) (lf 99517413499043)) (node (lf 98531217821732469624815622) (lf 8264925057125391384604) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8121016361) (lf 1112519959777230868) (lf 8121016361) (lf 8121016361))) (node (node (lf 110512261177481) (lf 3506547) (lf 8781641078763290329156) (lf 110512261177481)) (node (lf 4228243471) (lf 1026930679290298440) (lf 4228243471) (lf 4228243471)) (node (lf 5704933395) (lf 7084333443002902364200) (lf 5704933395) (lf 5704933395)) (node (lf 111830139851395718072385586) (lf 1071977669606621276) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7822230218758660702340) (lf 878307490654584856) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3825639465) (lf 1144052853146370172) (lf 3825639465) (lf 3825639465)) (node (lf 1008923978503880856) (lf 1117018063457157220) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 9372081034554964132026) (lf 8117459179931387346952) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 6241624093) (lf 1026927928028200990) (lf 6241624093) (lf 6241624093)) (node (lf 9298023808194401697948) (lf 1008922874427998292) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 8265145767599913156766) (lf 666607519627640840) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 17249067233) (lf 9445795893325266255886) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 565253) (lf 3547567) (lf 7305793448880598712356) (lf 565253)) (node (lf 1368103) (lf 1026919680415924276) (lf 1368103) (lf 1368103)) (node (lf 13490512069) (lf 9150485866255372320796) (lf 13490512069) (lf 13490512069)) (node (lf 8255299691) (lf 990882084149420068) (lf 8255299691) (lf 8255299691))) (node (node (lf 1216014782356905990) (lf 3383707) (lf 9445795924111591833670) (lf 1216014782356905990)) (node (lf 167130062766120) (lf 1035944471856726100) (lf 167130062766120) (lf 167130062766120)) (node (lf 12544308438262509764628) (lf 9371846801737359360040) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 2007157) (lf 6936615357632695353352) (lf 2007157) (lf 2007157))) (node (node (lf 7895918115861830975622) (lf 1143997877564981272) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16711622825) (lf 1035913685866692636) (lf 16711622825) (lf 16711622825)) (node (lf 16846135515) (lf 8486511175887282241582) (lf 16846135515) (lf 16846135515)) (node (lf 139105067049149) (lf 6051198666989325418510) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 6375596055) (lf 900812293779554344) (lf 6375596055) (lf 6375596055)) (node (lf 12953575583) (lf 7084252369413516525592) (lf 12953575583) (lf 12953575583)) (node (lf 17248821471) (lf 1112511162878771208) (lf 17248821471) (lf 17248821471)) (node (lf 3547567) (lf 8781388850795878055956) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1543626759) (lf 3342667) (lf 8781650068370359042084) (lf 1543626759)) (node (lf 2751782921) (lf 1008908580441292858) (lf 2751782921) (lf 2751782921)) (node (lf 1695883) (lf 7379454321087469649950) (lf 1695883) (lf 1695883)) (node (lf 16980484331) (lf 1071960077420576828) (lf 16980484331) (lf 16980484331))) (node (node (lf 1812127763) (lf 95667176431662) (lf 1812127763) (lf 1812127763)) (node (lf 103916265447589) (lf 1135024763170685014) (lf 103916265447589) (lf 103916265447589)) (node (lf 1761367) (lf 1035923583350390830) (lf 1761367) (lf 1761367)) (node (lf 16443547861) (lf 8781316786604770230280) (lf 16443547861) (lf 16443547861))) (node (node (lf 32437673631771) (lf 900827138327379996) (lf 32437673631771) (lf 32437673631771)) (node (lf 35738222026781) (lf 1116985076229275688) (lf 35738222026781) (lf 35738222026781)) (node (lf 12839492372788973043740) (lf 9150485886046581620800) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 70927023726687) (lf 7231862345302922264590) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 2080612377) (lf 1144021519011135528) (lf 2080612377) (lf 2080612377)) (node (lf 1056833) (lf 9371846792941266337816) (lf 1056833) (lf 1056833)) (node (lf 6778806341) (lf 693632415926796302) (lf 6778806341) (lf 6778806341)) (node (lf 3244303) (lf 8781541973183208931348) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 548871) (lf 3309861) (lf 8191201130125690634266) (lf 548871)) (node (lf 1017911383462019235) (lf 138550008963196) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 11953940559313576148996) (lf 9297915703657241051164) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 131407143526599) (lf 846758097833058324) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 9740205152083657170950) (lf 3178861) (lf 8781650081564498575420) (lf 9740205152083657170950)) (node (lf 130304812884133) (lf 1116999922857476160) (lf 130304812884133) (lf 130304812884133)) (node (lf 13893165199) (lf 783720904437121064) (lf 13893165199) (lf 13893165199)) (node (lf 17114718415) (lf 1062958375723958342) (lf 17114718415) (lf 17114718415))) (node (node (lf 117110136283283) (lf 138548129915004) (lf 117110136283283) (lf 117110136283283)) (node (lf 1564851) (lf 1144039659006836836) (lf 1564851) (lf 1564851)) (node (lf 16711868569) (lf 963886880033259604) (lf 16711868569) (lf 16711868569)) (node (lf 8389615675) (lf 7305757404690416893960) (lf 8389615675) (lf 8389615675))) (node (node (lf 237595) (lf 837756401438113822) (lf 237595) (lf 237595)) (node (lf 106115557138605) (lf 864793392700719162) (lf 106115557138605) (lf 106115557138605)) (node (lf 105784551419033653416149022) (lf 9298194964217533874272) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 70926889590881) (lf 8191246159524894654478) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 1597579) (lf 3359031) (lf 9445723842328297963546) (lf 1597579)) (node (lf 125905692598437) (lf 1135002772938129454) (lf 125905692598437) (lf 125905692598437)) (node (lf 127007083520135) (lf 9297969746852769595420) (lf 127007083520135) (lf 127007083520135)) (node (lf 6778593321) (lf 846761396367941658) (lf 6778593321) (lf 6778593321))) (node (node (lf 7379454313395251101828) (lf 3408249) (lf 9445732872617296904260) (lf 7379454313395251101828)) (node (lf 131403384938639) (lf 1117002671837872200) (lf 131403384938639) (lf 131403384938639)) (node (lf 14698569875) (lf 9150368779262130241576) (lf 14698569875) (lf 14698569875)) (node (lf 2007251) (lf 1071978769118249054) (lf 2007251) (lf 2007251))) (node (node (lf 2080579607) (lf 954870333587488792) (lf 2080579607) (lf 2080579607)) (node (lf 4362543129) (lf 94568201715736) (lf 4362543129) (lf 4362543129)) (node (lf 1117015867118911640) (lf 8412526041208705155118) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 70926889492573) (lf 9445624753240890982408) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 103914386186389) (lf 1116999920575774750) (lf 103914386186389) (lf 103914386186389)) (node (lf 4362592315) (lf 1035951069262037088) (lf 4362592315) (lf 4362592315)) (node (lf 9371950412022486253726) (lf 738665109102297096) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 141304224751809) (lf 7231817312605183361044) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 10000343173) (lf 3260741) (lf 8781532974780047196196) (lf 10000343173)) (node (lf 6912598055) (lf 1116991672963498036) (lf 6912598055) (lf 6912598055)) (node (lf 13490512009) (lf 9371909845535072895004) (lf 13490512009) (lf 13490512009)) (node (lf 15906726115) (lf 1062939679999754276) (lf 15906726115) (lf 15906726115))) (node (node (lf 96216999387271) (lf 3309953) (lf 9445732885811436437596) (lf 96216999387271)) (node (lf 483379) (lf 1135023663659057236) (lf 483379) (lf 483379)) (node (lf 121510330785989) (lf 8486511172588747358248) (lf 121510330785989) (lf 121510330785989)) (node (lf 8389566565) (lf 8190993954647226564616) (lf 8389566565) (lf 8389566565))) (node (node (lf 1677893641) (lf 756690508633669660) (lf 1677893641) (lf 1677893641)) (node (lf 4094124059) (lf 94568604368926) (lf 4094124059) (lf 4094124059)) (node (lf 14967070875) (lf 9371972905825460846638) (lf 14967070875) (lf 14967070875)) (node (lf 141304224653533) (lf 8117234003248553295886) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 52228882915343) (lf 963862688562855976) (lf 52228882915343) (lf 52228882915343)) (node (lf 17114325179) (lf 8264852997332330070040) (lf 17114325179) (lf 17114325179)) (node (lf 2105569) (lf 1112518859460280328) (lf 2105569) (lf 2105569)) (node (lf 3227913) (lf 8191201126827155750932) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4765048839) (lf 3359063) (lf 9445804912619148918820) (lf 4765048839)) (node (lf 335909) (lf 1035930178205564986) (lf 335909) (lf 335909)) (node (lf 1794187) (lf 963864888861179934) (lf 1794187) (lf 1794187)) (node (lf 16980484269) (lf 891820486345408580) (lf 16980484269) (lf 16980484269))) (node (node (lf 14161191059) (lf 105562781081664) (lf 14161191059) (lf 14161191059)) (node (lf 134702859460773) (lf 1026943869671735392) (lf 134702859460773) (lf 134702859460773)) (node (lf 12618104422856248573974) (lf 1008905284121002036) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1040503) (lf 7231817306008113594376) (lf 1040503) (lf 1040503))) (node (node (lf 10404369013426366930962) (lf 1008913529384468508) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 68723570860061) (lf 98967590404148) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103322218709) (lf 9371954901322555981888) (lf 139103322218709) (lf 139103322218709)) (node (lf 115457138711704186634616894) (lf 8707601871202370748430) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 6509813785) (lf 102266125246522) (lf 6509813785) (lf 6509813785)) (node (lf 1153027620231151800) (lf 7084261378811794538524) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6778560549) (lf 882803942785318926) (lf 6778560549) (lf 6778560549)) (node (lf 3227925) (lf 8781641052375011262484) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 9518817198302440767492) (lf 3309867) (lf 8117450182627737239578) (lf 9518817198302440767492)) (node (lf 10773348927599102173218) (lf 900815592314437678) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 1026930679425286276) (lf 864785696924631068) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1108016365720846502) (lf 1112496870032703508) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 92919001325703) (lf 3342701) (lf 9445804925813288452156) (lf 92919001325703)) (node (lf 129754989961380) (lf 1144021520621748288) (lf 129754989961380) (lf 129754989961380)) (node (lf 1695945) (lf 954857690277511208) (lf 1695945) (lf 1695945)) (node (lf 1958125) (lf 1153030368271532102) (lf 1958125) (lf 1958125))) (node (node (lf 117110136316053) (lf 702645114081869848) (lf 117110136316053) (lf 117110136316053)) (node (lf 1564823) (lf 1135033559263707238) (lf 1564823) (lf 1564823)) (node (lf 16711852233) (lf 1144030865128407124) (lf 16711852233) (lf 16711852233)) (node (lf 16980599019) (lf 8781496930589865377800) (lf 16980599019) (lf 16980599019))) (node (node (lf 51129237069845) (lf 900827138461597726) (lf 51129237069845) (lf 51129237069845)) (node (lf 139101174472877) (lf 1116998270368809024) (lf 139101174472877) (lf 139101174472877)) (node (lf 140202833862871) (lf 9372081021903331885156) (lf 140202833862871) (lf 140202833862871)) (node (lf 14167680482238421270592) (lf 8191345238716696985614) (lf 14167680482238421270592) (lf 14167680482238421270592)))) (node (node (node (lf 7158066364012550996100) (lf 3522871) (lf 8781713113267584204826) (lf 7158066364012550996100)) (node (lf 125906229502117) (lf 878307492533633076) (lf 125906229502117) (lf 125906229502117)) (node (lf 8486466157489704943750) (lf 8265006121918684200988) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1621351947657871400) (lf 1062947928685772826) (lf 1621351947657871400) (lf 1621351947657871400))) (node (node (lf 1171595) (lf 3187075) (lf 8191345269503022563398) (lf 1171595)) (node (lf 130853629116558) (lf 1144024264971190339) (lf 130853629116558) (lf 130853629116558)) (node (lf 46734814781461) (lf 8265006128515753967656) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023603) (lf 1071986465699643500) (lf 2023603) (lf 2023603))) (node (node (lf 10268893331) (lf 1026904287253135384) (lf 10268893331) (lf 10268893331)) (node (lf 12953526453) (lf 756690508969213980) (lf 12953526453) (lf 12953526453)) (node (lf 8255152219) (lf 8486367060699206123566) (lf 8255152219) (lf 8255152219)) (node (lf 114852675792889672658419772) (lf 9445723832432693313544) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 103364630364308) (lf 94569275416616) (lf 103364630364308) (lf 103364630364308)) (node (lf 4228341807) (lf 1035953268285292644) (lf 4228341807) (lf 4228341807)) (node (lf 8657838175) (lf 1112496869227397128) (lf 8657838175) (lf 8657838175)) (node (lf 17249018049) (lf 8707556838504631844884) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 13221666949) (lf 3211591) (lf 8707755005684329529380) (lf 13221666949)) (node (lf 15503532199) (lf 1144013270727770164) (lf 15503532199) (lf 15503532199)) (node (lf 1646729) (lf 9371954881531346681884) (lf 1646729) (lf 1646729)) (node (lf 1126030764565946594) (lf 990895278289027123) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 7600842263877932630150) (lf 85771571191836) (lf 8781713150650979549278) (lf 7600842263877932630150)) (node (lf 1532083) (lf 1008923973604081750) (lf 1532083) (lf 1532083)) (node (lf 14832803989) (lf 8486529186987256873000) (lf 14832803989) (lf 14832803989)) (node (lf 7852433461) (lf 5682263782215928414216) (lf 7852433461) (lf 7852433461))) (node (node (lf 10268893333) (lf 783712106397941788) (lf 10268893333) (lf 10268893333)) (node (lf 138001394393243) (lf 1144001176435408926) (lf 138001394393243) (lf 138001394393243)) (node (lf 1810525) (lf 8265042163909842763828) (lf 1810525) (lf 1810525)) (node (lf 139104664395965) (lf 9445399576558056931342) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 122606218043535) (lf 1026927928699289640) (lf 122606218043535) (lf 122606218043535)) (node (lf 9371810785588751483038) (lf 8264898033328603856920) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15504023779) (lf 1152996279987888136) (lf 15504023779) (lf 15504023779)) (node (lf 3178765) (lf 7305793440084505690132) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13355786375) (lf 3178845) (lf 8707746011679214305340) (lf 13355786375)) (node (lf 92919941079177) (lf 900825487919087680) (lf 92919941079177) (lf 92919941079177)) (node (lf 6375989319) (lf 1144008873956327454) (lf 6375989319) (lf 6375989319)) (node (lf 69826438291503) (lf 999906875724562483) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1220629) (lf 116561319952468) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424759972) (lf 1117015862219309152) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14967038103) (lf 1116994973712973882) (lf 14967038103) (lf 14967038103)) (node (lf 2089207) (lf 8707556831907562078216) (lf 2089207) (lf 2089207))) (node (node (lf 120407194837147) (lf 1035935127148740636) (lf 120407194837147) (lf 120407194837147)) (node (lf 68723570810909) (lf 116559776448596) (lf 68723570810909) (lf 68723570810909)) (node (lf 1135030266232520916) (lf 9371909869724328706120) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 140203773386943) (lf 8117414147233648443406) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 6510092317) (lf 109962706640968) (lf 6510092317) (lf 6510092317)) (node (lf 1597507) (lf 8412426952121298173980) (lf 1597507) (lf 1597507)) (node (lf 125909316706469) (lf 990890333842407438) (lf 125909316706469) (lf 125909316706469)) (node (lf 3408153) (lf 9445732846229017837588) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1335429) (lf 3244337) (lf 9445615755937240875034) (lf 1335429)) (node (lf 10773348927599102173188) (lf 1008901983371526190) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 56630687899719) (lf 1035922482765021212) (lf 56630687899719) (lf 56630687899719)) (node (lf 8121016421) (lf 1062947928283119636) (lf 8121016421) (lf 8121016421))) (node (node (lf 92918464454789) (lf 3285391) (lf 8781541999571487998020) (lf 92918464454789)) (node (lf 516143) (lf 963880284506996808) (lf 516143) (lf 516143)) (node (lf 1646737) (lf 1035922483570327592) (lf 1646737) (lf 1646737)) (node (lf 1007733) (lf 1112511168515915868) (lf 1007733) (lf 1007733))) (node (node (lf 117110136283269) (lf 878294296514854936) (lf 117110136283269) (lf 117110136283269)) (node (lf 2023575) (lf 1135043454868357240) (lf 2023575) (lf 2023575)) (node (lf 15101141145) (lf 1117015864433901664) (lf 15101141145) (lf 15101141145)) (node (lf 17114816731) (lf 8191237149027105013768) (lf 17114816731) (lf 17114816731))) (node (node (lf 237589) (lf 963877533244899358) (lf 237589) (lf 237589)) (node (lf 139100905971869) (lf 1035937875122503752) (lf 139100905971869) (lf 139100905971869)) (node (lf 122610245099679) (lf 806222407751811080) (lf 122610245099679) (lf 122610245099679)) (node (lf 17249067261) (lf 8707863079980758712334) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 2483101701) (lf 3522875) (lf 7305757420083579682852) (lf 2483101701)) (node (lf 8412490009117514285188) (lf 954870335466537012) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4899528713) (lf 7822320292945868685340) (lf 4899528713) (lf 4899528713)) (node (lf 7315742819) (lf 1153019921233346586) (lf 7315742819) (lf 7315742819))) (node (node (lf 2195484) (lf 3416479) (lf 8707863110767084290118) (lf 2195484)) (node (lf 4362461225) (lf 1008922874092453972) (lf 4362461225) (lf 4362461225)) (node (lf 12544308438262509879364) (lf 8265042157312772997160) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1859795) (lf 1153057310265835630) (lf 1859795) (lf 1859795))) (node (node (lf 10671546515) (lf 1116976279800709144) (lf 10671546515) (lf 10671546515)) (node (lf 12953526441) (lf 954848892573876252) (lf 12953526441) (lf 12953526441)) (node (lf 6107586587) (lf 9150485876150976970798) (lf 6107586587) (lf 6107586587)) (node (lf 114852675792886373586534460) (lf 8781713103371979554824) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1302559) (lf 878300894658461736) (lf 1302559) (lf 1302559)) (node (lf 8523341871) (lf 1144052853481914492) (lf 8523341871) (lf 8523341871)) (node (lf 15101321437) (lf 990890333439754248) (lf 15101321437) (lf 15101321437)) (node (lf 3252619) (lf 7305649324896429572116) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1006706695) (lf 3162443) (lf 8707854084876131860516) (lf 1006706695)) (node (lf 15503581351) (lf 900822189384204346) (lf 15503581351) (lf 15503581351)) (node (lf 1486246157188972610) (lf 9372062967922403770396) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 200119438647402) (lf 1112511166368432188) (lf 200119438647402) (lf 200119438647402))) (node (node (lf 9731948680) (lf 92368641548328) (lf 9731948680) (lf 9731948680)) (node (lf 93089501971846011145191444) (lf 1035945571368353878) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 134705007206597) (lf 9372062974519473537064) (lf 134705007206597) (lf 134705007206597)) (node (lf 16712114357) (lf 7305577260705321746440) (lf 16712114357) (lf 16712114357))) (node (node (lf 12416393365) (lf 878304192388087836) (lf 12416393365) (lf 12416393365)) (node (lf 1126003273486450842) (lf 900812294115098664) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 68725987057693) (lf 9371954894725486215220) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445872513900345000124) (lf 8117261024846317568014) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 999903581552459926) (lf 1116999921246863400) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 532541) (lf 9371702677753190219800) (lf 532541) (lf 532541)) (node (lf 15504007331) (lf 666610813599121422) (lf 15504007331) (lf 15504007331)) (node (lf 3293453) (lf 8781532965983954173972) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13355901063) (lf 3162463) (lf 8707755018878469062716) (lf 13355901063)) (node (lf 92919873962120) (lf 963875882702389312) (lf 92919873962120) (lf 92919873962120)) (node (lf 6375989263) (lf 8412499010814847860766) (lf 6375989263) (lf 6375989263)) (node (lf 13503584176538449985582) (lf 1112518863486812228) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 46732801187861) (lf 123154966773827) (lf 46732801187861) (lf 46732801187861)) (node (lf 466967) (lf 1144037459983581280) (lf 466967) (lf 466967)) (node (lf 14430150857) (lf 1035933478955040832) (lf 14430150857) (lf 14430150857)) (node (lf 13872528070710259515448) (lf 7231862342004387381256) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 120409073868947) (lf 1135014318951071772) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115557187765) (lf 126455381098598) (lf 106115557187765) (lf 106115557187765)) (node (lf 1135030266232471708) (lf 9150611991234194735176) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 9445881518900173848766) (lf 9445579720543152078862) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 1297089473536049180) (lf 123156846174304) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 1614019) (lf 6641584557038233780252) (lf 1614019) (lf 1614019)) (node (lf 134705543946405) (lf 1062927585371848718) (lf 134705543946405) (lf 134705543946405)) (node (lf 3293467) (lf 7231862351899992031258) (lf 3293467) (lf 3293467)))))) (node (node (node (node (node (lf 548869) (lf 3277089) (lf 9445471640749164757018) (lf 548869)) (node (lf 303139) (lf 126456924831846) (lf 303139) (lf 303139)) (node (lf 55531042054213) (lf 8412471988117571960860) (lf 55531042054213) (lf 55531042054213)) (node (lf 1099008066820014244) (lf 1153019920428040206) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 9740061028098481635332) (lf 3375457) (lf 8781641074365243818044) (lf 9740061028098481635332)) (node (lf 163834346455074) (lf 1035933476740448320) (lf 163834346455074) (lf 163834346455074)) (node (lf 1695887) (lf 8265006123018195828766) (lf 1695887) (lf 1695887)) (node (lf 16040943791) (lf 1153029265337278532) (lf 16040943791) (lf 16040943791))) (node (node (lf 99516071190675) (lf 126456924602470) (lf 99516071190675) (lf 99516071190675)) (node (lf 1515687) (lf 1117018065000661092) (lf 1515687) (lf 1515687)) (node (lf 15101255833) (lf 1117002670294368328) (lf 15101255833) (lf 15101255833)) (node (lf 2056315) (lf 8781388844198808289288) (lf 2056315) (lf 2056315))) (node (node (lf 8043618172539877081226) (lf 783713205909569566) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 103916399599773) (lf 1116988374764159022) (lf 103916399599773) (lf 103916399599773)) (node (lf 52232641437727) (lf 8486511196778003169364) (lf 52232641437727) (lf 52232641437727)) (node (lf 70927023808609) (lf 8781532962685419290638) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 1597575) (lf 3424565) (lf 8191345245313766752282) (lf 1597575)) (node (lf 125906229436579) (lf 1035935128356700206) (lf 125906229436579) (lf 125906229436579)) (node (lf 98531217821735768159698950) (lf 6862999529118679597084) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 6912811049) (lf 1153002877058211860) (lf 6912811049) (lf 6912811049))) (node (node (lf 110512261243017) (lf 3539315) (lf 9445723865418042146884) (lf 110512261243017)) (node (lf 7449600047) (lf 1035937874786959432) (lf 7449600047) (lf 7449600047)) (node (lf 14430150867) (lf 8264925063722461151272) (lf 14430150867) (lf 14430150867)) (node (lf 2023669) (lf 1153057309057876060) (lf 2023669) (lf 2023669))) (node (node (lf 7822230220957683957892) (lf 900803497686532120) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3825639449) (lf 1144052856904466556) (lf 3825639449) (lf 3825639449)) (node (lf 1117015867253227672) (lf 1135043457082949752) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 2072701) (lf 8191246156226359771144) (lf 2072701) (lf 2072701))) (node (node (lf 4093878293) (lf 1035914785042776094) (lf 4093878293) (lf 4093878293)) (node (lf 9298023808194401632412) (lf 1135023663994601556) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 9371954918371161194654) (lf 693629112828510216) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 17249067201) (lf 9445804900524521013262) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 2483200005) (lf 3178821) (lf 8117450188125295378468) (lf 2483200005)) (node (lf 3154452519) (lf 1026927929504596020) (lf 3154452519) (lf 3154452519)) (node (lf 110514274869385) (lf 9298059818845317169180) (lf 110514274869385) (lf 110514274869385)) (node (lf 909419) (lf 1112510065246175268) (lf 909419) (lf 909419))) (node (node (lf 1216014783430647814) (lf 3408255) (lf 9445804931310846591046) (lf 1216014783430647814)) (node (lf 20401618984) (lf 1035944475614822484) (lf 20401618984) (lf 20401618984)) (node (lf 14832804051) (lf 8265096200508301541416) (lf 14832804051) (lf 14832804051)) (node (lf 8389599349) (lf 7231763262812585050120) (lf 8389599349) (lf 8389599349))) (node (node (lf 1253401) (lf 1144021517937393688) (lf 1253401) (lf 1253401)) (node (lf 16711622809) (lf 1116978479159509020) (lf 16711622809) (lf 16711622809)) (node (lf 14832853147) (lf 8486529190285791756334) (lf 14832853147) (lf 14832853147)) (node (lf 141304224719085) (lf 6936642382528994508814) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 4228112399) (lf 900827139132686376) (lf 4228112399) (lf 4228112399)) (node (lf 17114341567) (lf 7379400274593406222360) (lf 17114341567) (lf 17114341567)) (node (lf 1843421) (lf 1062924286098300936) (lf 1843421) (lf 1843421)) (node (lf 3383707) (lf 9445471637450629873684) (lf 3383707) (lf 3383707)))) (node (node (node (lf 2617368583) (lf 3391829) (lf 9445732855025110859812) (lf 2617368583)) (node (lf 335911) (lf 1008913531397734458) (lf 335911) (lf 335911)) (node (lf 1794243) (lf 8264898036627138740254) (lf 1794243) (lf 1794243)) (node (lf 15906726061) (lf 1153024870713393212) (lf 15906726061) (lf 15906726061))) (node (node (lf 5570256915) (lf 107214061830190) (lf 5570256915) (lf 5570256915)) (node (lf 103916265447573) (lf 1135024766928781398) (lf 103916265447573) (lf 103916265447573)) (node (lf 52232641372183) (lf 1116988376643207214) (lf 52232641372183) (lf 52232641372183)) (node (lf 16443547829) (lf 9445399573259522048008) (lf 16443547829) (lf 16443547829))) (node (node (lf 10404224882845128286226) (lf 954848892238331932) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 68723839311931) (lf 1134999474738790440) (lf 68723839311931) (lf 68723839311931)) (node (lf 12839492374438441811996) (lf 9371846814931498893376) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 69826438225983) (lf 7305649321597894688782) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 4362330141) (lf 95669055479854) (lf 4362330141) (lf 4362330141)) (node (lf 141300197744829) (lf 9150593950447406153752) (lf 141300197744829) (lf 141300197744829)) (node (lf 7315693637) (lf 738668407637180430) (lf 7315693637) (lf 7315693637)) (node (lf 3260687) (lf 9445624759837960749076) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 286739) (lf 3326245) (lf 8707709964190497603610) (lf 286739)) (node (lf 1351717) (lf 138551552737404) (lf 1351717) (lf 1351717)) (node (lf 11953940565910645915652) (lf 783720903631814684) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 127008828350631) (lf 882786895388893204) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 9740205152083657170948) (lf 3195245) (lf 9445732868219250393148) (lf 9740205152083657170948)) (node (lf 12617883812) (lf 1135012668542779456) (lf 12617883812) (lf 12617883812)) (node (lf 16040845519) (lf 837764099965665320) (lf 16040845519) (lf 16040845519)) (node (lf 17114718383) (lf 1071965570347876403) (lf 17114718383) (lf 17114718383))) (node (node (lf 99516339658901) (lf 138551552508028) (lf 99516339658901) (lf 99516339658901)) (node (lf 1466535) (lf 1144039662764933220) (lf 1466535) (lf 1466535)) (node (lf 15101239497) (lf 1008922876307046484) (lf 15101239497) (lf 15101239497)) (node (lf 8523833403) (lf 8117414143935113560072) (lf 8523833403) (lf 8523833403))) (node (node (lf 4093878299) (lf 864777999202385950) (lf 4093878299) (lf 4093878299)) (node (lf 106115557138589) (lf 1008908580776837178) (lf 106115557138589) (lf 106115557138589)) (node (lf 105785658228184424664186910) (lf 9371981940512506298464) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 70926889590849) (lf 8707754993589701623822) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 1335443) (lf 3408183) (lf 8707863086577828479002) (lf 1335443)) (node (lf 125906229469349) (lf 1135014320159031342) (lf 125906229469349) (lf 125906229469349)) (node (lf 8486466157489772093634) (lf 7084387479601361141788) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 8120770601) (lf 882803943590625306) (lf 8120770601) (lf 8120770601))) (node (node (lf 7379454317793297612932) (lf 3424633) (lf 8781713136357328388164) (lf 7379454317793297612932)) (node (lf 131404458745999) (lf 1135017066589290568) (lf 131404458745999) (lf 131404458745999)) (node (lf 8043744303020015894674) (lf 9371729708147047514152) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007219) (lf 1071978765091717214) (lf 2007219) (lf 2007219))) (node (node (lf 5838675991) (lf 963853892469833752) (lf 5838675991) (lf 5838675991)) (node (lf 8120705081) (lf 864774701003046936) (lf 8120705081) (lf 8120705081)) (node (lf 1794139) (lf 8486313017503677579310) (lf 1794139) (lf 1794139)) (node (lf 70926889492541) (lf 8191345235418162102280) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 121506572230805) (lf 1134993976845107230) (lf 121506572230805) (lf 121506572230805)) (node (lf 4362592303) (lf 1117015862554853472) (lf 4362592303) (lf 4362592303)) (node (lf 1843297) (lf 806234502379896840) (lf 1843297) (lf 1843297)) (node (lf 17249050849) (lf 7305604288900155785236) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 11074084997) (lf 3293509) (lf 9445615761434799013924) (lf 11074084997)) (node (lf 11342766243) (lf 1116999922052169780) (lf 11342766243) (lf 11342766243)) (node (lf 1646789) (lf 8412724189696705167388) (lf 1646789) (lf 1646789)) (node (lf 16846266603) (lf 1071946878650048548) (lf 16846266603) (lf 16846266603))) (node (node (lf 96217938927759) (lf 83572548526104) (lf 8781713149551467921500) (lf 96217938927759)) (node (lf 417827) (lf 1135023667417153620) (lf 417827) (lf 417827)) (node (lf 121510330785941) (lf 9150593959243499175976) (lf 121510330785941) (lf 121510330785941)) (node (lf 8389566549) (lf 8707502788712033533960) (lf 8389566549) (lf 8389566549))) (node (node (lf 3825410069) (lf 878294296783290396) (lf 3825410069) (lf 3825410069)) (node (lf 4228341787) (lf 864777999537930270) (lf 4228341787) (lf 4228341787)) (node (lf 14698569883) (lf 9150620984139798331438) (lf 14698569883) (lf 14698569883)) (node (lf 141304224522429) (lf 8191020979543525720078) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 87421577519247) (lf 1008898684836642856) (lf 87421577519247) (lf 87421577519247)) (node (lf 12819226783) (lf 774711505085333528) (lf 12819226783) (lf 12819226783)) (node (lf 1859683) (lf 1071931485487259656) (lf 1859683) (lf 1859683)) (node (lf 3260681) (lf 8707709960891962720276) (lf 3260681) (lf 3260681)))) (node (node (node (lf 9597689991) (lf 3408215) (lf 7305793462074738245692) (lf 9597689991)) (node (lf 2751766537) (lf 1116994971498381370) (lf 2751766537) (lf 2751766537)) (node (lf 1925259) (lf 1008900885134966814) (lf 1925259) (lf 1925259)) (node (lf 139104127590573) (lf 990899676335603763) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10403111059) (lf 107215269789760) (lf 10403111059) (lf 10403111059)) (node (lf 134702859460757) (lf 1026943873429831776) (lf 134702859460757) (lf 134702859460757)) (node (lf 14967038163) (lf 1135006073687605300) (lf 14967038163) (lf 14967038163)) (node (lf 974951) (lf 7305604282303086018568) (lf 974951) (lf 974951))) (node (node (lf 10404369013426501148690) (lf 1026906486276390940) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 35738221977629) (lf 102266125287482) (lf 35738221977629) (lf 35738221977629)) (node (lf 123709890928797) (lf 8265096218100487585864) (lf 123709890928797) (lf 123709890928797)) (node (lf 141304358985951) (lf 8781388847497343172622) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 6510092319) (lf 107214867365946) (lf 6510092319) (lf 6510092319)) (node (lf 140750441922748) (lf 7379409283991684235292) (lf 140750441922748) (lf 140750441922748)) (node (lf 59930162274341) (lf 1112496869630050318) (lf 59930162274341) (lf 59930162274341)) (node (lf 3277077) (lf 9445723839029763080212) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1106053) (lf 3326251) (lf 8191237158922709663770) (lf 1106053)) (node (lf 10773348921001831055364) (lf 900827139535339566) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8412670170696942895236) (lf 900814493943660572) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1108012517094375590) (lf 990873288056397844) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 110511187370119) (lf 3162479) (lf 8117459212916736180292) (lf 110511187370119)) (node (lf 129754989961380) (lf 954873081494143048) (lf 129754989961380) (lf 129754989961380)) (node (lf 1843407) (lf 963864889532268584) (lf 1843407) (lf 1843407)) (node (lf 2105583) (lf 1153030364848906310) (lf 2105583) (lf 2105583))) (node (node (lf 99516339626117) (lf 878287699444989976) (lf 99516339626117) (lf 99516339626117)) (node (lf 2023615) (lf 1135033563021803622) (lf 2023615) (lf 2023615)) (node (lf 14295834777) (lf 1008923975818674262) (lf 14295834777) (lf 14295834777)) (node (lf 16980599003) (lf 9445579717244617195528) (lf 16980599003) (lf 16980599003))) (node (node (lf 4093878299) (lf 954849991749959710) (lf 4093878299) (lf 4093878299)) (node (lf 139101174472861) (lf 1135012668878323776) (lf 139101174472861) (lf 139101174472861)) (node (lf 123710025162911) (lf 135800021213210) (lf 123710025162911) (lf 123710025162911)) (node (lf 14167680482238152835136) (lf 8707854072781503954958) (lf 14167680482238152835136) (lf 14167680482238152835136)))) (node (node (node (lf 1089541) (lf 3359035) (lf 9445795899922336022554) (lf 1089541)) (node (lf 125906229436549) (lf 900818890849321012) (lf 125906229436549) (lf 125906229436549)) (node (lf 1646665) (lf 8412580074508629049372) (lf 1646665) (lf 1646665)) (node (lf 1621361843396739112) (lf 1071941381091909658) (lf 1621361843396739112) (lf 1621361843396739112))) (node (node (lf 1269899) (lf 3219847) (lf 8707854103567829532742) (lf 1269899)) (node (lf 130854635823246) (lf 1144024269602144328) (lf 130854635823246) (lf 130854635823246)) (node (lf 64327672045637) (lf 9150449844055423057960) (lf 64327672045637) (lf 64327672045637)) (node (lf 2056419) (lf 1112519965682810988) (lf 2056419) (lf 2056419))) (node (node (lf 10671562903) (lf 1026927927625547800) (lf 10671562903) (lf 10671562903)) (node (lf 12416622761) (lf 94568470151196) (lf 12416622761) (lf 12416622761)) (node (lf 6241869851) (lf 8265042160611307880494) (lf 6241869851) (lf 6241869851)) (node (lf 114852675792889672658288700) (lf 8707863076682223829000) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 120956816408724) (lf 107213927809064) (lf 120956816408724) (lf 120956816408724)) (node (lf 4228341791) (lf 1144040758854008934) (lf 4228341791) (lf 4228341791)) (node (lf 8657838173) (lf 891811141637423112) (lf 8657838173) (lf 8657838173)) (node (lf 17248821441) (lf 8781343814799604269076) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 13221798021) (lf 3227975) (lf 8781541981979301953572) (lf 13221798021)) (node (lf 11745419427) (lf 1144021519816441908) (lf 11745419427) (lf 11745419427)) (node (lf 745551) (lf 9150611967044938924060) (lf 745551) (lf 745551)) (node (lf 1941613) (lf 999902477677985843) (lf 1941613) (lf 1941613))) (node (node (lf 7600842271574581174410) (lf 107212853870620) (lf 9445795937305731367006) (lf 7600842271574581174410)) (node (lf 1466531) (lf 1008923977362178134) (lf 1466531) (lf 1466531)) (node (lf 16443416773) (lf 9150611973642008690728) (lf 16443416773) (lf 16443416773)) (node (lf 16980582645) (lf 6051198663690790535176) (lf 16980582645) (lf 16980582645))) (node (node (lf 10268893321) (lf 810733704162213916) (lf 10268893321) (lf 10268893321)) (node (lf 855787295844221082) (lf 94569275457576) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 68725718605909) (lf 9371846808334429126708) (lf 68725718605909) (lf 68725718605909)) (node (lf 139104127525053) (lf 6051225688587089690638) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 122608365592719) (lf 1035920282600914984) (lf 122608365592719) (lf 122608365592719)) (node (lf 1581121) (lf 8412471985918548705304) (lf 1581121) (lf 1581121)) (node (lf 15772459235) (lf 1153019920025387016) (lf 15772459235) (lf 15772459235)) (node (lf 3195149) (lf 8117450179329202356244) (lf 3195149) (lf 3195149)))) (node (node (node (lf 10134610055) (lf 3277149) (lf 8781532987974186729532) (lf 10134610055)) (node (lf 101716168319113) (lf 900827140743299136) (lf 101716168319113) (lf 101716168319113)) (node (lf 7449731143) (lf 7084333437505344225310) (lf 7449731143) (lf 7449731143)) (node (lf 13503584176538450182222) (lf 999906881429028932) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 29139004497941) (lf 117657408987222) (lf 29139004497941) (lf 29139004497941)) (node (lf 9002857885867424759956) (lf 1117015865977405536) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430036119) (lf 1135009372222488634) (lf 14430036119) (lf 14430036119)) (node (lf 2023655) (lf 8781343808202534502408) (lf 2023655) (lf 2023655))) (node (node (lf 120407060603027) (lf 1116978478823964700) (lf 120407060603027) (lf 120407060603027)) (node (lf 11658630518499585720348) (lf 117659288076374) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 1008927827197329564) (lf 9298167929425630068808) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 9445881521099734106334) (lf 8191201123528620867598) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 6510092313) (lf 109964250415176) (lf 6510092313) (lf 6510092313)) (node (lf 565315) (lf 9150296715071022415900) (lf 565315) (lf 565315)) (node (lf 134706081079493) (lf 1112510063769780238) (lf 134706081079493) (lf 134706081079493)) (node (lf 3162395) (lf 8781713109969049321492) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 1597573) (lf 3309873) (lf 8117459189826991996954) (lf 1597573)) (node (lf 95119098552483) (lf 1008913530592428078) (lf 95119098552483) (lf 95119098552483)) (node (lf 98531217821735768226848834) (lf 1116987276057837596) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 6913040457) (lf 1071938082557026324) (lf 6913040457) (lf 6913040457))) (node (node (lf 92919001325701) (lf 3309935) (lf 9445624786226239815748) (lf 92919001325701)) (node (lf 385039) (lf 1008916277022687304) (lf 385039) (lf 385039)) (node (lf 1843345) (lf 1116987276863143976) (lf 1843345) (lf 1843345)) (node (lf 958547) (lf 1062970470351863900) (lf 958547) (lf 958547))) (node (node (lf 6641530511650192507012) (lf 94568201674776) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9076653869361316282518) (lf 1135043458626453624) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 16711950489) (lf 1135030262943416416) (lf 16711950489) (lf 16711950489)) (node (lf 17114816699) (lf 8707745983091911983112) (lf 17114816699) (lf 17114816699))) (node (node (lf 6241361941) (lf 1008893187278503966) (lf 6241361941) (lf 6241361941)) (node (lf 139100905906333) (lf 1117002668415320136) (lf 139100905906333) (lf 139100905906333)) (node (lf 140202699612319) (lf 1112467182413004808) (lf 140202699612319) (lf 140202699612319)) (node (lf 141304359002337) (lf 8781650056275731136526) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 4630585349) (lf 3309885) (lf 8191201135623248773156) (lf 4630585349)) (node (lf 8412526037914533249156) (lf 963869285632622644) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4899512329) (lf 8265042150715703230492) (lf 4899512329) (lf 4899512329)) (node (lf 8255283307) (lf 1153057304628690970) (lf 8255283307) (lf 8255283307))) (node (node (lf 17985404932) (lf 3441021) (lf 8781650087062056714310) (lf 17985404932)) (node (lf 167130062766120) (lf 1008922877850550356) (lf 167130062766120) (lf 167130062766120)) (node (lf 12544200348022960848916) (lf 8412616109902717845544) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1859763) (lf 5460875831733246869512) (lf 1859763) (lf 1859763))) (node (node (lf 14429642899) (lf 1116999920173121560) (lf 14429642899) (lf 14429642899)) (node (lf 12953526425) (lf 963856091828633628) (lf 12953526425) (lf 12953526425)) (node (lf 8255135771) (lf 9298059828740921819182) (lf 8255135771) (lf 8255135771)) (node (lf 141304224768221) (lf 9445795890026731372552) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 2080595983) (lf 837761898996252712) (lf 2080595983) (lf 2080595983)) (node (lf 8523341855) (lf 5829873772398985314328) (lf 8523341855) (lf 8523341855)) (node (lf 141302345490653) (lf 1112510063367127048) (lf 141302345490653) (lf 141302345490653)) (node (lf 3318163) (lf 8117306064141126238228) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1543577607) (lf 3195211) (lf 8781641061171104284708) (lf 1543577607)) (node (lf 15503515783) (lf 900827140340645946) (lf 15503515783) (lf 15503515783)) (node (lf 1695939) (lf 9372080982320913285148) (lf 1695939) (lf 1695939)) (node (lf 1639378441399517284) (lf 1062952878165819452) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 1204243) (lf 107213659177000) (lf 1204243) (lf 1204243)) (node (lf 93091568025198314593337380) (lf 1035945575126450262) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 121510330671253) (lf 9372080988917983051816) (lf 121510330671253) (lf 121510330671253)) (node (lf 16980549861) (lf 8117233999950018412552) (lf 16980549861) (lf 16980549861))) (node (node (lf 12416393353) (lf 864776899690758172) (lf 12416393353) (lf 12416393353)) (node (lf 1126004372998078618) (lf 1008898685172187176) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 68725718556701) (lf 9371846811632964010042) (lf 68725718556701) (lf 68725718556701)) (node (lf 9445872513899808129212) (lf 8707556835206096961550) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 999903581552459918) (lf 1134999474403246120) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8657575997) (lf 7379481339386699038744) (lf 8657575997) (lf 8657575997)) (node (lf 8634112179769926238370) (lf 806225706689396750) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3326221) (lf 9445615752638705991700) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13356032135) (lf 3211615) (lf 8781541995173441486908) (lf 13356032135)) (node (lf 828755251310133384) (lf 1008911878976176192) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 7449731087) (lf 9371729702649489375262) (lf 7449731087) (lf 7449731087)) (node (lf 13503584176538181550126) (lf 1071964470836232243) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 83417800140907063963435012) (lf 123158389719136) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 516119) (lf 1144037463741677664) (lf 516119) (lf 516119)) (node (lf 16711868629) (lf 1135012670757371968) (lf 16711868629) (lf 16711868629)) (node (lf 17249018101) (lf 7305649318299359805448) (lf 17249018101) (lf 17249018101))) (node (node (lf 6862900449933387776138) (lf 1144000076588236828) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115557187757) (lf 136350985748600) (lf 106115557187757) (lf 106115557187757)) (node (lf 1826911) (lf 9371972920119112007752) (lf 1826911) (lf 1826911)) (node (lf 2105473) (lf 7305793436785970806798) (lf 2105473) (lf 2105473))) (node (node (lf 1297089473536049176) (lf 123158389948512) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 1630403) (lf 7084306414808068325404) (lf 1630403) (lf 1630403)) (node (lf 1099008066820260036) (lf 1112518859862933518) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3326235) (lf 8117306067439661121562) (lf 3326235) (lf 3326235)))))))
set_option maxRecDepth 524288 in
private def p36264 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b40429187131d297652e81e293af0064016841300521bcc382833b068e04941848305016e02d43c589d7025a45944cb916d15a1275e1a389d70c4e249a8b2c0b7016a04b407d9165156626c4042918783c63b6c52ec4f314b9459638987790ef616844c986270d12269a6d2c0290032049423680b7016a458c2ba812d13b6369407d9165151e26bc3c581e30b422c928b2c7910ab2459453a4da5959a1e4453c49db94a21e4451942b7937e1b6436e82b7147e2914284862d146d0ade01586dd00321b6411f86db0dae26fc23680290042276c28485050a1a02bc2ba8125056e36948b9cac10c5a2a5a6d2cda5042224d45848aa301f615648b2c0851dbd36966d289350c5a249a6d2c0fb1f7e3b5c2ac8085155d298e4a287831281286e01580210ef21dec347868909ea45ca4edc6d90dae1aa437989bf15b22b944ed8ad50f221e0c53e8ae9078e18843bc868915b9276e36c8ad904221b6c55c802b0dba006411f80290042147c28d8125125e02bc54d80fb010a3b5a303c341068e181c27f85110cdf29f449781f715a9181e33783470682181c4958ab914f214140fb8abc8cdf0cec1a38341124228cc51f850503ee2902303c02900320cec1a38125068226fc01086070dde275c07d866f0a1202bc1398da48cdf0c2418280b7016a29f40f581d91335181e1a08307060a26fc05a89db0cde29f45318607048e461c50d466f937e276c00c833b0e020d04016802b0a12104c3378a750c5a2a0c2ea8aa78c0a17fc33582388cdf006401083470a1202bc28289bf13b619bc4eb80fb00520cec0928309060e0c143798465016e02d401691890d6e185c44581e303ee2a7c8b2899e93b719bc014801906760d1c0928309060a02dc05a89db03c62a9a8c4c305060602dc1af8505137e19bc4eb8307016a07dc5328607048e28748c3c68b0575275e1a38341060a1bcc4918939125e141449891630f16251438986890ef119be124866f0c0e275c531c305060602dc531835f0e3e1c64574878515c92a9e010801912722b744d380fb0a1202bc5539165810a45e24edc02900320cec1a38125005a00844ed893915ba03ec28484f3015e104c5539109810a3b6c52ec4391db9276e124866f0c0e275c1848305060611b423280b7016a298c1af871f03b216b24ebc305060602dc28485050c4e2a7c52e878b06be1c7c559466f868229f4284862714e9181e36a82cb068e1c041a08321005a00641d68363060220b43e3882305c20b7c07d820f042224bc48f89350a12141420991630cde181a4dfc9db0de6461c4e789bf1382459436b8705068e07dc48d49bfa30e273c37980b7005600841a087050d521abc36286d90dae1b6c36e89d313be27244dd87830596278c1e3877b0ef20d7c2bf868f0d1226fc4eb82610e1a1bbc2e8831f025613d44e684a3221243928c3c49f11b9461612e868b0c31460e36b8704a3030f1c389917da2fa1dea8bfc397037145f62368465016e02d4016802b004200642d2913f03b145ee37382f8a2f302dc05a8ebf1dc2073476a42b7803200b420a8931157a2bb45208a9f080e084415b517783b216928bac145063d45ce130831ea2e302dc0c68ed4a2df10747f2516d8b42078a8b5caf508da119454591410f221bd48b550e185aa43828b5cb1d0e261ddc3bc83d30b4945a616a86f50e3e1b0a8b3c2d305e90be616982f8a2cb277c4e08791139d458e49889410f22248a8b0c085119d457e010801922bb056c057515b963a2c843c28a8aa1c31c7c8705159816a0a7c76451578c8219728aac8c510d9454e3898778856f021477e42b5856a0c4c15b47ef913a1fba8a8c54703010bce16982f28ec31d84354875ea29f0b5438c835ca29b0b541ab46038dee09642ee861487e7180c355860687df0fcc18283ee996f32ec65a8787196d452e37285fe8f531ea41e3877aa2930d0c140488b89e610c231ac84f0c6a1efe3df888aa28f2244425c8a91095451619e828122870c4c1f544ed8de213b2219c3ff086545065908af50f162a2a141c2550c3109f613e8307050544fe09b81350b4a11b401a513d816a035289dc25d0baa185289cc9c50c4a2a9a502ca050c4a26d289bc043226b02ec899c2c122631f5c45b881aa1c702d406980d5015a02ac0a083cf0686438a888c43d2221165e2cb81dca25f22d4408512d87ee179c01f840c8f7b02ec3ec87bd10961032895c5e70cb544a619a83eca24f02f42b191258fb6448e44e8876a2431b7c36148158f7e205288fc64b08e14476427880d91062032409c8b71025446e03491198552031a877d0ef1025445e30086950c2944562a68470a1d7010c87580baa227012c135843b2223018c045510f8c8e0a84143510d809609b42f68216a2170cfc1f851098d4a21bc883c8bd1145214e45a8852a20b190432d51038602208c462882ca20305340fd50ff8066007420a50fd902222d43ea50fb80d2031a3cfc3d30e261e7a87cc0c721ef116414350f58faa1f8645a87e0a1e722d43fb50f18ff243be45b87e2a1db224c44187dca1d7085c3ec880b9152202a874c48701a9439e2ac86cf0e6d439625184e88f3f1bd42cc879f0ef5438e37b8255063d43861e6835ea1bf0f3438f835a8463124c06c4223844608c401a50dd84ba186a86dc2550c2908ae27c813b0a59087e10f822b0069) (ReplayFast.packedGroup 6 0x2b28b2c269016a0374484516388da2ba62e38576957b171c2ba4a9f8c4e2c443348a798baa17fa394c019086e00840a380af028e10dc29685c7003200b42098085159218b458286e70c4e2c442ea86050bfe19a458e872914f225dc07c855f1dbd29e605b81b68e53051c05b80290032048417585c703710ade13489bf08ca00b401082b70a1e13ec55584310c4e2c4453c86f70c5a2c148bc83130e5129e613489bf056e13ec2878aab08ca008401684310c4e2c4437b8a8b230a0af45144a638c5a2c1215bc6e905a609a44df8af5056e2b8437c84fd094e2aac5318a8b22821e4458e87130d86189c3168b110baa2c12531c269056e2b84280893d15ea0bd458e878316420f1c4ed8a3383da26aa4edc0b7016a05048b642f5866a1ba4169802b00320bd215bc26915ea1ba416989bf0056006415b833513b62c843c18b1d05eb0e4417a82f709aa1d84334866d0479276e1e38729a2520e3450442b789ca2a2c8a0916b0d122c4415b893d0cdf145c3138aaa856f07dc57a4269937e119401680210de60adc272826907b619bc28a86db0a2210c451b870514820c1c1a08627146629243c586190d122952337c3db04d20adc27286f3137e11b423280b7016a19bc52087290db21c141828309068228cc4ed878b15d22952394c3db14821394016802908da12bc379846f00562914394870506060c141a08a3313b61e2c52a87130d861de434485de8e531bcc35486d713b629443c18a55078e1de43448621149119be1ed84e508ca00b4010851b086228dc3138a490c0e18b452246078de61b648bc83070e090f6e37986dd06761c12134c2b709ca1bcc4df8465005a00ac014802100320b6c30387050db21b6c20c823f04d2147c28d8125015e10c48b983db126a19bc55143db842218b449380fb04e63b5a134c02b05b6006437986070e0a1b6411f86db0dae1b1435489bf056e09a41ed8729159a2b043c18ad1078e1de4344862115891ca64df82b70de6181c38286c50db21b5c36d802b05b6006411f83db04d21aa43948b090f062c344cbc3c707e11ca6236857509ca1bcc31687290a422abc3c18ab3078e45f2394c211064a0b6c0148019024a1ca453183c70ef2188434489388e530b2c378812f01f60b8c7df88230b621f1c8b243db88da15d4016801908320c9416d82cb0de200a455e8aed15f2128c108862d153e1484092893101f60b8c7df8fbb10461ca42f288a084d30c9416586f1132e29e455e8aed15f208441b882df104a1f043fa862d153e14848b1812f01f6054c1ed826894f3265c3c88b0903ee458c290862d155d297645e87f4932f11b42ba802d0032106416d802914f229fc5418a8f04221564823840714ea1484092916301f63efa303c9bf05b60adc37884e50de611b423280b7016a00a400c8303060a0c241a08701068e181c28d8515024a265c52e8a7914fe248c36a80fb025e45dc52c918715262ba453c86d514fe11b405b8575151e15647d8834f04d1461e37883b904d145de05b835f0e321c7c547878315252976272802d005211b42578309060a0c0c3788a5d025e07dc55e86d501f6461c35b917714ca1c648b48af90f0a2bf28bbc6d50de245da8c3c0b706be29948bbc3ad04d122863e388a10d49459643690e4a2c345543f94a5d88da119405b80b522c1265e15b84e508da181c28a851b068e0d041848305137e0c943798465016e02d452e899722c3458c498878b128a2ba638991770ef5265e1828325132e04bc16586f1016e128c36a80fb02a61fcc3fa87c70f8221b4412886721ca0b84260836106c616c48a68a6494bb1bc453c8a7f1246128c36a80fb025e054c3f987f50f8e1f04436886721ca16c42604607868e0d041838305056e139437989bf08ca00b401084310c0e144452e8ae90c4e458454391790c5a2a0a8b0c465004200b4218830722c245948bc8af10f162c628bcc5d50c2d45963168b0d0f162bb28b0c3071b4a07dc5784da58d121862574ca7503ee2a7a52ec92322c624c4493878b128a1c4c3bc86890c4e24e2303c2b709ca008400c8347015e0d044df82db0052049429286071256249c51f891914ba127c8b04ab9917a209252eca5d22f203f448a80b714fb171c0db4a5d816e16ec0db891501fa45c251fc309060a02dc05a81d88c0f006401684130c0e265c53c49d78e3e1dea4cbc309060a02dc05a81eb03b2265a303c12f09ca1194010802d08620c2418283250de202dc05a86d501f6442453a86070b82078c4c983b104d30c94165826f04d2440c171492f8f8e20b41804607825e0c2418286f1016e02d40a98ebf1daa1fcc3e3886d21ca15fc0e681e313250ade37989bf08ca00b4014802100320adc38283470676181c28885050a3604942098ab9147e24bc2188a9b015e19be07d91088c0f1bcc15b8705068e0d0430385090cdd181e37982b70e0a181c1a38341060a26fc0108019015e275c27f8a7d15aa2a6c3c8878b15ca2ba438987790d12189c56e49d78de61c1419d834706120c1405b80b5005a00a400c81250a4a104c4eb8a41157a24c454f80fb025a021476d8a5d133d275e3798705068e149419d834106120c1405b80b51b4a275c51989210f1604b452a916d1311275e00c802d082600a4379870506760d1c092834106120c1405b80b513ae29e44918a7501f6)) (q (ReplayFast.packedGroup 6 0x2be4363866f0dd60d841c6839306fe26fc4b58a65059603dc1da910305c11d7e4fe89ed1262273c015802900321c4c336875f0eb2294451986df148225ac08f823f15da03dc108916293db461c57e89ed1f550e0613481df0f1a1e1c8ca89f9070246045088395162127e64ef89b513db0e544c2c66d0ec10e068ca83c703be1e3413486eb016e0cc41c08a0d128245f45168247130a27b44fc8a050fe61f1c4168301076a29cc16a837f06ad281605b815303e603d40db897a93f302dc16482cb059a26fc539838d06ad27b60428aaf093a24324c2c12f025a2b944ed89ae870346541e386f50e261de413481df0df61a241c085270dc21d741ca8a04870346541e386f50e261de4344826903be276c4c283810dc227a634a8758930b0f1c37a82d3066a286a1c0c029003204941c087610cda28121c0c0b714660e041ca89f912a227b44c289e901fa156c0b28fb0a32b077c3c9878704d219bc4f88a930cda1c4c3af839f1555464e549879315f922be45888aea323270437a86250c562a1c541918d8d12175430a83130ef12b56097812d15aa276c4cf5187a3022bf43c08af8a3031e343c38b24a2fb02d458e517380560084344868f04c145ae4b5878712fd29263128a48a2c702dc7df81991f5109a60ef86fb08da09a42bb852722d606cc1f78fab22c63eac4988a7f15fa276c0f5899ea2d7077c134846d0aea15dc05b81b514670e5c1cf8a32a2c71e4c4918a9313b645660f6898e85f70b4c17d426983be135426884d304d13eae3c3878914fd2c7634782b4962b1c4c3ad4b11923e2842570c2d3066a0bda15bcae1056d247e336829284d311b405b8269036a15e48a7891f16220fbc5704b11816e06d4520893112d6299407b8369031a3eaa48fc0b7036a0b4c17b8335123e2b863c38793152627c4389866d0eb5247e4988ae112d509a61348573123e24c44fe896b072a2b860f88a7e923f1e4c555839512a207cc48f4aab924607cc4af4a5187220e6c519c9f10f2627f2134c46d0af219bc519838f04d128ce4e7878d13bd26fe520878d14a124f655c88ac8cdf0adc57c878f14fd0ade3c68793151d09a6312862b04d21e345768a3315e109a65848a331629077e05b8269056e19bc0ef89bf0b8e2bd449e84d50ae606d458e879122b22a2a49ecaf5127a11b405b8029003204942ba81b5072e46324dfc66f03be11b405b89bf155606d4564c4d515792aae1348a0903be0e4c13489bf163a19bc54587910b8e2bd24dfc2690cde077c05b80b50ae22bd44df8397151645040f789ab154f04dc54fc3d303b126fe13482b7149a02dc8a78a6f137e0d8c1f78a8a937f09a405b81df137e0adc526866f036a03d42b98ac90daa155419282cb05c220a43e1886b098a130420284a315c2142c8be8aaa83bf19bc15b81df0052006426a812683bf09a44bb866f056e29344df80b7016a458c26881df15ea07cc0f481f5127a26ac545813714c70f140ec41df88ca00b401080190a26143c27d893d015e2aac21880f72211076e0ed831503bd28ce2ea8aa68cdf09a405b866f036e45dc4bb466f94c609a415b8a4d137e136426d8a33155645cc33791870da62a7c582466f937e09a415b8a6314662aac8b9846d08ca02dc05a8029003225dc08f85130a02055457a91810a02144c8b591410d1219bc5885181a302168c0ed81e91355460637a9180a2e729340148019163a1b448c3811f0a2605748b98af4a30f03d419282cb016e02d40dc811106c224f41708085104a1f043fa8153025604bc0968ae1135613ec0ec89db078a4502519ca63137e09a415b80b70052006428b811f037228cc8acc393141128ce28784fd1465298e4df8269056e298c52683251592461c05b80290032049c0dc9159163a0e7c5045187816e06dc4bb80fd22cb068c8b25159949a2b2436a82cb016e00a400c9191036e06e407a812506c2147428582e115ea2b84414855909461f0c43584c094c709a415b8a4d15921b544df8325059602dc016802900322aac2098a63230e2c743138b110dee175455386a90d5e46440db81b901ea04948af815d06c20b8441487c310d645642838af50f061e445908a8b078e286a8acc6f715561194016802115c210c42519185098628a421c843f22b146465648a4d005200644bb812701fa157c8b24aa780560064553518f83f646263eb88b71005461e4df826915560064016841322fb298c36f8a9ea2db1b7c33485ff0d6e1d62519caf5151645048b587910d122c7458887130dc21d6433486211609276e1e989da8e533eac0cc8fca856f09a405b917d12ee28cc0db8a3304d245f44bb872915560adc05b81b522da0e741c7851d0b762c74545893d0f0a2c848c380b7016a0f4c0ef4a3384d245f44bb810f127a46240d985c715ea28cc8c6c1f7151528ce57a833507da0f14519518984d245f44bb872923122aaa8c5c6e30eb9462605b81b9073a0e3c58e8a8b0f22126c57a518783d626aa8bec2690e522aac15b8ac9137e11b405b8029003206248be812102b6147457a85770ab606341398ef0a2fb062415b846d15d245de0d1819d22cb02dc0c68fb08e5309a415b89bf005a006421b84130e5224f419c916515ea18b458286e7153e2c748b9c7910f062a2c4cb8b20a2db11b405b81b7036a0e742ba5165a2ca10dc00c8021093e) (q (ReplayFast.packedGroup 6 0x2b8417c838d04791f061e3910a8cdf00b400c85010a16104a14ac1df025619bc8c383c7221603e2095c0f903be02dc095829514f9140e3c78a2c85c30f344cd4295816e02d42e081db0a0e147428980f5021e056c14a86c90d9628ea14ac503003200b420986eb016e0a544e489c5139a26ec4c184a302620b843e0886f21ca13ac21e843903823bb2170c2cb016e209443382e109820d842aa81b8852b140c53a8465004200b421886eb059620ac14a836105c2208c3e3882d0c5e18ac89c8a9b13262a8c37b91790262461412283010776285214ac2cb016e06e42aa829505c620a43e1886b098218bc2518a9a852b083c108862f13ea2a8c3358294905718bc54b47c58f8a20aa281c331065226ea134c2cb05c104ae07c851d03be04ac56e894c825704ac07c851d0a26077c014801904d2140c47081270b82171c24f8920924f1bd4389877692431b8c48689110f12269c4e0490d8dea1c4c4f4877691c302dc05a91650b76076c48689211305140e095850311c124863178992921b02dc486818d1f65243605b80b5039207047a148e18b8e4592281c2690052006407c8513024e0bd61c883ee84d304ac07c851308da15ec0ef80f922ca0574134851d05ea140c3c789a685eb077c07c916502ba09a40ad851d05ea29b43c0890d0feb02d406e475f917a219a17ac0f902ba265a134c9df0f1e1e044e0899713c504ae095819d129904ae07c851d03be067456e40f983be09a4470812b05ea1fd407c87890f022a3c4ef875f124225ec2368acd0af62902490c0b7036a0e4c50640f985ea278c592878f1526263c568892701f603e452a892112fd249e05b8927036a0e4c508492788da15ec8b2897e924302dc1c781b48feb077c470812b04d200a400c87f513c62c943c78a93124e263c4904927805200644c781248feb077c0958269005200643c48781151e277c3fa875f02491fd601480190fea2486090891b871e0fba3fac9df0ebf143c281c62f155d0bd64a08781128904ae13481df0052006449c8ae50256140c17a811e8a07171c57c892115ca245448d916501fa24ac287862f124d04ae13485c704d224e457289670a062be409589bf131904ae49c850315f204ac1348ae50962143c4f68085146e26fc4b1450384d224e457280290032047c49c82690052006457282f585ea0482095c1df066624e4134802900321fd4572812b01ea047c090815307220cd427d83ed078a1d7a095c2691272077c19987f515ca02dc05a8af912ae054c095812d0a06298c4a44503816e02d4010801922ca45c42dd80af03b6140c3af495784d224e40ef8ae5016e02d44ad8a3f03b60f142dd83ed13f20674519895692b7256c4b3c49f11a5256e07b89888feb077c49c82690fea1f0441289670d9212c4199802900322b940908af9096200a400c8121016e02d457e85bb03b62b144ad498983ca262257ec4b1131a2b1616580fb05c20d841f74967927209a4562896715cb15c4572496780520064090896715f228ec2e389be95f30b4c1c883350dc60bda562c9ed03be24e4134856d158a2b9605b917e958b143c5628add8c5e258a562c50f0ada00a400c82f5023e26fc53ac62f146d27b649c8269016e00a400c89c90ada27e417a81b913d9281637b9178931f143c536493991c209a40ef8939131e29642878a050f12278c536c62f1565281650289c094b302dc0148019024204941ce81b8940b143c4d3c62f14e9263e49c80b7016a26c449189a7131e17040ed49b1816e06dc3c4894503e225fa49cc0b7016a16ec2b881db12721e244a281eb136124e605b80b503b6257c49181e5131d238613481df127223824fcc91b005200641cb839113d9269e05b81b714b1263651d8a4112ad24e64fc8a1b0e261bd44c685bb0ae21ddc3448a051272269c0f58a5983ca257a4b9c62512e52816502891a931b1c4c37a86fb131a29242e0877694930c5438986f508ca00843ba868909361a5421987590d5a1b8427c8528931b27e450d87130dea266c3bc877b0d121a3c2bf859515ca0ccc3af8a0514da0b3452c81eb131928164e081eb130527e650d87130e4e1bd43d485bb13f21bd43d4859522fa0f1c4cd857f0ef21a24572875f066629b416482cb140a0cd45244a6d8dd618945128a6d15ba091c1da830110661f0c43990e50c5e2b142879138935f231445548e184d226bc2e388e095cb246c49cc6251271269e31289a6935f09a45728941151e07ac50d89ae95cb09a40ef878f138218bc24d8a7492ab24343c788ec91c309a44aa849f11c12b568be88e494e70fc418382b094cb02bc06e4a4181f2459250dc0b7016a16640ed4a058dea00a401087790ef6286c8b9859922e9266e05b82d50e3e0d7a4aac269016a00a4010801913360e341c9811f12aa248448a916501fa24ac28780af01ba233a4aac99b04d2077c00c8029071a0e4c08f837f06c20f1c8be8a0507e228fc4aa895b931207944ab495586661bac16586cb137e25544ad8949048e0ed40968301105a1f1c41182e1146703ec31789670a1e258a502c019005227b608f89bb129a26fe07b916493370f1c89483808ebf04bc096899a87030a4c01580190cd608fc147426983be00ac00c82690702273c49889fd066227b456a875f0cde0f1c8be8a1d048e26fc149828f07d619ac19a823e937f) (ReplayFast.packedGroup 6 0xd5e16a8356935f456c4d78a8f0f022a4a4d7c7890f1e2c924d3c20721d5267e2f6821a90cb219422e435787960d5a4afc0b511c124c604587cd91521f32491c2eb04f924562588574918726bc461488f916e223a14ac77f052921b64af81f7122916564368a7f0b2a24c2436c99f10da248a4cfc1f722b1266e23680b708ca02d42d485a309ea298a4c6c3c70f4e0fc24c4c0b5078629ca4c1c30707e10d4e166816506a525ee166835292cf0c2418281d8918b2314461495b8a7607340b44955862a0fc248cc0e302d1242646e80ba909322dc42448d9816e02d446c4905a28e103247bc7d5017123c60b488eda1e61f52472c0b9081623763ef884310a123661e782b106320762467c85711521f92382c47900d202f415bd0f5018900b601680b70032008405a82b7057a237406e849d093e02bc4e7815703de2a7c4c142b7a2fa02dc00c8021016a26e415b80dd093a127c0578a1d02ae07bc54f8986856f0af456a402d8e0a02d415b83d7005a008423288cf1436246428e85070a3e10c44768465004200b421880b511e2239447b8905121210744aa829f1f25233e05b802d005600640108465016a23640ed85a107a6076489f88fb03ee233a46cc8d903de23ea48cc8d903d6233a486c15b01551c1637a846d016e006401480b5121a0d141ed87050db6127406e849f014215d4292812513b645dc0db85951229209e4588826922303ec1344837918a20da486c0b501ba127424f80a10a56276c2ca893110db07bc48c459583d607dc4cf42958b2a0a5424d849f11e1165614a85c701f224ac14a8595093e2422416c1991f59165643682950052006441685070b2a2b9409083ef22ee0e544a84595852a20b428386f910da03e449580b714b245dc0db895f13621c4c2ca877b1492249a416c86d01f224ac14a80290032127c486891112ce0fbc1c8882c921b03e414a886d125610dc2328021005a10c405b8ae503720e7c4ad890c922310dc2328021005a10c400c84131221243600c802d086e104c486891191da45b4469490d803200b421b841322da18a458648ed8dea1a2414148d38c4618a4580486d852a15b428986e101f225ec24f890d125600a400c890912221e244768ae507de0e4443688d292f7170414a496791da24243c4891092b727c43c48a089283095430b48e187862382436c11f22ed20b6093917711a51f1e0c68fac85c304c425184ea85771bcc8c14295852a03e4015801905760cf41ca839105c21f1c34d42e1852a0aec1c8839501f20cf4015801905c21f1e33482410f8309ec1d0c31307e10b8607c82bb052a0e441cb8395067a24ac2378465005a00ac00c83f106260f1c1e1827b05021f1c348824108aa1b7c2ea85ff0826136426891768577250407c892b052a11bc232802d0056008400c82f50dea1c4c170897b060a0c34189831507a629444c6899b0eea21b41d0882d0cda0a444b386e10eb20a041168433082a0aec2ef87c090db266c07c8295128224ac17a897b06260f4c528898d062a0c14389839f13121b7c33487590ae621b44ad8522933703e44a0892b05ea25ec18983d3131a26244c7c6690d35263637a846d08ca1a246d2892712ff13cc2d2497b805600b4236846f01f20a5449582f50e261bd43bc86890ef611944bd85a509de263427a894110da19b41cf8291105a08b4280898f0f2625fa4c7caab14fd263638986f505a61b8c4c686c30cd2177a436c0f912560bd434482e10e26250414a84650742262436f86690eb215cc0d9898f0a5a1274436498f8686142c0b080a10941263638986f505a61b8c1ce86c30eb2177c2bb84d1045e0fca4c4c97f0f262a0c30e8a8692ff2bb430e8af092f703e449582f5016e02d44ed81d906120c6409b852b12b7259c07c494181f224ac05b80b512820bd44ad89ab13b60f4c0ec8309063204dc295896788aa0a024adc0f912562bd44a081ef1515255e26386c2928b1b7c3348758928303e44958295072a282249cc3c507e1238612882b0857711b415d47c7a2d625da3e0c6c309f21d14295852302b6138a15dc4c70aed0ade1e8868f04a20aea14ac2b707b603e415b82d3066e1b8c17b87c10e261f1c14a875d09aa14b405a88e1014a037215bc0f9056e24ae3798345230524861898305050120b623680290032248215bc0f90f821f1c15b846d0052006441689218aee049c8bb896b12be1e4c4bb482d8f8203e43e382b7105a02d406e88e1921221b647d879311d920b605b8029003206d4415c15b02491f1e19e83c707d51f061f782f58f8e450215bc0b7056e15cc0dc42b78dc202dc8a780f9056e0bd4389875b0f8219b450447c18dea1f0217ac0f905ea4504412c6f30f830d1438242f581f20cf417a83818de61c1217ac33d08da119405b8af514de29344bb8b2106d20fac1e289ab0b5216140b2900c856f1b841f787c70e261d6c15b866d13f90a5623682d30dc60ce417b875d021e077e08a8576825726bc43640f983be0bd43c98787052a04ac07c83810f82278c31786250c562acc58c8b0d0baa1b7c334844f0bfd0e0641287c685eb0a5409581df005600644e7882b05ea18943158af115da175436f86690c0208e41ca838085eb0a5417a882b83be04ac4e782950f8e1c4c37a86250c562bc48c68aec904b1c4c8c847c79f56464a3e1c02b0032)))) (q (q (ReplayFast.packedGroup 6 0x445e02e9118a1cb017406350e3891a01ec06c4a9f8faa1f8414f80c894e716a438f83cd06b1277e15490fa919b07344ad88bd8012031245dc48d00f6034a45bc0c700160a1a45ac29f21f522c614f80c69153124c8b1463587ee18d2453c49313bd22962478a72914701bc87147bd808a1ef244bc5d5222d08ae37c822a8f870cd43e142e18de20b82445c4891115102e1fb840a881f0fdc207440d87ee1032274c6f109d1222637890e48dfb1bac37e44eb8de213aa3b6c6ed0ed91da637687688ed71bb43b5442787f2109a20fc3f9083d10961fc842488470fe421142dd85960b7216fc2cb05bd0b8e16582e288430fe4210486985aa2a7a422c491230120f6422883c8fe322c43f84843916221a2420c8431081205e4218816901f210c40747ff90861ffa3f5c8430fd520c645b8830901322dc4044873911221ca435c88910d5216e444885a910722f4451487d917a22ea41cc8bd1071218e44188cc907f220c41f4133915204ca42bc8a910ad20be45a882e802b22d400a4861916a225a42fc8b510f91a9645386a490bb2294352445d90c61172419c86108b920c642f845c905f217422e430190660c023f8c83106011eee417830082671fc409940158f7600528dfc0b7016a076a8a3c3f7087e179c01f9146a1f711e487d518580a210524ddc3fd1375250637b8940a2a71bd48a951518dee46123d4c6f50f5144ee05b9150a25b1bdc89d42838dee0a0a0c1c0b7030505fe05b817e830b02dc0c24187816e061a874c43f225910d61ff8434885f0ffc2174231816a08c206cc0b501b11dde37a877686bf0b541af435d85aa0d723bcc6f50ef1060605b8180895f1004257477d8dea1df2079c2d901e50bde16982f68c2f1bdc30b50dd8dee437230dc6f70c35184e37b8612a1b71bdc86d46158dee185230cc6f70c3110c61ff84308bbf100c2ef441187fa104220cc3fd0831105e1fe8416882b0ff420a420d85ae083206bc0b501ad034e05a80d2946702d487444f98df213e226ec3fd09b9035624980d48d6b1ad451949cf87fa273a570c48715c146f63d5892a81f31dfc07c489d896215da44dc89b1103227444051bb90921f2a26ec05709ba17f420c51a98a8a46a258cc3f7163125fe244897e913f220c44f51b98bc246de32089c8a36b1d9433e441380a20ff42688453082546ce029823ca3630fe421d8b1880e301c4039831ea28f10347dcd1470cb51f4e42187d2816701040218fb8816302c400b80b2a35f0ff42688057082546b63998562a20f018c50a424386021a94883882e8477090c00e823a81ab02d403c82ad01a946ae0e7831ea353150c36151a7800a002c04347f78fee22d440081fca34b20543fe48358602211441a47f9916e1fe28d1c02f0249468636b875aa33f0a4c121519d87fa104a8c0c0b50a9a074c8c0519b831a068c805519984e602328cbc7cb0faf22dc3eb519587ca1cb45cb5193896214b28c8c3fd00ae10528c6d0710e5a41e28c3c0391b493eae7d580b894a302dc52850df85aa437a8c1ca81152a1e1c546487790ee227442651818302008c069517f832e06ac81351798e3a1dea8bac7330cb945ce01c827322e302ec89882c6943b00e450e4cdb99b633443c38cdea2db44c4161435b85aa0f2c1ad516b8e662e5a5c6c34d171945965cc8b930f0e2e528b1c0d70d1e16a28adc5b70ac5456616a835aa2831b0c56a840308e144fe16d8124a2730c1c159512987be0de2410c8431041207e05e881f0fb93eae3eb88b70f96369613991109147228c3524b25804a08f2590c5e10cb52c6602285e70f792c5624f849b1721023e0138470811b023c000808c96230c541f44905a256179c4824a7580ba29d257ec7db100e080257ac1030fdb22a43f64af181c605b2438c8b110e12b9612882b286b30b541ac4ae1816a01bc06d80d2912702f43ee8883112611648954a6d83f21fdc45a8800903f220c40f8a6c95bb11c456ac6530ca21b0a568c3dd03f92b3655980ba958b005c0128293047929761fe805108a61052433ca5d10cd2ace3ee8883112644aa557c14d0076038c07f4a738a8229cc58a85a8955700c42384a9f8e320d6254dc4030d852a5e22a84a095270cfc1f445b18b62158a547c2e902492a2e897888c9233115c48c4a8787fa11444e74a7f8f620fba3efc8430fbd201e44e880694fb206c1614811902222d440c4a7584e6022a539c5410ee216fc2d44a6f8dc21d6a536c273058d298e05b80eb22a129661f282c294ab068405e4a5181d615340c04a4d807202ea524c45913d9290637c86f50b5928ee37c86f50b4528de2f385ed20d128ce18786bf0c2928b613b80ae8c6b18d42064a1d81721f543eb88b5116e1fdc3e581690012022a50dc1931231285601c808a91e306344e680e311e11fee44e87fa942309b489b4a0d8e0614aa4f6c9ed0175282626c812093fb1ccc0d5865d13f343b405e49f585b20b5c01a49f1817227b6876865c93d309ac10949e39106224c32e49df8d1644f24edc03904e644d24ebc883103d239602288e4939f015426f8412939b01040ce80b89393010405f90ed0cb516ae44188928b4f16ac23085a6938b118c23585a48b271c7437a87a50b261dda4e0c68d0d0a11c24dfc6f5079a275a3bdc6f50ef526ee0288453082d26e61a2828093630b4c087833905ed) (ReplayFast.packedGroup 6 0x4da68918566a6cf121c250536580d210828f9c53723e521de43b85649083210443d5363881621dc2b053618eca31520acc15905ce047a9afc64105154d760cc935b808a02e29acc44d015e1434218535787b608e29aac68b26a7097430a535184a209ea9a7c54d03051c5e01a89f504ae0c7a38ac7150e2e11c29a6c0cf03c14d2e1de876aa6930a6402d80d8a68f0a84144531d808617a498e53458e1e25ea9a1c6cf0abe1cda9a0c38f07d94cfe03d848d22794cf6384876a92231b3c1968371122135f63ce83d10d1e454a6bdc9c10ef1330e1ce89b086b705cc1ad4cc19af6330c660861d197d35ee6be862b0c4a35ea6becd810c4235f299dc7130ef516c629885b0a67315042478470a66f010c05d5335800202e2999c5e921d520ce1fc8832a643172499053318e4e15d24e2c9c50b460f4c3bc52cfa59e4722997c5470aed4cb623585768b7f16fc3b8532b80724ca60d180b88ee3123c3b851f1a3e21f22993c29901ad4c9687a9116901f203c44a4833a39618ec419532380c646ae01c91aaa6431d342ba531f8922169298ec65b263743b405d53198fc22062516c15914594c5e23e81c901912b761ff8adc920b0fdc4825315804602ba989c54d03c14c4623e853b24de1fac4324a5183a6294211ac6e704694c3e1038216a61b03a418f52e38c82451a946c29925191ffe15087fea2b31c648ac4817828e04923ffc64110ca1ffc40b92e2a23b447410b530b806a042412047d38fa6022a984c1d501a54c1e0118124a60b002404353038baa1b0a980c7f910264b8e9718168a5ff152c2a492c89167477c32d4835906a22ca97ec04b0bde103a97dc06908f20312419c85710654be627b8430a5ef223c40152f5910a1fac9374235846a459a979c4d925794bc62c684e508612b762458adca5df0aa406452ed853e0a12975c29f25d3190414352e7830a21a40c048a3891a01d421988a308614b9603a83ff089a222a971c00f050d446623f9118a5c312e4909887723fd4b7e3f2885723954b7639685b70acd4b6e18c82b2a5ab213442887ef0fa64b5408052d98af215dc37092d78e2a1b0a96ac00901114b4e0719284a5a31c7c1e68778a59f0f2c0c252138092484a966c6470cf54b2e2a8854f259317c42fb86c2a4b7018c01d843d24b64b1e3e492c590a6472a961c88f25694b068ff926f0fd621ea95fc479037e460295ec44523394aee12c85dd04194ae623d867aa56f16ec2ba52b58c76196a0abc15f02ae0c7a959c7d713994ac636f8600a55f2734956c7dd0b564aa2955c47b105d4aa6320912aa54f0ce417b52a5880e2a12951c02f01be08fc16d80fea54307b4080529f855a0abc18f529d899e490a94dc5410b7615da94cc1d503ae0c7a8ffc5b323fd4a5e15e8c98a52b06bc0758184a52711c40c2872106b14a463e587d7238d4a3e14c81f9251b06f406c528b844e00d2944c82305bd4a1e18281dca50b070429d8168a44b17242ba51ab833a489492d4a8f82ba2a3a437c07700f20c7a29fc1d1235514f629e853f09822176435885c89d3128c27484c10ebe21ba941c4d9233947be29b81bf23de05a2940c025047d445656a9114a4ff05740aa831ea4fb43bc064527ba4de07ec93cc8070fcd49de3f0926ea2bb01348ae526981d649a293ac07f063d49be23e926ea4e706fc48c80c4a4e3038c080526f83920312936c0eb24d70134934c4d502b60482933c4ef095d499621c925ea4c701a423c81bf031a498690680c4a22b02dc88a4869879621a292fc0450bce497692280b8a4b70534044434f869e0d44121525991ba473a92bc7ef0fb549560e688f0a4a70cf413d525188fa0734064524f844200d2926c26d134d492e23b860b083d492602285ed248f02ec922c8dd0819490e327864d0d854906022922b853e48ac87d523f81c6064c4ad51db8c8e081c8ed523d8c8e293491dc7df10c948e68d486c30c9e11c291bc629181548d6418887ea4670ff42385231851e324a504c055141148be017823ca36717ec8c848cfa3660bda094c4790c160aac21188cf21f5048e094801b024548b68cb8a14a4571f8c3eb80baa44f17e42f99226a453153c3615227a35215e42bb874112ad488e9119186a44b465c05c5113a226488e8cb8a4ca44306a425c88e4a42b10e490a521fa1ea43ea90ec7d7017d22de3ee87d5102a1f8445b521b8016031a90cc043040e02fc90bd0fd221d48562f6840ca42712e420548b5916a48463f187d70179483e02b85fb0831483687a80bea4170a844ed50f78baa1852872d0f721c9472e23b91ca9017202c904c7d9017d445e23f9116a40f09cc21f808b2376102a902c64f0c9a480e26484d70d85480629b816ca3ff14c42b051fd90a247ee3ef80b8a3f317b421f840ca3ef12a407951f580ea02aa3b8c7710b4547ce071819502d147c63f080c4a3df1fec3f380c4a3db1b9427151eb8e5a198288ac48f222947a63728600a3cf114c8ce51e58e5a19728f1c4f3085d47860098286a3bf20bc44651dd90ea15828edc2ab050d476629b816aa3af06a402080bea3ab015420c51d388b6158a8e8c5f50bfa1b0a8e7c4b9081d473636c85d50c012bc629b8af0a397182c21148598cf6227c42c51c981d606028e3c0390171471602a84df0831470e320882ea38314ec478518180ba03128b1c48b0861)) (q (ReplayFast.packedGroup 6 0x12049bb54398d2e42bca158f1f2816106c2e68b8522a22eb2a1bc2c7226202f296fc47f28563c7c21b844b2136446c03492dea8671b64412489ba8563c7c23e84752865162e33f889b0b151fae3f5858c833714dc1a6819b234a4d1aa1ac39307dd4c660649319058550ce7c29413213550c60d180bc85cb013c1728277047150be103910ea857276c1509173285642baa16c7550d8550962a0848328494f1604281f880bf017c9e2542b8d2e0f94858542980be052c043542780f600d2a12c5bd0b5135ae24f8d6aa75b11f49d65423853e508645893190581507e23f8697215d50760a6941b87ba0802a0cc19f22014fee1ef93faa68f191c9a348598c160a843238858a82f123403d88bb086206f4272858ca82b0a7c16042f386720bcaa09c0db282528b60278a2ca82701ec246933f089a10cc345869b0b9a12828f1c48923c54f3627993cca82311a401a540f82b602c24d8c6dd13614e0601c9380964b005c592540d804a180c219485988ee2164211540b8c12182c84d94098902112ca03c075086522162ea86128fd722143f580c4a80b120444e54039f0a50060378a32a58f018c21e92c722214ffe15493fda26602f29fdc73106f1066e1a6819b02d94fe61758238a7ef06b452853f5a24a02f29f9c5f90be61b0a318c6fb07b618dc31882630bc208ea9f8c7330c7627c29f7c3950ec14fb60e48cf0a7d7124c03d860d08652aae05b855106aa2aaa903c479240d4ede2e093b6a78706440b441a5834a16cc29891aca703068405f5327837a4c9a9b2c04508154bc6298885f0fc216cc93781c900b64bc2903c8530fc201a49b280c509ca4e027d5c46b0cca15ea712c4810b8e227622484a08847018c2114473853e276a102c20508e622742098ee49c4316f4250489d840a171c239844f0072227405c87dd0b5611cc1028e211c4a134420885e114923fdc711c6690be217dc8d485749493116432d489d840a06240c681a11f6e3f442a385790e4e1d5c5248ff68fa3062444e44739fba081423985c71c463f9422484a10fa23b9497280db1fe611f47a9488b8e3635ea3e8c03f010611cc10285c7089210fc1398fab0d323fec1f2888b00b6022c3e889d7058d222e1f283ff111610cc7f985b5197a358412a833d05013eae22c91471fed388e10285c71fba11cc7d584a108aa388a7d5c2050b8e11e47a980db1c473b9401f80631c4612c49034e23840a11d47f985410aee06247d542059fda08147f284791ea64f0c06d8ee50072388a427c84f0b5619629e1c473040a3f9423a8ff30b82128422a8ee5089e3f7401f82051fca3fb4711c1a31f5508162398e211c4a4f0c7f9847d1ea601ec102844b01b62b842198431114644f412e8141009e0a641e7831f1f8a3fcc23e8f5301b6057c0588263226d08161028ee51fda00e40d191fb09624f0c7f991ff1fd9090e35584e2840b3b949e18ff308fa3d4c03d8fed08e6115c2248433086213940d1932b0b661f743ea87d90fb6275c42f87cd100e448c2b085630d9e08147ee84b308fa3d4c23984571c3e388c21f827324ba023450a85e502a2052c0308243037a07ac06c82990589090e2c781fd07661c24121420588ae16cc99587db2246158c2b088070fb21f343ea885f0fba203401c847d1ea611cc70f8e23082246742f080571f8a09ac875821d001608140438151029644b406c81bd0b1e07f41d993e9a20624429f3c1a327cb158c8fdd1fb10f54f0e1ff847309e61124445842f002e01fc9e1861527c71af435585d5082a138a9e1c44907fe222c03e84f30b824b949e18525068e05829f0c3ff088a222a9efc07b26f30ffc445469f834613169bc80bc897f131434f84bea7bb04c444453db8ab21b3c26253d98e121da29ebc3290df949d603e9274a7ab0c6414053d381420d0c0b053d1919a1f529e7c481090613e29e6c5410912168a9e5c44f08214f2622a815b0a594f0e22493c2a78f08ac291408980c610ec04453c580c224ba8d1c053234609029e1c4f30a454f0625184c08ba3174412153bf831a4d6a9dec07b091a10c29ddcb47168618ac59a4aab955606129dcc44508214a0600b9280a76f120c250493d927a0b8a9dac1bf02cd47e63ec884b009647e29d9c053024a4ec6017823ea75f0aa416053ad839a46029d5c1b302454ea636486fca74f15b43708758a3e316647b6c3d30ef933fe67f8f650bce3db267fc5ed0bd23e1267bc057083133c602e91f1011533be0718041274205b2675cceb19fe33bc1b18cf699d74e9c678836b19d54e9e1b3837119d113a62c184e8a73b04549ce53a5808a02ea928c74f0af9233687987e108fa233290ed25112b61f8c001921ca4bb011492e53a3827e00d29d0c7fb273f1f6c05f539d8dd20be29cdc709267a1cdc9ccc87d118d4e5e3e286a4a72b1604444539384e609b478253918f8a23029c7c83711714e36022890908154e2e02e808aa71301f4219538780a6047a3dec3f70f7943c62f385e91c85256e92890f112b54c36029812302420b4c986538589f210a4296538387fe4b94445807b01b90ade02e82b6a70306f42d2537f917a05a29bec1990a6e05a29bdc1a923ae4de68928560a6ef01d4218537589fe10c29b9c3cf05654dc6161881b10321f5c3f080bb0002030a9b7c18d01794db60229328a6d702ac056825102ad) (q (ReplayFast.packedGroup 6 0x4972094c06902514b4e06d8ae126e65002953c1bb166d4a0e0ab80ae8c6b182c31a526988264222809d269202549ee49a84551e2d49de2408430891312242385271a32e0232918c1070069466e02e926ea12b14c42b14935a41624d2849c8a111721cda49ac93520f2425434a92e3212545f62388a9b88022a6a3e9c43f0fa529d621f8a748847188421147d384e61f4c874516fa1261a5484a511d83164b4a87cc8a1117132360a68b0d831649c2522c5e1232124d65228935244642042219382926b423c49a8f7d1613017401c8b0581762c0693b87d4926b423c91190810886120401c807b01761f6c403893513b6410c14c805701b246bc97981bd21123f4c2d9941895db178495a4a45889e29148498039126a410c8c885e104e602ec4ed922322e61f743ea87d9053242042d587e10f9a4cfc32d8f7d08b201748c081eb010d2b663058b9c926b2914849826f12692b061fc853108ea20ba553c44f23392a8e2cc877a953f17842084a83889e2d72522c44f148a020c8d9904304de09f49184a6980aa113c9414a45948a10f48404a45948a1a5484a844309020a848d9904304d6020c13e8c8d212a0ad41038647221e01ec409843327c2226430492b9211d291622191b3051d288623e92f094030144223919c93a7447420647eb839211f42d985310fd5273e22789ce934711f40624989853e43e23e9c7d310a125be29892aa92bf10f48e54935840e4cca48fc26d261d24062f091b3220a424a059c5c7120249bc3f187d7016606240ce818d1fa6404c26a932e81674d6c83c844f235e273c05980be9203171c000805d1e2e11544808fd309aa056c29683db024606240d780b927a2404a480c1c908fa2a7c4e648e1839249ea46cc06f15c2226ca0048d381d605fa41ac70d0e6d20ae36982688f8706848cd47698b064f72232c0fd0ab64f02158c6e9022a4a9a0f1c6e9022a1f0a016c1e3005a0ac454141e383c62c2448f8a008643135417b402d805a078c3d88b0885630c8457681e3161207d44b7839f1401078e01681e305621e9c54142b186422bb415881f7126909fe041827e85630c8457681e3016e02d40f78aa71345078e1908aed056228840f18a8303de510a190c5cd00590ac601685cd15da0ac40f18a83120202d40fb80dd014224d2158c9d303c60af454141e3961a1bb4016877f056228841de81e306420d0419f8335067a28fc5828935148a274c4d186c70dfa0b2c123812d10690ac65868709005a1dfc05b80b512be0f0c4e987b5160a0ad415886c7066219cc18c86fd115623143b58769077e15fca0541e3961a0ef4384802d0efe02dc05a87b70f6a2bb458286c708ca274c19886fd115623143b6857f0b0a16044d18ad9078a05040f14465805a1ed458287b715da1dfc150934b119222bc43886fd05fa0ccc49a846504aa234c55185170a162b049ca8ad888cb0a040508900805b11bc00c802108ca00a405a882b01f20a54584802d161a1e143c0878315062c1457688e1067a0f6c28f851b0a2214145108a45070224d45518ac1024a2b6421886ab01f6250458086910cea45ba016c82b01f200b419e8996805b20ac14a802d150520ae415836107de0f74541482b816e02d441588d9031a3d8a46cc82b053e28844c488d91506079c4d1482ba89a28044b78399073e50d45228b0915060c8c368882b053e288453482df041e0a4432b917c94d30e1c53483ad104620dca259444905725bc05b8019005202d448080dd08aa10547c4804526b61f64425840f0962513c41581b6a89f11b455e544d816e02d47be9013053e2884a25c1bf2885512640694478fba02eaa22c387073e29a4a1e8b08a733146408f517d816a0ad48be8673161a0ecc384933d27321cd2a21c8d9134551063688268a87f043c0da53d78d964f5aa1ec70d12f550ee1e8877ca8731e14a15c7090ed9507e1e4835ea8270e6c3b042b7856e471aa05c1e313454bf638483b310461f1446288c10eda16cc39b527da25e43cc144828508b6003c0b651db90fa22b2514c47f24fa476a509c0450176237497e49af87a24cea281c9af22fa284c2818a28a78714dc9e188ed0179500e3a78578a6ef1c3c3b652df80720174948d291011544c619b86e7045e0be24a4c94902d143963ea87e10fba20548724595a37e165288dc33b05ed39f619d86dd22cd252622b80c491f71f3404340c7831a06fc4a4400d801a031a3f3c8ff11f600d2064ce7b1cfa50ac78f87e71f0a01bc57080db2802032422a889b879e4daa064d42b1e3e1f9c7c280db28020a6406490b107ca00dc0268fdb033a0b0c89880be8fcf0a7c06490b107ca4dc416181bd037e072440d901921521f5c2a680bd031206748e48fda81931a5c857942b1e3e1f9c06d8f850552507ca0580c92136226c88d490d89aa1492064c697215e50ac78f87e701b63e14154941f093a502c9c190a90392032444dc7e9113e4b323f3c697215e50ac78f87e705320aa4a0147e7a8563c7c22a87e72152120c2e284a09103013448647e78d2e42bca158f1f2816226c3f385af0b66428c712845526ce426c7c2911b00d21fa43f2889f10ae19fc2c084268fcf1a5c857942b1e3e502c3f38f85282650048a885cd17591f9e44d8697215e50ac78f940b25be072406487e90fce227c440867b08b6163427294392136) (ReplayFast.packedGroup 6 0xe743ca8ce90bc239fc45180b924ba1f7441f89150bf217cc1bb82c91b3251248d4843908e20ffc72948a38bc239fc02281a1033a3904451924699d31e541ce8487016a011467480b90fba20fc1bb804501721f5487982d105920b346cc94490ce21d043a88a9b08e214bc2a3816d1c5933a61ce818d03121e5434c83ef0d2a121c05a81a1033a38b470694490166398c2a38a510ce20f942388e57124e1d9454a4795873a121c0228e55211e4fe405c87dd107e1e542f0925d1cfe24541bb88a3886e0b247068053087e10e46d888a31ca51e5602280b90fb6448c40387dd10c620fc1bb94490ce21a6439380b30b6e0f942d885630f2a07f472b852f0ec606f42e085a8922b0ddc720439d808a0e742f08ce90eae39fc6d089150bf217cc6dd80b90faa1f64879884b081e12c470587570592365c8d48abc9c1712c416882cd02da14bc55e4dbb9b4243f432386951c6d24560228e2b031a510c05c81c10fb2392442585bd0a8224542074da18eae06c42a38ea299d30e742f082c91cfe3684719925d087e10e421b8dbb043238ac6d38ce91c6136ee1648e451b7633a47454da1873a178424380b5059a01149d287dd0fb22054425840d081e12c470b9455211e382c6d081ad1c3e43f40ba81730c7227bc2384da1a8a210fc59b80db1b41382e847839d0bc239fc70581ad14a239242d98b3728af127c60d5455859a0b3c21f82851b760a649b24e17873a17840228e7f274a1f644258e17081d0e761ce875728953a8e2e38578873b4e943ee88151d46068c1ce944a99d3013c451c0db11450e7616682cb289a0e2c1ce8ce8a8a705b422d90fc9d470b3c88786951d45513e07581ad289d385e25881890346385c722945181d6513e02982eb024d513616682cb18220e14609544b8ce2512631c90fca45315449144e1f85a20b34167804507ee02ec87e87dd0faa191c40a80151c3e0a1402d8299046143f616682cf008a43f405d4af5833a2bd2a23c46b0ce1395602292d71ca9511600f80330471510e16882cd008a06349d08166a87303ac0c3540b88c619c28b3c6e722cd385e0d1819d1c2d387e751908f1c3d500637c8141063d4fe60d081a31ca938ce0d1818d1c6546d623d91b4a7db10e420653c385d608ea4e9c04b13a54bf63c192fca4e7062c93951ef832247ba454c0b51151119636a846494530aac51453b583324f0a9bbc47d27d94d6603a9358a4ab14ec92a4cef832633ba44bc6f7112d41e601d907893d300f44f44159809a05629a0c33526814d361e7934ca42b012c90a522187ee48828e7c049239d0ece1d99438a68b0ee49bb526787724d12578c54924cd06560ca8af09f733ee4206539d8922075c1e880d8a6cb036ca00535d86724e72661c6e319854cbe16682cf0c8e0a2a73fc0451cfd4bb65dd8b990f1e2ef2467c8cf04754b5e05d87dd107e0dda934c439239543f687e828aa40306bc9365081826e078257ac04505a20b2c57a935a9efb01147be94469e2f0cd41f84e8f8fba20549af499f808a0b3c165899f008a512273fc0bb0fba2034934465f911a197a6e7c5310b19040e0cc81029b371b9c2ff421983324d74476810385a20b3490040ff85a20b3410c8e7f265e4d6c3ea90f32102086473f83f7008a0b44167932f26b61f5400a80691d1e120402e8dcf0896016c05b83ff0fb21fb407f8ea3211e387c02692ec81ff02dc225848108623c5c1ff8d9b05a20b24165854708e2176c9b281af1c3e040c07f84b1028e171c29684f10aea1b5c96b53658a8e112c24082d105964bcc70f810309622ba2997c2191cfe01141fb82d1059e067470f932f002a1f5405d532f80b601a402e8e8f1b9e12042258e3725e701341ff80b725db03aca068034a2df175486d42198432373c228916e84330b4416782cb00ba00e49768ea325e6387c8eb81a90fba1f543ec880d002a1fb41fc81031d1e12c49dc92bd0bc2015c10c52f3a5da3a8c01c805d05a20b3c02a932b0faa4bcc00a42199c9e09bc10c52f387f24bcc74752eda5da273c70f52ed8072067483c92e18fde1f6c4e64e37831a38da95bc44d22b9423e02282d10596475c25c908ea4f7014c9fc5259808a49648eb5269859e0b2c021821aa2df104c0288ea322de46727bec8151ef945be16882cb0962136470f91d70082423e0d48af595ea1f623e8d3650fa24d6a844c3f711c942069da8e36a0f30b441659043829a03fa531c1af14c5404e223918493d30b3c16589e89fa70b3c165804304250dde16682cb03420f741bb4f7d859a0b3c9764f178902501a734c5c726cd24d62a092b6923f151c0d8857a9203067c97040b3926a3c5c059907924d202cc83c89351e2e11448c285e128621f742d5880d1202410c021891e91b3036c46c4e6780a211448ce84b1113716cc298937a816724d478b8045016627349b680b91fa642240c4818d009a404a059c89b1efa01143ea87d910a6212c0599081087201a420691cb0bce45ba059c7d50902226c7be927b126a3c5c972908f08fa4bc40599088913749ec02289351e2e39a473380db00de2b84a00889b009e01348218fd30bda4cbc840940b0fb2212c8e78e252111502e49a8f1700de49ec7338e6915c2036ca00889b009a27347e9532f926a3c5c037927b1cce39a457080db2802226c0268fd3033a013c82185ed0872))))) (q (q (q (ReplayFast.packedGroup 6 0x11249bc54e989aa4942a73c4d515d153962f6905ca4ef01d4225927684b71c5c12d831e8a6b14d42b154e380ea113405788250a5952e624185bd297147ee02281ab23f616c639885b0a95f191ca57497f8b8225faa70c18d2051537e1c28126a9bb1d5c33848dd8eae237295bc075256d536e1e581e09e8f06740d08f46a9b339f4092482f85b220ba8e4c1ad239152be02294aea9af0b4c16b8238a9ab12440e980d2a81f1154a0754d3837e23c2a68c1a3033a3b7aa67c1a103463c3aa66c4030bb611c2434ca631b7621a472254cb834606747df547f85a651faa64c8c50ed9531e09b8160a98b1d8c8b287890f162ebaa61c43f08723cb2a60c045234952ce22484329c7752cc3304e399c7238ec18f54bf87b608fa98dd31b0cc152f635c8758803b00bc00e8126a97714c47885465a8ca49eaa5cc541240d52de39781a713e152d60d380bea967011498d54b1a4ea4de28a3c63b228d52be23f94ad855622de45b80baa43702ec3ee87d5102a1f8490d92e8a7e306ac9f8527d869a065c93e88f690931f5c42487d0a95715d44abc4d312ad52a60d1915aa94f06340e08e54a2b71cb48ad4817a90e070440b44f5808a15d42bc84b1031213d2a52c547036215e2a51cee509723ccaa50c04d11b1527e4cf807b07fe02d402689f511b138b61758e2c9c8b06bc722527184d649c499b4e3788f638da84ac5b32129274e2a689d2a93b06cc2be549b835e2942928c1b324a114f629b853ca7db01142f393eca93318ec895545981d251622abc5570a79525e0d4872d13e1441e21d9106951f014c547439d88ea0e72a4ac273258d47768ee87dca74306349d09486a92717b492647bd8bce10e43de54918b6a523e1f28200a91b100c105803483ff16d41f281fe905f0b4c0924645808a4ab405d45398c8a14e4417548b84ba1862a44c547030d521e0c69284a90b129c27c548382b64da2a40c15b09aa14b2a3fc335063d51f603d848d08664cfc12e8e0ca8f711ec1ce547985d2048a482c641120951de37c86f50b4d51d63998660906320c444c539da73a1c743bc54738f42454aa38c2b105ee1b8c2be546f8de614aaa36c26f261d51ae31d896ea8d31c9c2be546780be4a22536c1c114da4472a32c02f270d518e31d8477105d518631d847710614b5601f814d242612e40cf92d4a8bf1edc1f7545d878e1df2a2ac4cb28a94da626a8fd2909b4da4426545b8e420d720c7c18f069a0b22a2cc0eb03b951560768af0a8a7082c2ef5451854238caa26c263047d1dc62778770a8971d242ba53f9a7f23bd2a24c75515a92176251885d2781197631d865ca8871dcc3925439847e00bc09353ab87ba4eaa9fcd11d1e6d4eae15082c2a6e700bc120534785d24eca40bc1fb01be205a96dc399047d46962f391a4862b0c5496d532f878a0e4c1f4530985a60b5c11f52d780064df2955c5e70cc1139e31c865c853b0b4c16b86af0d7e17fc11f429b8c16382a0a4c27704ea0c7a099c29b053a1eea035c0e100d605242738132a52b06b40c2528b8bc24412917c137063d3eae0e08faaa3ff06cc2bb4a8b8bce190454580051f71477644f8e0aa34b18ec7dc4a8ba5522a2c9744e0b8c8e382a87ec5a10f71423e01782389fa70bac9d54fab831e2b427bec3d107861ee24cfc48d133d3a8e2d59104901712440e9880b030d39fe29b8e7e9d170a6499f45ad8b5a141c2d4467d854219f2447c88f0cc139fe0c885609cc70abc0eb82309cab0f942da81fc9ca7051c2964e4f81d606b40904e498a6216cc0cf84b923b939162a3857a9c83063c1a69347234a0b2271bc1c10a761632447c2c7111e206a719c3dd031e0d34161927d103138c641c87ba9c57067c7154e2d81d606b49c34e2b897247fa70fc5470305385e2a694389c1b22ec9b9933e9c170a8433d4df3878a0fa26f5c3e5058d379e6ee85770eaa46a26eec5790afa134c8d44dc1834207f26ddc547252936c61f081fc9b5b02d4037804f13e936660ce818d03463ec26cbc237251533a600d922e9823061c16c80f124852bd60dd9439037127a603b930893a7074c1188023030d267e37b86f900f610d246ecfab0ce113d605f88dd0815075629b85311de5051603b81d509ea03a40aa8144922b17b410389d291471bdc21a4423834647fa1cec53b105d0dde298864725550b3e3ec87cd0faa214c23a8423220d0b2629d81c102d5086616c82d5030905be0b782c91efa0b3c0228915017637ac3ee828d101a44346f3416f808a02ec3ee8815107e4cbc1bb82cd21fa116c164804501761f5487982d107ee0b3c00a805b090e1f7440a8285053203640de816f26ca203414682191b4e27a471542199b42011416780bb0fba20fc40a8219221e0dde1bb86951cc5086602283f7059e0b4416480bb0faa005402d87db100e1f7440a880d090e0b3414688a30432443c142829926ca03640de899f03a60e744f48da6933f267c4f486951c9d267e0d18dad1b823f4c2d982bd03f9228e4cf8e4485933df416489151bd62bd44518df295eb3df416489151bd60b2c10c908f0346378c6ee81ad289a30441758de71cfe1784a254915808a4b5a451cf7d05920b4416680450eae228c6f1818d01721f5487994529147247c25884d515ea3772405c02301a51e56022880b22190e7672282191c550b2624380b5008a) (ReplayFast.packedGroup 6 0x1f742d5872d293202cc72dc6972119395e31d9550939f137c428c055257914f623f92ee81df14f47bb885101de40344e79073008a498c83d8e2501ba03bc8068851139e41cc022853d1eee498c83d818d26b61f5487987e10fba1efc26a85c728124adc9e4860904c646f437d85750c6614bc2f39565211611fc50dc695211914f6428853d139e41ca29eca1b01b63c44077900d031a4d6c3ec87cd0faa43cc02283f710a203d472b8e5b087e497c8c3919904e64974472908b20f6022c2f585e5001214f42e3844902d21a640f681eb07de358250dca1b2a023c4250dc0ef201a06349ad87d90f9a461c712907a90a303bc80688511eee06fc0ed8fcd031606d4063894b1666286c839841301b9286e02085c701de40340df818b26b623c493187dd0a5e41ec2d58579090244ec238485181de3f340da89cd0b8e03bc806818b01c61f743ec85ab0fda214483992d90962286a96cc3f70082121c4728101086e053425080db1e21286e3ee85ab10a241cc3ec87cd0faa43cc2e380ef201a15dc2978a1b037a2b84788814d233310fc8cc52b18d1644b2428c5c7089e1344208857d0cd2178439386612115102e92b935a81df03bc83d840b20e6113c20991af1e2240fc2eb8485258e42322ebc5c70a8e13442ba844f08221b7c8d780b7246619a4ab4440b8b8e03bc83d840b2ade3f34a8a8f1108aa214425089cd0fb2175c425908d0d2a4fb484548518b8e102cab78fcd01de41ec24384851eee423403489cd0faa214c934440b89aa3f3402484b101de41ec21c840b10a21f7c4e645d7aa2a273478887d501b61f844ef8f7681df151c05b8e5d1cb20ffc240847101de06240d78fcd008211242e393310bae41cc9ad87dd0fb216ac425913b0aea12c4269840f2486179c845513b8c721c9c332908b0bce19622ebc5c709a246bc9dc85750bae19a495840ef9cba39642248547227603bc0c2513b890202dc1ff854708e2008c07884330bb6171c96c40ef890203bc05b83ff0a8e11c4a6d913b0866176c2e38577094e4b6289dc02300f644eaa6dc0ef277a10c4011913ba9b644ea077c07d01de10c40a0913aaafb481c3ea557b8c1618ec23b867aaaf31a5c15a52dba5b608f2abbc68f07a21de2abad54f056555ce1e782b8a5670f3ca0051fd808a47f420749a38392268c95987e2aae313542e3956f8a8e06bc2bb556d81b65402960c42303464b0443d80012ad71f7c99452958aa24a52a6fd4df123d55a62eb8600a4370a7c90d55678026443aab2c1bf031a4dfaab1caf5269d12262a680b707fe1222ab0c2a12abf50c4a54c3e522d947fe2de91fea3d3005c03f90f7082945d631d91749c43120c71051e583a616a2809d4310fba1f6c2d5912323ca116ca544a01a02647a450045dd84b2177430b555d837e4beaa6fc1b301d6537c6dd555b8f6a0e02171c32701f60b8aaacc5fb14b9555e02982eb048104e609b813901a555563c08b96a6eb53145d951f78c9a177a09ec51526e9042e09e8171021647daaa9c4390251554639689ecaa9f44f41e780d2aa9b066405c554b8b6e523a09fc4ab027e03caa01c5c92805268e02e89a2aa9319044fe554780f612342195545816a124c0478230aa870014887554189aa048a886c00b2219509e05a82d705b20ffca13464b8c964ce2a9fc26d1b5d54f61c0852caa77443c150881190220b02a97c0b52a5d54e641388c8aa6f1b44a9ad2fd05bd38d61508e34aa670a341d14ead85423ab2752c2a11d4954c613682c69c6b0a7c7004e2f831638ba0f4c1e903da079461a41e997c607a45e24c3b85aa0b6471a8c3b1d5120be26a882e90171534405552f80de543a61dc54d030d30be61d836b185d54ae0d8952a905f01340ad882eaa5b1b4441a552b8a8e0862a94c1210672049aa5dd4bb1e1d00460c68010aa4f0684a92c18d201106962988f1a800f068431d81a510ea21ec4b787df000e02faa3dc045017e1f742d59498802343cca3d801125094a5607583552529548e4b787d4aa4312c4a27551f8c5a46daa8ec5db0c294cc62789330aa3706f41b181f8aa3306cc2bd52c5a34a526400092c5111953c614188850c0608f2a38c18d20294cc607894f0a63f0ce4a3849c583a60362277c4630b7613bc4e245f58a9a074c98f44dd81e22bc220cc4dd00ae10642f085f50cb246a4998495f80c6257a43fc1c1223a14ec43f5517926a2bc43a251c183824702a8ac43b2645544e0759294a58f00f413792c6aa23490ca6e550f87fa01444fa550d88aa23628e5c6470fba1f5440a88532395542e028845111b1472e143800b239554262f4900aaa0f27ac1088a02a9eb17a4a7a5505808601047dd49e9892227a243fc7f910fe164231ac5ed0c69402e6918c9b0c4a34920c9c1932015540e22a94a0a9c3068ca70550188aa39a275bceb51d6e0c7aa7fc6f90a4d1ca6394819703563ec2935c1b324d553f60c6819d1f6953ee0d18fe8a643135499054f9826e0772a7bc757294953d631d89c8a85b1d3ca5247458e8a50b27d7c19d031a3eba936c5ed24b10a2e0d1818d1de105ae0c4884729da49b4a79416782ce05ac007845b051553ce0c681a1201d4c4e9898184a9730e640924847833a06847e747d1a97216f43ea88470fa153c626384aea9df2cd43108b44917b06fc45e937ca9db06840d19084a9d7)) (q (ReplayFast.packedGroup 6 0x3ca66accd50c3e18b43148cd899ab3354311862719ad335666a862f1b2533763c18cdca6274c4c0bf549f84b2097c9184d878782313619c83e8974b157c2ae8ba49897157c2ae8d8697f3120c2d14bf197e22fe4625858918a92fe62c2858318992fc65f98bf10b022fe259ecba71682156459e4ba796922e9c2ad8bb0a7e301049f84c19983630842ac8c18a8db142c21984f8a617365c8b35231822648c2129c2532615518e12880cf2ae51c3e38788c505424d2a9bbc68f05654dae3298470a69b55ac43d53358c7219c2998c43f12292c160228b048fa315043e853238a8e4a8a922c03f248a293257ed32b03462bf2987c1c90a794c2e1278034a5e31c6c3bb52ef8366237296cc3f706ed447e25c937a843b02d4249911e842b08740028214a59f09b41398f00a58b1734a0252b98bfe1aa432a52b38d7a1adc2a952a7807a51b2047c487011e28ca951c3ff090211c28bec313060a09e23e9c05d007e1f4a407d30f101e44123a0c7410cca1d448be489d8b82120c44e4a738a9a385c8e48a728fd711f40d187eaa52728843ea932aa4bf063446687d5277d479e0e0818d231e4efa8efc44f276d474e02891e6a35f10f49915181887e4b5244dc4b9113544462698934a1230aac33d4157816202b40398156a10b0abc1184d21855a14fa4bdc70d0e6a4e3c4bd473d84a24aca39cc7390d3a1cf2190c33b0641346e1698337063d345e1e281e098df08a473e446388c2118c3924c6d98da345c63785891a4131b668d8c6d0b0231d268dc5830b0a346a83ec307063229a40b0444780a2111c03a80aea0f709cc1368efaa0eb068c0ce8fcaa01f0daca964fcf88724b121cec3f907393de6225949e80d707140354f138682556a730c0eb259d0b8e36a82e29cbf54bca854e53808a54125f1c13726992c5605b9292869f0b341a7458b88f6162a419c47710652396029930a9103006c951416b82d62204848844f08aa112483a8f1320fa00fca4a416b910242440b58487162a171c734918101b63c4c8078273292a41f4aa3860911ca41d453491af0bae06d413e829717f523961fb935b087e1f743ec88e50f7e1f342588637011a1bec7294b9b8e3611c258ad08502d62c5406d8f1326561f7444f900f110242440b5949520fa3c44aa380ef0c1211ec7054b15a9da4214440909102d6398472f8b151e26403c99587db100e2f8c53490751ef2173421f9495173641f42d98f1101dd3de60b580b307de0f942db81fd172206f421d907a97c7397c730816b162a3c4ca7684871f9e06ec0a68b29027205841a1827316692c56a7694a117c62362440c16b1cc2397c58a8f1300de11549b280db11020abca808fcf26d642140cf8be3809e0a5c9534b1582d62f8c2e385cd162a421405983ef086e10f421f83e520fa41d49de8a690a0e3f3c0cf814d03762f125f1c273201e05ac7bc907d1e221124aa380ef0c222f8c83a843f0d2e02cc1f783e50b6a3582820d547114f01ec4534be3810629a434b8fcf01660fbc0a683e50b6a32d48a48be2a01f00fc01d907514d23f3a58ac5cd01660fbc1f28b149ef309cc88887cb0fae46048e34cf1889e46ba0b5cf7902d610dc2278455089241d4789907d007e11e4139812926ee4444678909101de1f240df84850b82403a806c6890b4505ae7bc91df01de11f40e4816b230241043ea87db0fc2201c9778e55201a4242820d04126b641d28c0c84729da55c4a79504194d246bc8e9416ba08205ac3f18a018fae4cda0b5d041039211f4937918125f64bbc0058f1320fa42440b594090f2a18345009074a3bf4edc7bc938301ba41f40b588b4a3a73f3c8eb9084a11b09cc9bb490d8b8e2432807d2070a9a403a845c26b00724cdc47dd0eb0fb2002c47d5083a3124d6a3f5d2f10fd61f5499a507b917641f2839c44d110140fe31d92b89f9b0fe4a314f1188924f7a4c4c001000a262272dc63b23be4ad272cc6bd0c012bb627d93bc81df03bc8398e591e2210fc58c8fcd2115286e1f2917281df3964788803915da423450d908b0176488c3ee907b0b56110c07791910bc2396c33040efa11603bc841903f0bd247ac806c6970165286e5768a1a9f9b45cc34c8f7787ca02ca576ce591e2200e4a4a907b08862bb484591b3207e39761508a1095db39647888039292a41ec221863b01764c743ee903f0b562bb48c84e599cba3964806925f211a3f34845865d0c7622344f687e10002011488c90732a163dda7e6d2d920e6115492f908d201a03bc8418e5d1cb2068c9b687dd0faa1f643ed889f0fc2212c8918fcd207e013c46c8f77055211fc4ef907b28121a6430480b30cf616dc8e94fcd81de420c0d1826d0bda48549ff925920f63ddca4f8fcca5b3497c8468e5d1cb2542caac8f77227640fa92fd2d90d32497c84552d981de420c05990130d2a422a92fd00d01de420c809943101661f742d586970cba4232806d00d20e611448c285e11cb6422caac924d207d396e07790830e5a50c405987dd0b564ad472d513b85522842806d00d22760114077908326da1f64425840f0bce1a64845513b81de420c059872d21161a54ab0908ca01b011407790830abe02e43ee89d708aa12e47e68559201a422c92f8439227641ea92fc69901660f941f78b151ac144ee95b82630d3237ac059500d808a03bc841855f0172) (q (ReplayFast.packedGroup 6 0x44c08382eb129a105c5fa94e111a6544caad80cb140a4aec660494d814209f220bc33901020e441be838f071a0d4c60584af18320bac089841717ea307404a8b3d1982127c4a683f1078a234ca388c4d9632179c692862f193525366058113082e041c04a8081071a0e3c1be839107ce1a5ca3f860304be2814a899471129a179c016949e983b127c5d2442b808210aa60cc4af181602041c68ba693f706747f549538e1a08ac9c7809e929b2e944fb8953140627ec2039470895f0204257833902c2143428f8095071a0e3c1be8391183a0f141e383e711a6169c5d28c6d129a306260ec3390f6a0fc2257c6dd0de6302c040838d0672056c17c804f095e0284394947f07ce0f6a60ccba5183630846118783219912be19c86dd02b60be43798081071a0b4c25783db07ce0522605c521093a02041b0839106fa0e3428e850b071e25dc60c8d9516ab2ddc5c08b6f16f22eac5aa8b83117216046054c1981020e441c7851d12ee142c1c6837d06c20ce418983f10efe2dec5bb8b8116de2dd45aa86f109461b34166870d117e424c42185e50979300e457884318124f0413e8c96974b30646018ba51a3d300e2af855d1a1d2d4e60e8b530aba15646014c1d999233442ad8c0c97571e343c18d2896a72d4c6024ba58ab6344a5aacb8116de2dfc3638834967b1bdc75095091c8d11be2379410940b11b4233803491bb151c2a180f2812b171c04a4429a2fa0fc204ac081071e0e4419c857d022a0584040838f072215f49ae838d009e02541b6c2750e510256040838f072215f49ae804f022a0e3428084c70a32145c214846108da119c2a380f3012a0db2214c081071e0e442bc436d964a52342188b50812b013c04a924e86a702041c6838f0722511c1a988dd0a2615e21a9c36d08520b4c19c808107220df41c7838d140a3654a23940b2a2606140c18023078a5004a3f85a30d4e078417c8ce907e20d4c34982b2885302041c7838d167a2cdc59e80810852028c050838f2aca2fd259ec42902b636621b6c08107220e3428f837d071e2814214944702b60db41e281830d2a127c338951d1b322d1c5a1861d16890db619c836c94f304fc07984a90a4512be0278b25015910a6502808106720584175827907220e3408a82ef020e0b4cab28429062e511c34a86712a3a490c660850b095d28161898428892b01e424a497796aa2cf24b9c11502c125c63c68b4692c711bc338449586260c6c24a494d831a409a491c4690ce1125605a8717227910b603c80d2885706a48eb9257020910a619c869907e10d4e89e80a106a50db63db83f086a7020419c892302c1020619c808106260fa2115c3b706a5064e2c283bf2855027e1b6883481035594115943f19b2064c040833904f6452404f8095014e08bc1108235056218a44bc897700690ac64b8802d006908d64b1896500690206115943f032602045d58ba5093a4eea040c22b287e29fc158945f0afa33640c98c4d078a0c5cab98d951b0e0ce411a8a79085210b44a68097092a127406b80810856310c60f917f0c4a30724a6c3390dce459c11b82b105a64c2ca46846708d2142ca96442d92ee25cc4a644298dce0b4c50285d521ee0ffc21684290d064c2c236952c94f30ce43739167046e08aca1f8193056246745f78a7921ee1a4c1f74c5796922d2c3c08b4698831b243678c5a981723149a24c0986624ea25fbc78d0f0631725facbab17492fbe6048c0a97572eac31692369757315c3178c06845731341e28d87056208ac235818319860fbc912810e974f2dcc5bf862916f508ae158822b1986517c57c810e96a3185c6604af98a8e15d2115d45f04550bce5f78bf70c522fd2115c22b1b0e31341e2818308c205fc011833911a60bdc37386ab01e20bcc9a7819315f251b45a894ad05260fbc3498614974b364c6204b51867208a414080a1166d2be619c82f70dba0ac4291422b9b0e31341e2833911a60bdc37386ab05e62be40c9822b0ce208a41f781610d26028c226861b29de2d0a115cd87189a0f1419c88d302c20ce446982f70dce029c14994ac8327517c0c48c4d078a361c15883ef0326234c3e187b10af9064e1f78c4d078a55cc6ca8d8715f20ce417b86dd02c21aac35682b116a2028c291819304561a5c30a94088327062498f819296a3062498f8b5103274d3c0c94b5185622d5419c82f70d561ab40c4931f29da05fc0c1802308c244f45d286930c2a51b45a881a101dd2e96149918d1f9603bc7ba816b008211f490d4b5583122e945d34b53998e157c6684b5196a62eac5aa858116a12eae2c18585175555ce19c83c307d155ae1e281dc99b30ce40838cd898bf1e1c62f4c5398a2314c3c08c54a9db062498f8192a95b234c0bf8ce905e51ca6104823c832753b439481a903254f7623f863b295946365c0836d16dd2ea62c493dc96a72ecc5d4858916a5311e623918d02d5311e398872f214530f661e8c470ab230faab2c7b507b5556e1e28c449887169c5f880ee9813310c311862f1811310e6008625188554b625787250d85542e1fe95058cd217fa6cac6f5078e51fa62cc7870f1a3652622d31303b1302e6228c0b0c4e3162a80c9bb02c1043e08781baa91306eca4481b4a9db069c39454db8f02334a8bfcbfb0b4e31b48bf4d93980218ac6224cc199aa330266cc2f70d5a) (ReplayFast.packedGroup 6 0x27346d1417f8bc205fc32d88950fbe27345348da282ff09cc5b28b630c462a0a0abc6971d72055c50d8dc882af54bc9b28e7b0532011405d8a110fba392c4eb804f0582098c14e41138c462c1a082cdc90c820c3c35f86af1b6617fc2f380451f7210dc66a88a716a1028e34a8dc8812f09cca9f40958fba103c2d584b128d21982048c5a107a605043bd86b909f102061dd812d125d01c619c808107220e3c1c680950dce105c0c880710122025c0b0811505d6028c2148a690c0a175424e84a9259e03c664e8c930c46327a051c3390102025437384170322025c0388161022a0bac05180dd016a0f9c2ad947f00f248c42ec8a690c09028e37c849d0a45027e5d78bb10f022eca04bc081071a0e3c038833902c2044c1758107022a03d40488191082e0df41c8836105a625dc051849516ea2cdc5c08b6f16fe025c364828b013e22fc4218c03097e142c21f8b7281471be437a8b54812f2e040828b7e812301c40c88081071e0e4419c89730af901c60c88417012a02041c6838f06fa0e440bf8ba705d601c404b809108da500c8bb8950812f08bc175877f0dce0d8401884672806304c0c28d99181e25a44bc897d12ba253c6208c090ab212ba048c07101022e9c1758095046e089c1178191082e0e341c7837d07220d8401a80910dee1acc07980970a2e52940518e19033a2fba051c6f703462fba04bc6f90a46028c37a86f912ee2d52048cba7012a089c11b8071006a1154040817f07ce0ce41c8837d071e025420b8191174e0bac0388237044e08bc37382d3015a29e407880910d6e11bc06d9578812329e407880ad07ce1b0c2a8818301b602440f084630d32168c2ff85012339024607886c30aa21dbc0f0818280e30ce40408ba705d6025411b822f02fe0f9c0c88417071e0df41c882d30046025c048806f00e24c4c37b815717dd156e1fe84030c0912a65a9855b17de18bc3138c4b1069103e0228909081d11be37382d326062c920bfc83d0122028c19c846f01022e9c1758191082e0254373838f06fa0e4416983f1062e0f140bf84a90afa148c6cc84ab03064d3c24c85510f8112a62548bf101e505fe11b822702fe28142bc8d98907b11bc0408ba705d62e940c88417012a0e341c7837d07220d8441e83c5078e3064011817f1b3215542be850116a9306611b8c0b88aa02b241ec33907e1055e6cc857d0a2e20f40ab446f81020e341c78b37067202045d382eb08de025411b822703221b9c1c6838f072202446058a05182625446cb4c1388020ff42bc84e2981f25b44b58d9698170df417586e7071e0b4c25480f307e22fc618b83c51c3e060c271855123a111be19c8081174e0bac0c88417012a1b9c1c6838f06fa0e441698bf10146024429186f907e20f141e3895108de04fc255934f030615449e787c1a60651b2237c237044e1b9c1698d9708de28143e04bf181020e341c78b36974f025419c815b22f52c96169947f00e209824cbc3b7131a1a6c242869092a7198cab447c18e4a2a6a0c8c339012a17340c8822f0f8120f60c6819d1c111ca618b83f08e1b1e045b446eb80ae46720c8c5cd0a26105c040838d071e0df41c8833903220edc6078bfb1826308460f83f1078e308c3c0870f11562c921dbc3c307e1064620b8081071a0e440c88ca11a4e18bc28e8d088323105c040838d03220edc37585071a311bae20b8081071a0ce42e6837d19ea1c344c68361127234a4639822b107621c45d443b7832202041c6837d06720edc64786eb131a33e2375c0810a260e441b087810e122e9a1dbc1910d9e157c040838d06fa0d8419c870d076e2634651878112a64d0c45c8837118a1ca21dbc70d059a1bac367855f01020e341b08331132e0edc115883b107a230404f87810c5e2fc46ca8507048a1fc4098851d1a012fc6040838d0a3a342a4cbc5cd0a2602041c6839106c20ce44cb8bf11815265e2e68339132d302e49c8c7497e31c343c08ba797e24d0a0c8c513082e02041c6837d07220d8464a8d1119e60cc43868c191a2a1e046058191174e20ea60cc51301020df41c68cf3059a105c68886eb0b9a0d8419c8d950a0e24e41228d0d18d60edc11581311c61302e289808106fa0e3467984171a221b1c1c8809f17e322fc5d3c8af1649254e647895318c12e9604a815b226106460c89266964b0cc428e86fd0d921b1c3178d708e53499c9a281630afe55aa216c3c70ef5105e04a86e71e250db6240935886a712442164095882e146404a41e3809e0db204ac09501020e3420b8517174d04163c68b78812b105c08a935d09620254040838d0672051c9e9850102c2144c04d87291b2a078c0828e1928fe0f142d38c6d1fd1041616d8041033a4b8408241e381020e3420b811527a64d7419c816101361ca459281e319d2523405185130a0212c404a8353071e0df40a38ba52ab64ef45a84ba59b2a0e3c1be82db02fe169c2158d9917e2386c7f8947f20260f9c7fa494d8322067c7d6455b8ab630f224ac8d32a26556c29f846108ce12522aec94d2145156e2ae855f0ab635da2aecd710aba35ba4a6c5e9208d20d66c8855b1b1112be8ed8834882f302c04a835301020e341c78339095e306420b93d32a0225345fa8c4d167b068c0ce8fd6929b0e341c7839117ea127c5d289fa882f30642578c0b012a0d4c040838f06fa)))) (q (q (ReplayFast.packedGroup 6 0x28c75a80930d7e0c3c113861b1d1a182c16b8dc901b64d9448382991b5a284472542d780725252113c08f0126028c35a94092a8e372424e8e8b13b5055e2d98dce811f024c047849d061a028c18782b326ca190418182271ba20a8435a828102ae551c32d8db7111a2184abd42278126023c24e80a30d6a551c9058310811f024c18680a3061e0acc9b284871c1a28cc06b8017037a023c16b83911b7a3a9452687dd0b56275c88285e1044d0e4629b819901260c34051830f05664d9421483911ba110a60518a4d0fba4ed440a800f221e0c469118e9085af028c049830d061e0acc9b2808f1466005c1878e0d0c820b5416b8dd11b5236f46db880b28620fe4a918dc285af0c3c7068641061a0acc181831105aa29343ee87d50b56275c88285e1044e3a941508e3910163a445608eac844f0b5c1698b6b05825134148408f81260c34051830f0566121c06b86bb0d7e195405a808f0a8e0c4411343919b6e0fe423b87fe85eb0acc9b2429d8892551a113c54103b905fe01c84930175026633594d681270c3c18680a305721aec357830306220bd471a809901263adc34c8779070212bc75d40938132028c04982f502fe502425f8e35061e0c3415c86af0606089c746869907020b64a5784511cd5089e35783030c1632ac672826d044e1a6433583811a8e18ac6a742279c96013c14e90fb0fc6104c53487d71d3e475c70e40998146024c17a817f281212fc71a83910cae1afc35784292932089c2ff8e6b08de182c04c42278c76089a1c8c30f061a0ae42ad846f0bc20e422adc6570d7e1abc3008e5104da17a465444bf85ea05fca048093061e0c3405182b91be238d40518e010c1632ac672826d1bd211bc2f0866b1bf655ec961889882ff0bd4049830f061a028c15c86bb0d5e0c0c0bf84bf1bf6367434c82730ef20e047038e35195e0b64656849b0f0e329a25fc17f05ea024c187830d01460ae43578303062212fc139805d09523adc34c83811c6a0b6424e8b58897f05fc17a830f061a028c15c86bb0d5e0c0c6e88dc905521a643bc83811bae12be16c849b093a2e145c387871711125631d865b0853223444a87e10fbe446400080ba87cf29341ddd0ed25690bd605186b48133028c17a8e511d0217bc04c42f5855211fc31d867b11321f5c1dd409981460e4475a94af0191024e181830f05021154049830f01460c3415c8e3506060c3c13d80a30d6a1abc04c869b05ea10a46708d3d1a7608b41f34429885212543118ce7045a352224acce5045a351a214c61f0c52353a17ac361041e0b5416987b50f561e8c3d983a3045a10a417a861f1a5e34d46a98d511a8a0c8c369953485eb34cc6a58d431a9a0bd469644299a5634c46a08d3f1a6e0bd6191953681331a6441282d88127028c35a830f061a0ae435780930d32209404c8e3505b30b6417a8ce11a7a19ac1f3c61d1a710bd630f862319ce19ac6a442d99a7633946a7866b0c52351a04cc30301261a64357882501460c3c13d86b50502502402782630936127404c8303061a0fac35d8779061e0ae471a82d905ea3aec73283df22c90bd63058e951be20bd423f83e685b3289451389f48127028c181830f050209ec18682b90d7e1abc21485ff07fa08b405182d91c6a279c111809316d510a6051826306060c3c14086b5281229742578429092a52647e788951be220849d744af94ba0c3c186830306223adc74087bd1d2112a6154847f284110a66f684291cd512566fd84291d19124e8cb910688df013c984442980d211e41549420882f18a465643e791ce508402d89f48673244c11bc7891215089e32d81058bc22972051c0a30d2e1a540828237044e098c1f3829f0582206c40c87d710261f8419c43e79c0e404c1f28df522e201040228ddf150e37b2113c1050d2a1a5c051823705ae0b4c113804f053a08fc22885e1233a44141c888951c0e1f7c80989cd1bea137c6ef4227820a1a5434b80a3046e1abc35f860114ba089c6f490f10721089e08286950d2e028c11b86af0d7e180452e826d044d0eee05d9337008a390a11bcdfb1d720a7c1f29371037a06fc0e48c3a81471a54082817f014611cc6fd417f86060c3c140817f046e36741c8d105111a22543f0912f0fbe0ce64c480ba846f293475187dc82ff05fc23981578bc217a42f38daf02ae36ca0bfc5e10bd2179c6f48ded02af015c98441058d2a055c35f86af061e0c0c0bf85ff020a0ce4140829d046d0ce635f830f020a509c30b817f0d5e17fc1818697070202d403780db13ea241c0c8c9030c3a242a082c6af0d7e05fc2ff8157020a036c027829121e22dea082c01f002e1abc35f817f0bfe0c0c34b838102ae124c05a830f061a0c441408105093e12745a88cc1277a1a0c3458471046216740ee85470322014c11bc097044f43c41488c9a83231abc18186c1062205842719384820b0c0c18782810d5e1afc0bf85ff0d2e0e04249913d0d16060c139810483072d945b1861d16c105fe18186af0d2e0e0435f830f2a5e0a040bf80570c02025c1488b571936327c24e8629192505fea978157030619040bf418386060c3c14082d705a608fc20a8097052212745ab417f8d7e0c3ca138617060654bc14086af0d2e0e042f094272a5e05fc24e919d0306488c8b983e51d29060e6eb90130cb636f444a84df0fbe) (ReplayFast.packedGroup 6 0x84407a8cc527a62e8a214c50d1aea128c36b8d850a3e35e42ac86dd1aae1b1441487c510d6230423284bd189210a437f86dd1aae1b5c6c283c50796359c6af888b201d10a638086ff0db235fc36e8d570dae36142148d6706e2222c2f3873888531dbc68542e1929e350436e8d5705961b646bf8d850d9e2f9407d832704d2208c41487c522aa21ac46082e109d614146bc855927b610a42f3873a89d72f9436784b1156a35d429286f1094604bc44484eb278216bc2e984750a6248d42c842e1a2aa1b746ab832705961aac5f781ed1b0635e42828d750de20b84040841b048a185a4bac12d02622f942868d74929f0f0c1a083f091170d1c28f82bb1af21e446c242d98ae21ebc4c2417382e60f2c16c4873870e0d5a437c6d91e251fd62a085788d1b1b6c2ce44ed8de20c0443984ec8b372e6c6bd455b8052006408f452790de0362216c3c70f4e0fc419e8527221612743fa859b0ab610b4a2e871b0d1e2704aa28027003e29922cdc3c70f4e2e945d38393072a442c29383f1067a0d0424e87f50d1a166c24f852a8d1b1a34234888a8d1b127441e8027003e1a3405786a901ba55dcaa287788feb008400c80af0fe91a3624f849d107a00c400f852d023e304a293cba707260dfc3d383c707e20c2451f85270d0a1a346228d170062167c41e468d8a4e1a3c1e387a707e228fc19e830922162e9c1ca839306fe2e94346877b0b3e16644e9894f17e11f1e0ce87c6929f1a244e085790062007c08f8d9912ea18944a74bf1878e1e9c5d3839322160fc418485270d1a1dec2cc859f147e0d044e0893f12f207cc57b468d8d1a1a143b98aab03b9149e1e387a707e20d048858ba7072a0e4c5d2945d0ef247c45f8859f0b421aa4018801f0a4d2fc638d871d078e1e9c1f88a3f107a51725f7c6ef049a02025d4c8af27ad149e08f8c130a4d2e9e3d383ee974b0cd41c683ea97131bdc12e831e858b0f9416245dd8bba185c2018034970f431434a90c696f701142d794af218e1a5486285e70176103c3ee84b10b561984393893515f2430492f9024881712c426a84d11fce427c020840b16192dae2279366899f133c270914096c30f740d0943696b30a7c90d88b18c820014000828721de22c25a8d36504a24b4a1c8c12f072127d627c93cf0b510f3e37c946e87571184250428b84a20f3a118c26d13e900760ce8ed503120a2c0d08eeb16a20bac00e8ef50eae0a341d583a907821a641f8833d067e519200ec01d14d23bb41758053008a02ec20787dd0fb612c42d589d7100e4a6c7e98127256a3bcc0a380231dee1a5c77c8a5903fe0a640de81c904623b0200eca691dda135400e4b55840651325a9c28d2a2100762f0801d0bce3bd25a8ced51dd629a47768ee90bda29a47768b511dea2d4c258840e96a701142e3857d0e4e4c6a5a8c75709aa171c2be4b25a38a03b48e84b1d8a8a1c542bd401d85d6007445f4a9f8c8227b2543c44d0c1a501a541c439271929e634487b894df3bb46788ee88c6b09b431a4a278c32454412f8a32944b37746f384c70e8927d614f913693cf1be437b842e931346ec8cc4977817643d488c497381fa09a24a8c343068a14aa484d4b90241137e02a84df29bd241635485fe919f4b9c8a748cb8e860a3449148bf851a555a453c43912091d0e3a187531535219637182f68d4b1c5453745d38d9a1c2c2e986a490b312c454f48438c764c7241ec48308e120d60678b1c8edf0e4c1f644638a961dbc23185a881db03b402981b305d6133c0934821890615242384811889e46ca3ffc7ff18ba1e2c62847ff8f121e4c62a47c1888646ca39bc47d05521d9433f46c1aa9e077235fc4792845184603f861108651aee8ee80ba8d432044a17469daa8602ea300c73327c9176616583b1220612ba095c6c9175204ac37e459d86820e022adc3c722f113061758053287112fe1c580531cf90e462c083b3072213b21e7c3cf245d12be368837105bd124e19d86dd119e39f2237c54b0b4510a634e86a109810e4643988ca87171b7488d435782e60d5a17cc6dd06760be20a1c14327450c46097815285eb04bc25180fb09d645840a942d987164562113c6cf04d220a43e2886b11821304350873681e3001405f40a38242049417581b88133191c23b8864812f28843ea40938eca21fa047c0a30d761abc187830d0606024c04786990ef20e0407880971d76026424f80db1ba20a041f8818384e610a204cc0a3061a024c18782f501e2028c04b8e91011e1a6418186af07021ad41878dd1050209cc21e81830936113c04c4183998219ac649409981e2025c0518e81011e37441398303061e0a0434c8ebb0d5e0e0418686bb0ef21ad404986bf044e28cc00b80991ca218142f6900b1996335c3368c5881e3028c35a80932a8e1274113933e812f0c0c187808f012e127418686990d5e0e0405186b505660a8416c4097861a028c0498487061e0e4418680a301260c3c17a8303011e1a64357838101461ad418782810132025c0788311030510a61f28cb681e3023c181830f0502026404b86990d5e0e0405186b5085219ac07844298d7e0c3c5a84391802e0acc89e431186060c3c0478281093610dc357869907020c3435d80a30ef219ac3348c9919422eac188409981324c22188ce9510b2375a113c30f061a028c159408f811e)) (q (ReplayFast.packedGroup 6 0x11a45d387430ce2053e2f0924482670ffc09983fd213e053ca499058829f0ffc0998ba707fa427c0228e991d2a0224201803305ca053c86288cb0bf217841c080bb14161f64425840d0c46281c0aac6950c25053e1ff813307fa191484f4133974e04cc1fe801f1d0a3a244ba950d17dd04ce22a8089087227da081c47916b1039624f849b11e502265d380e5011210040a7840b07fe22240e784f905c2100c00f802701b6115447c80ad11e610744a08906811302245d3814f01ca102c5f293a50fb6448c2018ddb1bae3cec08184231e6a06c42e38a2482072e9c0a780e50816022479d8dd71bb622240de8be5274a1f6c403801f006212c40818f35034612e42d98ee7026607ea081c40308021d1448f4089974e053c072840b05c22f949d287d910961f34022801f006210eca8a8089271a10340a384b112120b3c7fa40e581ca0b840a78be5174e007c0818b19249240dc14690068267051c48441039c7e38f421b843b11b23be2072c0e517ca12c454182e081cb0634170814f17ca4e943ec87cd01ca040c099846715d22e9c233839f157904ce170814f17ca06dc7f788d72a2a036c79a41038aaa06dc4b488d70972036c8c38ee681cb0634170814f17ca4e943ed88070fb21f343ef8045174e0d841fa801f006203d448481470112040c2078969073e0e641c981b302b62b3c51e8a7b1bb637646ea8f350d9a0c8c1348537148205540ae8ab903de22f49da8a1901ca04ca081cbe5008a4e943ec87cd05c2007c0188ba71212051c044846708061004081834f1bb63cd46eb8212869f007c0188ba702b62422109c7452a31040e5f28045274a1f643e682e1028e02240a787db100e1f7c25984b7148215640ad8be5274a1f7c3ed8807029e0b8402287d90f9a051c0448a410b5e117c233818d0b66224c51d85370faa43cc08180f50fba205440685ab174e0d841fa80271bb2375c0aa815d117a03640de929923b24ed40fc824507c6003c07283d90f762ae4134834f0c920a1c15e821322ae3c241468f3e917b375c45e4a418a6e06340a3846707ea009c22f81fb23ce06f406c88931482056c6eb815502ba22f694f80991e81224e0ad8f3a85c30ffc5f2814f05c210dc74c8e95003e2364a61440b83a62222170c3ff1d323a545f293a50faa43cc5d38467080610049c684b105c242ec3a2891f0af624d481281b3218244747f342e187fe2f9402293a50fb2212c20685e1271a12c474c8e95029e1f345d38033003e00c49098fe71212540c0a38f2d011a49c4131905925b613020a7cc0907fe3e4c74c8e9517ca4e943ea8ba706c2119c2018401112642ec3a28b7b1592171c2bc94a515f63f9c7d7857507324094258840b148621ac8fe814f0da61e542f382e0912730241ff8f9317ca4e943ea90f30fc2068c6079025037e22f429e8893170d303e60483ff1f262f949d287d50fc21f742d58ba7111206f429e90c70d2a4aa48624c0997ca4e943ec884b174e3024607828d242a3dc2607cc0917ca4e943ec884b27da3e92604d24117c92226233888897cb2e9c4ba80bd07fa2f947c48c0387fa0ffc84f87d90f9a461c7918e891d0a007ca864bf18c4a242a5f2cba712ea2fc22d6c46708be16b24bac3fd1d123a140d1818d033a2f94853901d1fbe2a6c4ba84e1123d2fc61ff83fd116a427a5f7c8b51f112f961fe846908be06240c68aab20392e9e1f78be501660ff45f783dd034223bc3748bf11f122e9c40d88190fae1f84a1880bf2aba4bec8538041203a06f45318fde974f1ba41ff82c70c5a2e9a5f8c3fd03420f74013845f01b63c8c9c087dd0fb6275c40382c7058602149474bef87de02cc5f783dd0dd12fbe21c8be581660ff4013845f07fe427c0d08045017e1f743ed89d7100e0fbc1ee8b6111de0b0c24e829914ee2f9486382a91f26036c06c8f2d037a4f125f2c3ff11de127453b83fd213e1a5486285e7174f189c3178a851512181c54648cf9282270a1bac467006225841ba88cf15211ba6477849d14ed0bee37482fa96034a9453d4ab58c422aa2532c9f306c627aa51fc62124b9274e87a8a4c92eb100c1fe84011d0a3a243a249559bb63cfc4658f08929f1b7c2ff486b801e002c87987e110d5252624880b50a964daa119c225046600d2460c30912a9222e617836306e230c2444c03103020e1c0c34877a60e4572435c1bf129120b60ce882d1fad219e0d09074909b12e442691ce905721dc8e748298a964fca3e2c29f1f0d1eb637985228edf04944848e7c8e7712a4154800122691ce658089cc8e0319b43d5876085170d0c14545d38e261b5c3cd875a85ff1604462915528560bfc9ca44eb867a2632274c6d90bfd130e2a6849123c912f61e283c301ad0c46251831110ce130a232c6c70f1a1bf2214c7ad0b390fb61088f1285c31ce49c882de84231b746ab86db1ae61b5c6c286ff0e0208442148d6705c20d841b58d5f07820fb2214c6dd1aae08445f283270db635cc07d82cb0db235fc36b8d8503d60dc4488882310521f148aa886b09d614146bc85590f22089a108c51f1af20844644842903de359a214c6db1ae61b746ab821119121b5c6c286ff0a3e35e42ac850d1aea1b144ba84e901fa3124a1a8d0a84231bfc38082111272359a108c6db1ae610a409b86d71b0a1b746ab86d91afe0c8c1b884af1056) (q (ReplayFast.packedGroup 6 0x2941fe84670806452c55e45638a3a1abc1768563152202943b0839f13e5158e17680a501120ff42b183f3150a157439680c88ac7158c04482ed151a1e345408781152a10b45448623093629da2b1c3fd014a100c2748089014a0ff4064872d188e158c1768033003e2a1496d8263119e187c9118a7708aa3c6a2b1c3fd07fe426c39690968a3b0bb4052808912c2257428e89790ac61e443c5897d130221e636b87130eb1158e28e89790ac60f6c4ac456392da14744bc895d014a11a41fe801f0802117c01882db1296245c08f896512fa1d8436b84e30eb225a455580fb1fb63f5c7d685370ac621e432089e292cb0b6c28e897912ba0bb44b080a50112100c1fe84010e4e1e146238981074a03248b4872d0db63f5c07d89689297147428f89788a3b25741768961011200cc00f802700621e3c3c9878912fa25b44c0879f0e2625144a582b103d6245c28e862912c9257617689610112119c20183fd0802009c22f803115d22dec4bc87930f1225b44c086f51afa1e7c389808f01b206044a587451536437c371895d12b20d8c80481bf1ee52dee176896115d20294044840308021bcc2e3896d0f16260404787450ba52ba604484670af225f42bd878f0a2225e2541ce110e8921be4be89790f1a25b2176c2ed07de21bc1c988e290df21bc17683ef0112238c2338031071a0dfc1ca818507fa007c018890b121e235c3c087c71226047c19f898c948316644df4a3d87fa1f1c4ffc01f0062047c289812690df0d0415d83ef10de0e4c1fe859d0db6119c2bd82ed00620dfc0c2801f07b6049c41688d690df0bb4471442d88060ffc43742ed87de0294234840307fe10b41c982ed12820cf44cb42ed814a0bb424e89b713ee18b450149e193c22ac43168b0a85db100c1fe8033003e0fcc2ff82ed047110b62168a41014a022434d849d093e28f44ff4a4187b60d0415d83a907820fc251ec9f708060ffc50582e50f0e18bc4a0868913c910b60448395147a127c2164a3d893e00c4233837f030a0e541c68089003e28f408f81270a32442c1e38a2e947b0ff43e3442d92da25f42168783130128be5178a3d15fe1e0457d4a3d8f0e1e345934a2f963e2c8c3c18af6941f100c1ff868b21b926f60b290089307260c593878b15f5260e3c8878515fd08461088b1f0f262bea4bac0fb1f9125565918785163d232e1e991528def0a7c7c043eb8f1a2a02108c78f0f222bda0aac72527e6232a052c40307fe029410881550cda282c1f586f70c5618a448fcaa91282271a37bc1550cda029420183ff07d618ac37b8a0710df1a2430946f7811e022448f87890f0e233c437840307fe1bdc30b8743060e450a48fc40307fe2c6c4a089e4919f100c1ff88cf15110fae334808f0112100c1ff8b030dee184c30b86890e860c1c1898b0f07d61e2454243118c5a18bc583415587fe100c05282110622055448f49238626260a48fc08916262c5c317878d155221be24d8af286230844052808906222c4c1098b1713b21e0419e898d16350c4620183ff0622184a3b7c40307fe2c0c4a089d48623100c1ff89410d1227744f0878113c90846044840307fe0c4430989410c2e4d543448607060e0c4c15d838104220fc454889c3150a2a54316878314ee146c540421181121dbc10882bd145d084604487910f0a2bfc587851b0c5a08423b7c9e10f0a2792188c0a5062219b4503431187b60294525808907fa007c01883ff162e1b443b78b1b0f062bcc28f85110a36141449d8125158e2aa456f832701f63f5421e83108edf029423486af151221bc338842d120d1abe1f28088895f1bd43898a9a83232a3430e8a84814b1abc052876f124624ac0c843a1864612ba052c0a5051a1dbc35780890d2a10ec1ef83a107de247a348cb0b0c3e2ac21d0c43708aa451437441919416187450140a58ede09f435783a1022602940c843f588d2117c275833d076e1a42089c3f502262a921fac61f07e90e863b7827d0d5e02241a2827b08aa0e841f2891f950a187c53b49099532187c561476f8d5e00cc00f89090cda1dbc31086250c4e2c1c55283db0a2a08fc3108ac30c4e2a94585846707fa126c577857504da1564823476f8066007c4ea861f0c3a271c4ee851507b608fc4de89cb13c2119c1fe801f0062146c290857513a21dbc48e855901f63f5a484c6af140618844db46af8cd61abc20586050cd61abc2058669011222f624e849f112627844ee878d13a1224e312862715590b9617289f691132ab45588781156d1abea1986690cd6182435780888f8b0a843e246af85ca283c50589f70f1a126c4ff42e185c22782302cbf111bd10ee1fe83ff20de182c83b440b88060ff4019801f26ae1b6430243f58c3a2ab21a7c3030d5e0e02109c213162d0b965058623140d0b864e1878f13b9084e589878f151107ee58f862513c104ce55686251551039653b8aad0f1e2ac2044c3fd011204cc7918213216207ec34a82d7216502261ff81332986084c0fd8467174e022479f918701ca1f2c42487d726da4342044c1332492023c10981fb01120b8449189550e860b5c34a8ebc85c301142f09246859f07249304213826602241fe88e301ba084c7918c031499084e09983ff29862c620fdc13307fa0ffc84f94c303f62c6486241fb87fe04cc1fe909f29863cb474c8e950112) (ReplayFast.packedGroup 6 0x2c2a048c09103222c7c04483d7065603941b4862f05c10da658f808901ca100c1ff89410427188c109432b8322022424d821083230d940488b0b014a064457d851b1562101c2888ace832302440c08ab10a4207dc4a141819616029421b8407159e1b6c41289e0812302243c88191012206044c195770d5220941ba418181220644052851106ca146c507824d0a0a0f44347957723e21df435487070e3e15fc28f882503020bb41d8836913962b1c4968abb065629821b4c40713aa2c0c49b8adb14d60cae1958249025e107416684ec8303271c54c8aa512522a7452f8aa906560924367812f0de2128c16683ad0ba102460c880a506d2024428881810712146c1b2824c871302948f8851b06ca0e244e38aa50d122ad21c4c6890712101c205c9d5075f189c581438992122b1a0c0c0a52866146c12681810d522092126cab7161e101c569409181121e44052840307fe260c50f8091075e2b5c378838928660f6c412894115de290c36d8af305960c8c55f824d080e2a842908933025e4fa21c4c08906ea260a1b4c19101121e441b48983143e26841c4837588162bbc1b2c36506e9102e4e8842d0c422bca1c4c3af01121e44052840307fe50cc1ed882512822bbc52186db15e60b2c1918abf0dde09342038aa10a4224cc488812d22050dd6a19840a86d3064428d8369093e23ca1b4c511014a127c47188f5080e240c1b2c66b09d10c86511840714310bb64d284071331086620183ff123d0646044878f032202220c0c3d3154503f62038aee814b02241fe80a505da0c840c4818107120d9428e821906ea157c06480fd164e1cb47eb851112b103f6044821901fa0c843c28369030202241c4821905da147c2af40fd864206240c082190a3a0dd41b282ed014a02241fe8a91146a03243968fd701ee03f4492851914f5157e4c18a9515221e0c54042198a3a060437983210312119c20183fd080200c436b855f04322a6c3a28719030a06747e481971f59157e0c086d70a3a0c840c480a508d20ff422f87610eb22aac416451d86ca06041908189003e00c428e438983020f6c0c083210312007c01883890a3b4e64093438985da0e243578a35152206041908189014a022420183fd08020dd462383a522d21b6c53d855f122d0e260c086d7069f0d3c257437588ce15e4288857a86d307c44a1436587b606020c8c211093e242a0c0c75b03220da40c0837506ca0b4c37184ae83030644044878f06d200c4190818908ce06040c282ed014a084421682130c3a2c2c2b88a3c83230da401883210312119c0c0818505da0294044840307fa2a341c48a91019210b4396878d04262a044ae899107a616643bd86a90bfe06421c4c2ed151a0da41908375043212bc36f8a850c56187446743758642062400f80310f3e14721b4c031064206242338181030a0bb404483fd0d5e2a3454a878115220e241b4837510590da617686af071228d45468089152a1e0454883eb0642062400f80310ada049c1b4438981120bb43578a8d152a1e043cf8a9083030c840c482ed014a02241fe801f006206041f5838912aa1c641c293a7024e0d945658a4f01fa0dbc4a5894d1f910e2604482ed03020fac1908189014a007c0188a8d152a1e045488719070a4e9c51a812706d21d841c489f287d715bc8c1418185da0224201840122d206044b08211151a0fac548496186420624052846707fa007c01883850dc2049c2bb8b3c83030c840c4818121c1257652d818908ce0ff40b290150af6079428989248303119c0188185148206024aac9550f1e1e24593479f814a0e1419082ed011200c40c48467030a0f943cf839b13e51e7e0d083fd2a49147609384d506e90f8637a8713011e2a6a1bac3210312007c01881270dc20bb405280890eb227fc389856f0a3a2a021b4c08905da0c8410c818907fa0f8454a8787150215b453d80fd129a3f241b4837514b508660c4846707fa08647178e1087c31c4c37a818908ce100c1fe840100621d1454d86e114f615dc07e879f1f9206041b490df14b50d96044840307fa10043c483650dc2138c2b6856f0dea1c4c047895686cb0c841fe8b3d06420624044846707fa15dc4ae836507c23f221b2c18908ce0ff401889590f3e060486f896106ca28c407e8a6086cb0d944de4961931603f44cc495d880610044a689590dea023c3a2495995a603f452b494d88060ff42008e1515051d6e04482ed07ca2a321c2c6e30e320e143ad494b959602943b083210312007c01887590dc6293c09380fd12960e24505494b87fa3f5c0c48467006206144a6491781fa3f5a2b8c40307fa366a274c40307fa13a2190c08907ca0c822b7c56f15fe1e2457b456f8f261e2c591456395de1e4c583451d8f0e2a52190c2ed13e60c840528290864314740198917003e0c8496d82ed0ac6119c2b88241073e15bc54688250db62af22b8c39913e50c861768917150a27cc1908a8d0ade08a431589c28adf2a142018033003e0ffc11f894112950c862b889170ac6119c019801f0ade15d436d8321104a08fa2b7c3fd01120bb42b88a91014a032439785630a3a007c018856f14f60f6c28f8a35124a04944ba4571922e158c28e82ed0ae22a041768a850066007c4ac8a8d125652fa4acc2ed01121e1c54a842d1297187454449178ac6029420183fd129e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6143e146058dae12ba2e8c39707dd0fd608883f48b07029c1cb8a7e87eb1b841fa45578dc212ba1fac3fd080215cc271436987ea029c2ab858306d1166636b890a8b07029c38986f504c6100c200808f0d121b0c48386d70c09155e48980a708060ff42ab857b8dbe54122abc4b10aae15ec47f81e512160fd4315890283cb02941b2851b03c915ee04480a70f0e0dd448545578f62029a251c55709450fd625888df07ea029c1b489130f6246f44c78089014a242c0f28787093623fa1fac8df014e100c1ff89410f620fd22b7c3c5026e3112186c30d07d1157e2bf85810ada2b7a053c40307fe243c07286990d2e184c48380a711be188430284e91205155e2bf85810ada23e228ec6cb0651128e2c288da814f243c07285cd014d0cce18493d4814f117c25084550946029c072869901ca1dfc20183ff1282241c47788d1067a1ed43d382810aae242c489825106661bf4384855f11cd128e053845f094203942338033003e009c01884551242128c3d185091372168c18c8251227a078446887e703da236a251c0e50d32155c20183ff128209f410784a3120e23a4485822f0c3a240a251c0e50efe0c8c1d08ab9115a1472053c45f0942039434c83430a42029c2ab827d2292083c18c816101ea15bc28b80e50efe00cc00f802700621f9c47a84a312160cbc9d444a3915622b48aa875f094515be072877f12160ca4474807111dd0ca6194893d27ad15b620083ff028213e22afc8c309dd155e20183fd0d8a1b1c36685ff160d14e619986fc8a3b1bf4485450b82261dbc5548629162513be33a934a89db00cc00f8027006223bc3f381f711a113ae048840107fe050427c85c321f9024604880e5152103de07280f7164d128e28b850b11ea23e42ac87692782236c07a94c68853160c57543278a860c9a20ec3d126ed0fb60c6886a85ff1e0c17f43c18802208204cc3f901310ec62a091fe875b011420641938f06064a1c4c48b150d0b661cf82d886fb1204a594135826a33621bac6d708510dae245861086d30f1ca3940e58e4e039219ac18d102d0cae3678556864f1ae42774325808252da17ac041292d0b8e01d904285c311ec29c422b831629b20c0c3f928c104ce2358c1081cb0b840728089030204cc51784eb04561a2417188bd162508ae0448181026628bc072898d060e08ac275840307fe186c50582e38f1a27443128af285c302240c081330066007c013803112161e343f3422b81ca02240c08133145e0f1c233801f006250d45d2898d07de21bc2bc833f06fe047c0c28d988267126c0c080e501ee022420183ff026613ac4a08b231112188c58d4133830208ac216813313ba271c116c62313b104ce2168133085a18bc3138b128457060407b80891646222431789e48323079405241818302146c0c84213aa0e26da0c8c1810a22039407b80a507fe084c17083ed049a2b4c52b94330c0e141428f89e516362bac4a383250321084e07281810b3a1aa42e087a883cb240c479840711e903f607e8abe8303039407b808908ce007c22f80310302079416d81fb15fe0fb42908515128e14242ba8ad3024a03ec2d185590b6a3fa20fdc34113190796072834103ca03dc1ed8a5683cb2634072418181ca03dc2ce843706ca0d0405286db131a0932072c0f701222a540728365085a2a14544861f01221ba2072c091151a022407b8a950f1a2a0424d80e5085a084a0b2c62d138505561fe84010db6138a098c66b045a0fca07bc09101121d8c0c08a2f02aa1e0454681fb01121e0407b83ef06fe282a07bc0890f02293c38486ed08ce100c013845f00620ffc53883b907de0b8c1c98979030a03dc4ee833d12820fd41db83f1162628ac1e28675135a03640b2829f1ec103de460836b0da20b2c19283271456091c07b83f1078a26b4115883b104e1fc40f28973026224fc565850115c503de1658305067e24fc07b94411046020417a892e864f0c941b582cb0786283c1db8b13067e092449f80f72882208c41b892f04560bd609789ad0b2e2b8a171c0890f02282a0fdc181012202240aa8781151a246c19a80890f0225e41f888c1078a01c44d681e5127d05561718091152207ec491815483f70b8c58b818103f505560488a910ec6023c234846708020cf413d899707e20fbc18b83c102a90b8e0488a9108060ffc491861685c31444169832a8323021420e82f483031d8c0448467003e117c01881910302148428d85151286142457d83db159e15d457385a314a604942c080fb0b6e3fa20c0c36503220604558419186ca023c0c8876301121e0c1708aef0a220cac28f8365148e146c288801f006204942888ac3126e03ec1938aa5014a141456d82e30ede107421f82f485c70ff400f802707fe098c057910885c31c2404487830dda029436682e30a42146c28a89330a120f6c55f8ad705c2290a171c0890f060644171836906ea1a3455f43758a22100c1ff862d1396250430f8ac686d32a842888a9885c71c2404487830dda029420382e315410cae379846908ce007c018851f0dba2a6c39283c106fa4d04090838a85c7029420386cd0a3e0f6c282892914722a74170c4a3059617b42f2939705c506463b18091014a02242af851114f60d9428d8a85080e29da048c0a501120f5c04887630f0a157c4aa851b0a220d945588acf080e) (ReplayFast.packedGroup 6 0x1274072411388060ff44a7408986ea064c3d580890256084437980a708061004047849d093e46f41b2874500e2044c28c84ff02aa03d40978b0f0c5a2792097c6ed0322299c5408ad71266274416683b9010a0cb409781530fe624bc1238249143e283c579419189461e2c0b24113822601c2095c7ab03221d8404485d304221c9c2e38219237a0d94038823509461024095829303be2a7c0b5412b83221d8410c846700660e2c249812b29cd08d610c807106ca46f44e8862d15dd084e2af8af283231a640538213093a0642109c033003e0ffc3798211043201c4047866d0cd246f41ba83db0e864d5c10981df087240f210cc49d014d084616a87190de61b5c54d41e5872a0fba0efca6513dd064e36b879b069d044e07e8113160104ae072819306ca04aa0c9c39f0ae61c02095c0e50dae023c25782d901ee0224038824d01fa1e2c2e88b0082271e2c12640e588060ff4089857b011e064408980e5014e119c20183fd0066007c200802700620ffc0c9849f0d2e1a643dc85ff07e6452c30985710d4e51142968523067e04ec4fa83c5265e2a4c18f812706fe0984067840100620ffc3db856f025616b49e3419383221a641fe81130262100c0c8877f01ca029c2b883f32296083c24f87b90a5a148c19f80a10276058407a8a0b0a3a27aa0c8c11301ca03dc36f81de822701c420183ff0622044c285876f128218a44ee4185830a2bfc21489b2830b06144d08581133906162c2858915ad04de181892c8257119c0c940e580e2023c09587a701ca064421681e5162e188c58f412b811e01c409b87a50122155c0f281850255064e3728c12826f01c409b8a8d085a188c544413780e20864038808f042202243ce81ef046a26b4275813708060ff434c914b0a4504de11a807103de26b40fb893f026e07d44bc80a703262c1c08893d30c5a277211ac071011e0844044823508060ff411b8699229508de03881858c5e061211ac071011e08440f780890f3a10b429184eb0c4626a20c9c071011e0844044879d03de064c1764211842212bc2ab86df0ac6101c55f87931595086657b842d0c462bca0f2c6df095d06460388311030b10b42854173811e0642038c08f00e2061408a817303231e8c302809082e70614038811514ee2a84556879301121e740c881e5014e00cc00f8027006207d40f78235132a044409b93d3138e0af40b941e594ee2a840f78995032713ac29141919542064453b4173906a285a08aca7715422adc3c58089022a2ab43dc8173032307dc494417395422adc019801f004e00c40b98a9907ea07d411a4173865e1e2c0538033003e009c01893a903ea22ac11a88c503de26540b98a5f0e1e4d1450b857f17c504563c580890066007c01380310f562ac408a836106e60dc41b389f7046a28e452f89b1125207b44398994822b1e2c04487ab15620454463887d0e12439c54c81f70a3224a208ac3b3032615fc2c089950ada2a72038c18500e204541e387a12216023c25786e10dae14b208ac071030a2a8455b87b101121e1c1ba8aac80e32ac407287a7156203940c28071138e064408a8aa88323064455880e50f6a2adc5508a9d0b022ac438480e50efe2ab41988a0f08ca285c45583bd299106465588ab70e1203943bf8aa103222aa43da8aad0662283c2328a1711560ef4462876d032615fc2b6899483232ac407281158f6a224a038cab1156e1c24072877f030a2a84131833d011e1ed410c8aad0d8e045403888ab118a13bc0c98a170e7a2652038d3d70a7228e4494813b00e1045655686c701ca1dfc54e858103222324457887108ca4f5c29c82fd022628e449493952262045454c41918e1203943bf80a709de06449ec8a17132a19cca314191877e1624a154185893e029a095c30d1595029e0c2812b03ca064447a808f014e1b8425783eb030a0ce404441e58a2207920c8c3eb030a02240c88365046d0646095849b096206140c8430d955a101c5834237846e029c36f830c860724a4203893684d30e6c4c241df8806542a0c2c12b0f5e029a095c18511de00cc00f802700621f9c09580a706d21e4c2cc412b84d2029c1f0857311ea100c20080890e921cfc0ef88e906460c0c1b188eb05aa05cc8b486c311b6244c37c86f311f204ac4854303814e09a439f87490e9e0c0a1f0c269014e119c46b85770dc20f84044874f0e7e077c474836f0607023c18141df814e09a439f87490e9e100c20082d30d860c2c43281df09aa1bcca7f41df88ce330c0ef44a3950a1e2c5874329873e2612134c32904d20f861b488fe84d3022413480a70f56242a134c32907c209a404443e18df60f82134c0a70946061427683f5198623fc477877f014e0cbc0f788f511d24ea446d86c9115a05cc55c88eb06c609a407a81bb073e238a194c0a70dae0ca448588ff011206143c988ee8653128c19480a70dc623a2194c0a70e9606ec36b890b01ea029c3a3874b0efe1b14194820f052e238a1f5c18511dd0f860c280a707c20faa251c1850066007c013803111de235c0fa87e686d3061447780a70f160c361f08912860700cc018801f004e1f9c05384670806100422f84af0d86244c51d84a301dd0616053836911ea1b842c188d7030a0e544714185880610041f781850c0e1b0c181830c8c0f0c2c18b83e8830b119c01887190e7e)) (q (ReplayFast.packedGroup 6 0x74484244358df2228a219c43309fa10d2312c72306b1184e3098cb48c3b11149de461b87a64cea1b1cb6d16de0d8c5b8461399a21e146694611a7a202f22b7c1c9034215ba303d1f91499181602e80e48bbb025c99445d384da37aa2e8c0411f7916fe36080d28b63002c58245ad900620043fc87e126fd166e22691628b3301d4839458b809a13aa2c1c04323fa086c258913e8af70a7c0e493188ae712e4415457184a609ea2b7c5b51b6115b62d8884127f5158e1f2822a89770104a5a418f91da063a212c621084912d625a84bb1105157e1f285b703f9155e02192628a73068c96f451788724882285c7dd0fb6275c40384ee88e30a3423844ef87ca0b0c94681fc88e30bac8d143338666248423844e189c21f72276c0eb035a049a275c0b701d600d2274c0b7259608b2270c9d71bd512be37082610eb9128e0fb8bce892712b407944719a3609020ccc1990039114e0d188b484b7096c293443ba43e2732117c18902b608bc21d90712402402221dc15b290638b4a38422f88a61364504843b137608bc188421184320842234c72f2251119e264919c88cb068c4fd445f834606747f6443b89b2056c091442d834606848434429aaea44f2205c4e1253910269f98407851a5372201c27107c60b1a200c01b27610e0e327838287ff1934a2943fd8c8e19f21fac6fb0c6d045608a85dc854f0a9c3b3867e87d74b2420843e1859a0a5449a43c7a6fa06f42d343c58a8615d21dfc7d726510ef61a5935e877306ac2d840f784e603da1d9c65114490e8613983a0875f2b5411643a184da3b5a1c8c52f04590e2ea3c930c86cb123c1b243838a9608b21bfc3ef061a2e421b9c49113890da614693c286cb152c329822c869f0fbc1868d608673193415843318a82124411641d9863a0c5c0ec9476865f1d44888432d81d63984126432185424ba2188c01b26290c361ee8f768607020409687f302a508ce1308552803f007c11942fd803e2522176c01f16390b9600f859a85b3007c35242cf803e20f212dc01f04b5050e00f814284a7007c129421d803e0872166c01f0c950ac600f923884c3007c38a425f803e4ce212cc01f0e2d093600f8b148493007c4724237803e445211ac01f1381088e00f8222845b007c238421f803e087a01ac01f006908663eb88130d39084e391835c8097012c31a42119132382a0fdc5410b7d07d60d591ac83d30a8413586a083cf18243b284e50b15077e32382a1106246d20e6c1cd08fa0664930419383d207bc0f581e71791064605b855115b9061693b940914ba474c8b78501088d05ce29b88f082cb1e143c48bb882ab01a423c91ef0006498a09bc337045e459a095c6b71209045600f825904be00d2089c01f07a2096a07ec01f22f22e6c3bd40f784da3c1a053c18d24225572052c481088610c48f4842e80e311249de4033816a0ad2018c0392521009e0938517023d007e10c8071014a100c1fe83ff0d2e184c00f80f704c6142c09882e4803f100c1ff8071014a1a5c30980a7093e1a643da817309d2045400f862d075d007e053849f00e202943da8173022a1a64274801f006200cc30f802713aa0d846378a02806701c405287ab08d2119c3da8173011e1bcc00f80310dba2a6c392840307fe1a5c30989d9140e0e0c637402780e202943d5846908ce1ed40b9808f0de61b7454d8725014e127c08a869909d21a5c30f843b0706280a00fc071014a1ed434c84e9014e127c0b98115004e00cc379808f06e2007c37f8a9a806701c4052869909d21eac20183ff0d2e184c3488b168063029c24f8071014a1ed40b981150d3213a420183ff0d2e184c523861f1495009e467861f1509007e03880a50f6a05cc34b80a7093e045434c84e90f5611a423387250066007c013803101fa187c21d8aef150a07d41588387140503f63688071014a1ed40b9840307fe1a5c30980a7093e045434c84e902aa0ff40648af3119e2c0c97e85e9074103de07b80fd0c5e224c58940fd845a277207bc071014a1dfc1ff89c7155a224c3158aa9154a283c2168885142e2adc3398693077a044c2b88ab114724cf45d488c881cb00e4048c1a3059d022637c87ac80e3022407b809108060ffc09587b3030a03f428a80710d2e184c07289d10c4e2bca072c18501ca100c1ff808901ee024409580fd0a2a1a5c3098071081605940fb813681fb022407b809102561ecc09b80e501f9061609b808901ee024409587b301ca061407ec21900e22c040fb80fc830b100c1ff8941026e022407b809102561ecc0b980e50a2a13fc038843902aa061458b8a8915e60e4456f418580e210e409b808901ee024409587b301ca1a4430f8aef150a0e4456d4155961e187c58d4137811203dc048812b01ca029c20183ff093a1a5c0388613026e146449b861f127504de0c8815508060ffc04480f701221a5c30980a7093a01c409587b302e60394233845f049a04dc05089b90a1a09442d1832108723cac7938675042606120c8c0a7093a10fc038415588060ffc04480f701221a5c30980a7093a01c409581550a322474313893a82ab100c1ff808901ee024434b8613014e127403880e50816101c31689ca81cb029c24e808901ee024420183fd01ca1bfc34c85fe81ef03dc0fd812a81ef022407b82190f6a0392097c30916210226044812b814e) (q (ReplayFast.packedGroup 6 0x10d4a04804f011e1a2c34186890dd223b40ce935b0fba275c40a80c103b60a7c22b82c307ae0f541a58cef050a40bc4b2c00b0e7120c68f183ab201908d69bc85411062008411a4961944239224afc6971e45257610392ea8427516c109822c92b34344aa6903692ab09cca11494d853e50548db862d1a791ab635694bc92971904aa849498e9e3c724a3c039149a09cc8cb938a92874e9402e89428cb31cb432c494384e648b24a0c63911d924fe06e8e20920f02dc2a3822c835f06bc48348ff837e20b447f493da056498c85c48f381ba2cca0c9c193177e23cc5f6493b803202ba119c233045924de23e8f2b0c0a42e2499d0bf258242e2496d241217124a63f68b0c924b0af45af491f916a408a48ec4b123a5246e22591f4922f12045104913893e244a473c1a311cd244e64382bd18cd244624f8c35184a0af4602490fa06a42bc92f90d491e7051c0fb88f2921740e486c925f216524260df81c920611f0e0dc87c31671241e242832c920b07ac5b8490384da31a247fc8030abd23ae81b829f2abd1bde3a49044870b030480a936f0fba1f5440a83ed0dee4ba20d7c4850a8e54ac0d7838511d523e640d82c091eb319463c82bd190923ce5e68c8703e22fca477cfe120263f9a476c0b7264518463e386111f5923a62a69206899f1a0ca0443858b7a28ea1aac1b301da1d143fa41af890a02dc2a381af01d6298c6dd8e61049a07841aa9081063a133c47481231c8a172c1c248eb8b7a121405b836511d3151c05b84cf2add239e8c780bc830f546c0c348e589be0cb23d7c7af2749238e240844b00ea4bca33ecc57093e19f241ec4831079237e4af90b691b70eec05e48b188fe0aac45893dc91a3234485048d7a4524a8a468c1c91451102ea6e840b25dd233e598849f17cd232e8e891909187224c0208eda85b3120c16c400d88fe003245ec0431cad21f621c91a483231ae40c845c98b9221f214dc477053500f601f803c895700a425541918d620642457c129212d05260a48fd4915b09843ac48ab924e1ddc38e857491474f747944893a7ba3c7a447d3dd20950c6618c86152711222e2e5942c8feb16f43fa42d98b7a4a6c16c87f49113169446585a290b706fc93045719fe64964865430190b60c020acc1590ae1221684e80691f0d21f6269944a818b4cdc3ea87e10fba275c3a4826d00160b1c0f780c490e74b948314871a5ca3e522e8c0430ba121be72e905090d739747b44865aaae45bc93d485d8bd23bea427d1cd2709210639384e6907720ec671483d8a9a08b241dd29719f51dc614882730ee10bde14682f6906f511c2ba470f87ba1c3a29ed3bf037e14f241ac18d00390cb62a381af0659065e0cb801c8cbf19048e1865e906712d43dd41138dea044a191c32305c500f601e803b1f7520c62dd93cc8cef3f6c3a390b088bb248457243eb8c9e48141f543c787f214dc31d845d0ff6060444c88550c1620cc9258677001213943b183c6905b1f5c3fc92d7265120ae2aa94d08f4307243d0400d8fc20aac00683768e4706fc0b947218e421c8a312c5f710550d661ac87210c4920ae92184e890534ef4413c48d00f613dc27985be8e471c8c11648218a9a558a200c26d0bd2223a0fac9fd08b607d20a4c7af139902a60278149015104d609a8400902f52bc7f2453da1ea14f2407c5e123f9012e21c804a8fcf45b405e47b9853e115e22b845b116d1d062f487408f6f213c8e740958bde02523d9c761252a1d62352c431281a1a922b9c5e70ae51ec62f38e3a8f5f19ec3ee45c388d6170c56a47ad808602fa3cec2a908fe191c10c88b70fc61e72254c06904da12a23d4c62d2829166e03a859a812b02549d2467b913e19ea3d3c6090d751e96a9380bc8dd3052437447a183823b023cfc5e7081d1e760009118894f14b429584a702851e3e23e86048f031f744eb94148ef73f94075902284570534115477184fa2d5a0fac1ab27ea07d23b7c6ad1cb11da603487388ecf1d2400793a08ebf18eca9144c58a62068c2d984c484f3094c13c475b829a422a3a7c47d16b112ae01784aa888f17a42f39048844701d4280813f0446111a3a5c26316c11d2613693328e8f1724a74467b8c760aa423f84950e76188433d47438bd209b4021880e8e8309b4407473f8a22146c208473d87ca1c96150821914f91c7ea539189277d1c6605f92d90fa90f0e02293e6876f0edc1e191388e2f4bc43bb871d04590ff63b283fc8adf15bc0d090828e2b1f5c9ad41df8a620fdc23d81de8e1f45b49d247098e621c22312c625229a02dc11645c38b861dc2153c47b054d12ae00d84aa8ceb194c33a43ff8be60ffa386c4d529391bc6378885c8147014c05145d9811e1d02191c3230bb11c260d593e48e0f33f43108c90895712ac0a14701a2a23302325c64b1741050e0a184f88dfb1bf47c181bf202d1bf60e481c11eb11ba62458075086a11341b592828a93152441446e389160dac365c9e70d951b768b294c526ea1e4c5dd46d196922d043c88b388d9b25c45a446cba4ea4be418f46c98036423a360cb39168e1e245a54367971e2e4c1b38bb08d5f006c9b946a5827e00d2350c88b184e30b41b38c2882cb4bb40b2955517291a765b3870d16c91a4666d94db199d19fe1e980fc8cfb314c5fb8c5f18b519d62a594428c972e7c3c08ba28c6b) (ReplayFast.packedGroup 6 0x175a03ec1af0182025404b80dd00f9025e04a8097035e030406e8e250d2a0e14854847d0c090e1604b81af012a030406e83851c4a11a434b8447202642b2223c097035e025406080dd070a3894224844708d3274c30643859c4a1a5434b82bb9e361ba478f4097812a06bc0608449070a0aec06e8e2509161a5404b8045274a25243ec40979e623cdc04b93a4888f122c949438588924e0c03e42bba5c606bc04a80c101ba1a5c71281af0892122c15d936d0faa288422342bb8e9e3cba04ac2bb012a083634a80c8812b0aec0d7859b09ca025495b8263089a0dac1c492e50916030410686fd03b60e143d287dd0faa20fc879853909161134a0392b702b6013426a85c7105e1a5c9e4868b0d120fbc1ed91bd068a55040928ac90dc6062406f852f07aa05a41a5900908d240721c2c1af012a113415d848b07120dac2cd84e5041a02540d78389091611344f3859b09e21d1427292e5070a1fac8098610841b4adc1318075089a4b94900858b041a14e629c8b6120e108360ad8e2d04190aee02281af012a0aec3228943114a4ca43ed88070d2a166c272844d25ca122c3f581a30d2e40bc2d390d69287166c27892b704c6122c22689e707121d1434a8b6102d5229697288a50d2a4322452d25f0d2a40a23a2c5c7105e1d1438642bb835e025432282bb02b64adc0ac859b09ca11349728263091614e63f5853885771a5c0ad92b702b2480413192e50a721a5415d453996c203ba15dc16b0ade43420acc0eb016e01340ac41af8d2e1a5429c80c9057606bc4b688a524461ba2452d2231e3506be06085390576037424285c7094210dc0d789471e3106be34a85390576025406081af014e488c77642bb812a1a5429c80c90d2e030415d810312d91f4e8b580b28a731a5c9208695012a22944a187d312e242dc29c8f288fa72c643e9897320263cb24a1c0c1012a490445280dd090a1a542e384a1086e250c24280c101ba171c25084371631229634b869501820aec32290c5216e4e941f281a30b6e1f743ed883f100e07f445b81bd037e42f4810854d1c2e47241a593fb02d50aee15d89788cb3456c22d86588577170422a84d5240224d41d8948105761b5c4b388a492f311540ad804d09aa171ca40890d07b612ac09245bba4d616ea29cc2730a71250e4a18f2892eb404c8124159835a38b40ac4973887e3c924b8c43f1e5125b684b9013213d181685490a30c0a3c7a2ddc15b009a16ec26a94d9290125a60c484b123f910061ee87330801258626a83b080fb1704247807c92931f3453a48318ec20fbc18680b30e5a35aa35fc4491e31169e0df855e812b1a542d380c9012a25242d3883104e6017404180c100421afc7ea495584e65052418c5a7129220c47ec4949812a00ec02e814d235606744e687d90f9a547c04348319612025236dc05d12a918368cd90a08b4f02544a4860d0b4e10fc139803f00ba022c3e487e10b82121404180c100423f8c95f92070a9a3ed2306c949012a169c7f8803f087e42322d3c94d0129122639c90c880fb11242798830804311249bc807d0042478c306848f13ce13cc2e08365011e1a2434185a709120f044b386c302c2149436d852a92bb404c7fa494d80ba10fc8d549498fa602520ffc14d0392466c93c81fe888f404c79d40959292032404a89490d2e040c7ea909f139a1f744eb844685eb190417a4949812a252492086451fc5252604a9241255e27343ee89d70d2e111c86245b1a16a22dc85d4447853e29621d9c7030a590a1648381b1076502561428095088e16c478f8edb1dfa3c6c8eb87dd102a2572362c449144116c62238095050a19147718f0524da3cc2223c09501820a9606e8e24812b0a1404a80c924ee13942258e5309160a949728b3d017e1f742d584471fae1fac7ec444789160db42d890a1088e47ac308c69721590db682487eb208d0a96a048e5301821a5c9728683017623b43ee87d50fb61f1c37e89d721e6201c15286111fb10a96152836d0ba642b21b6d23f1caa4072152d049247e3ff204ad27709ca0a141f9844b0916025497282a506da3fc43f58fea86db0db42c6926d219116364e687dd101a443439c436da0ba258443942a5a5ca502434b868311da0a947f8925f1f690a960ce935b0faa217c93b84e5054a0db429792a30bda00b21b6d4d3205e40dc23e858c854b21cc92f9002812b0a1493b84e5091601d421a83f32812112c97292af012a122c152836d1fd2404c34b8ff4854b3efc3f58fc0812b179c016860d0ce615542e3808f0d061a2447692a323521b144a48095036a0d8499b87dd0b5629244eb82a51c7525267d4925f1f810a96508826d018a0a946f5939b1b1516360e485b50b1922de0e48e548b6325943a4436d8b621d22142c28506da3c7c4a482351e361ea634b86e9a0263c8a1b6c6451dc60db479b82351e62496491091d70c5a1e021b6c48b089201141b689611e610db623e829f116e495431c88ed1de908d62248234850b0a14064927709ee4b942458075086a112c0278b59053e11f47ec8e77008227340ce86e90fba2a7c8db93fd13ae1c9c315826314b202bc1b690ad0a0e3df44a64285808a4b9432282851fe20a7c05d90f5262d0a169728285008a0a7c05d87d50fc24c5c02280bb0fba275c86492210f524962142d27709ee4b94022848b00ea)))) (q (q (ReplayFast.packedGroup 6 0x350c5f081f71a6507b65ef81ed1a6d105e316841689bb030407a8133033a1124049848109420374a048075011e1a644f384dd21b64d4c30a8479060e0c4c8f681e107e20aa447a8c630c5a31f223cc4d308f11376a0480750902128406086ab0bb6175427188ed03b6123c95186a50ad202745fa448f80660aa44c34479a1b624ec1584385819227343ea82a90a7a1f8498b902e8293024c0ce8041017e1f543f0930f295e0522049c1330892120406080a5030a024c27d8384818f031c5f4862d17b1031e314862f17ad024e09980a509e6061427884e5090211244f3819d01ea03048ce93b9002e015c1be86b521ee45bc183907d012e123c049814d018e17dc3128381036e2f1c5e0862f1795031e0a6805d018204cc2478449233a005c1be80572772067406391cd0b5e238423c905b1086432223cc05d029a010499491ab0fb21f34043862f119d025e27b84f109e61a642e6884e812704cc224919d00ae4ee424089e701ea030424780931e5e11e43128604812711fc09984810fd63cd404b85b50125123e24082b6812f3bc47808843012d11e679b8f2f1e0622f479d446f830a0372233c00d0fa910ee22782ce87d7113c00c41ff8e7242820a4c8b1215104ce3ce81ff016e00dc0a481330082030421d93290fba16ac237909d1d263a44227847923be119c41e80dd0c720fac52e8b21218511e685f8933123a24da21dc0370292067445a90b883ff00dc0a480410f3a24f43ce8037033a1c8c48f4149806e04cc0ce804101ea07fc21d84790292104c4519325017d05260a4909a88f304cc0ff84790876067402080c109164264906930e8917171c15b84d1089e118420886690ae910ee154843a88f3120c0ff82a901820adc21d82a90266067402080f50292032434c909f295202fa0ffc133033a03040ff8483116a0adc84e41ff83fe04cc06088850e7242aa0ffc5c703fe0304268844f056e104423085750cd2115c86c8769218d07fe099846f213a113c00c8413217e07fc795446f833a22d222bc5cb056e13442278cf108c210442ba87ab0ede4f1a144c9cd0faa1f849874133853e52bc4e687d50fc21f742d590fb0266101403e92a9218504ce4e687d50fc243ec202807d295e4c5c85f8e930fb21fb43ee8815033a010422b94d3204602dc41e863905120a1c1a5800b001e030c0de8133065e24b425c92a1223d11a60ce804110b5119e26484dc888f00dc9119405217d0eee45880c8859f015c23388ca803315042688cf10822467449a80190dbe254c16743af8046131c37c93cf0956255c48385db06f90e462418541126a2104116438980ba44643f489d712a90dc6227919086df0dbc1b88c0c870f17a41dd80be86d71fbc9cf425b870e202c0db4223854216ac4eb8815256a0b0488785e116a906be05a825a833709cc0cd80052a75066e1508273058254ec40e800b1261000e150819b000649f2009c03908f614c491e80bb0026485a0aac3e507ba1cd2063c44f233a10442968525002e1dbc36c8381239a0c241be84f8818b336c66f8cd10d1a1e2c65c40a78c8222ca01bc07d089e00dc04780c123be03748e984d70992170404a81d9091e0adc53481b70a7212c48c285e10d2a4e0c34b80c71196029c06290211fc61c8c85b40c58ba202fc3ee85ab0cb6116c47794d312ea407a053c0a7018a055447540c5a052155c82e40a788f2029c05e87dd0fb616ac4eb91230cb6116c0d790130ac2031480341afa05a174c7ff40c78b82123c3b98365133611bc337886d12d50256247854d147608da01bc07d006e030424282b7034601f4534819d1fd211f434a8b5908c900de03e869714d2113c01b8095018e169c2db82230082475c0d787d50fb212c43f090f30f9a474c8ce848b00ae1832111c8ff1f6506be02087b926f5031e04a803700fa1a5c534844f090a030405b80c701ba1a54250808f0b5e06bc7f890d71e6e05341f28afc835f1a5c534895d0d2e113c24291d70fba1f6c2d59123075e467420880570bc2196479d875b20cd031e05b807d0d2e29a424291d30d2a12c426484d7018e3fc486b8eab1d5216dc56a839126f5031e05e807d23a6135c26484b114ba178405b8697089e12143ee87db0b56448c96e8eb11d660ebc56a822d0aa2232c32d906708b2031204ac037018201f424282b70d2e29a47f490cd07ca010404a81db036e409c0df80c724c611a411190b4812b121415b809522e63cba04ac0b714d23fa474d8e9d089e12148e984c909ae2b544e6822d0fba15444eb88cb058e09b482d403780fa1a5c227848508fa02543c792c10962474c8ce803701224ca403487d50fb6288440388b71e590256060807d090a0adc34b8a69012a06ba111d1d309ae2974534844f090a166ca03836b0446225a15bc44f088d06be15b8fef035e3ec215bc0410e72273400487db2742201c45b902c812b01f404a81c908fa01f434b82b7017a1c143ea87db0fc2201c937805b0b620e2445b8f348713121422789e7016e474ca8784c909ae0e249148adc8c1b01740a69273010e09bc80046059dc21c8c77945a7a0661c8c7fa43af8962132426b856125ba14bc75983ae8a7329a422784471b31122e7708f3b1de616dc1f281bf0fee47ca234c0c111e5111e20985c7070b037425041af916e233440040979b7e18947984095890a) (ReplayFast.packedGroup 6 0xdc0489571012640c401c829f017643941f687d481272c2403340918066081436d405d80ce0174048847d01c902460d18067006e0244855805d26b61f643e6843f04e62852048c067006e00e402e80330122024c0e68a691fe5024e033803714d202440198ff31fda4eb467887e314023f12048c033012602445348ff31fda171c26885470aee466c0d887e31fa21f5c9c0409394d23eda048c03900ba00cc534820501223fca033c03700663b945348f211e72497c0338ef72ae23cca033c0331dca29a4790804508fa4ca404887d500d23cac24086c480cb119c99440338266112401b803301820a9404d809d00ce00dc04e8093018200cc099844901360a94032848100823c6c2ee8f1c813b030401981330892026c1528065006e12040208f330bba3ce2032c133089200cc0608065013703749db4065818204cc0198065054a268c01b814d00ba01040df90cb265246ac3ec843f0f9a42ac043881104de4192032c037134627343ea87e1026600cc06080dd1c4a019404d91172196111c80985cd21b1026e09980c1006603740a6805d008227343ec87cd010e1f6c40387d50fc211240ce85c1075625fc0de80c3057a07e2032c133018200cc06e8e25134627343ed8807029a0174224819d276e4b14244954b21ad00ce01b813325ca02840198133013627343ee85ab0276019404e906520d228dc92f865b1282401204ec0650276026c0ce809d02ee435204ec0650266028409d8e250d36171c93b84f7006606141f9809b139a1f742d5844b0902503403a80f50182179c3308a130e4e12c49128af911ba281448481db013a240a032c133014204ec04d89cd0faa1f840c28033281201942ed88ed070a210c0a4417792ca1e5209dc133013627343ed88070faa1f84050819d0066502434c813b00ca176c476913b02934c3c29e90008277524c83288b720d902be2f689a6813704cc0c28033013608c4826409b826602bc0c280a12812112c93b8075090203d406084f109ee171c712814900ca1a6435585db0baa183c47686fd03b6123c352809d01364e141c0830505721f146318c7d0c5a31e2057c133030a00cc02080c91086223a050c0a1015e028409992e5006627343ea87e10276071c82f413b8b1a028409992e50066432c89d905a814304cc972803324ee139422584810fd60284126926d20c9028602093290fba275c099844b090249dc27287eb25ca061401980a10d3204ec910925902ee419c31682a9058905de09992e5030a49b409dc1330896120493b84e5006644ec1b640a18266112c240927709ca1fac01980a124b2179c9368872815f04cc9728185090200cc225927709ca0db4468824c814304cc972804127ba42a2019c037014207fc09980b700664b948df8909053e261a050c19d026650242258481281a02840278075018200d409d85db21b602bc056814708de4ae4020836b110104ee099927708961204a06804f00ea00d407a86a5033a02840ff9409254620f4476817702fa05e409d81e121b609dc355824d03da14141c0850d0f6a064a126c133030a49dc272844b090242ac3f590a483db07fc07a81ed0ae2179c86a41ed833a04cc22581c905e507869ac8bf4827704cc0c2819d014207fc0279409089601d402080f50bc217548b785ff129e02bc37381470d920a4c05f83a50fb60f5c40381f9039215c485540a1826649dc07a81ff089646cc03e81ed0276051c06094090d6a1204a06804f00ea10d4972869902be141c54b80a104e2185418981e1049a17e43318289121603e43524289816e235a126c19d0266120402080f5047a0a3405f8359061a1f643ed87ed100e22040fc8a052912093448442718d56175413841eda812112c8d9807d009e01d4057916f21b61aac9728699104a07b405b91bf005a24244d58629132507b6a048075009e112c05790db0d3212042ed86ab12361a9447693e303d909c611e82f7047d07fe09989cd08fe1f7444f94090c120aac96641ed893e538a0e3d30f20b5070e6328cbd03de32ca032d4af00c9019e0df8647139a1f6442587d50fc21f7444f847f00ce48848e7861f2121019e9878f2e80cb024c1dd81330d32070c02d837d0c2a0c4c3be844909020c6406081e1060e10c427884e526a6436c35a806500ce00240df81490126279c0ce841b07e2071c0e487eb091e07b485385c705620aa43a8895b15f240720f6c1c90eca0aa463f41c79cf239d485682a907ca34c463b8ca5038e11020e1c1330d3211242408319037e024c20d80c103da502486d93530c2a0914183831307e2078439c8e791cea42b415483e51a6231dc65284410386071e0e38271060107b639c8f1c837f04cc04980410182020c02e894d054a07fc99293288293052402e804112ed0526099844908fe120407a814924ee10c4217801700b601fc23486152a3a4f8c47687391de5052609984810892279c0ce80f5018213c427b84fb0a0213fc0a486990942023c06e8075281207b40b181bf03b6123c144861508f20c1c18981b707e2064a144c5db254614bc47841ed82660304224848109420374a04809301ea0a2426e81ed0d56176c2ea84e311da405c154870f142203bc203900083db030407a81330892024c24084a101ba502403a808f0d32279c86d93530c2a11e4183831323da0fc415481ed082e)) (q (ReplayFast.packedGroup 6 0x29a4000800500ba1704241800d0182026c0ec8437089201cc2a093211592028414a8129213d02862a085d880e7112421b807d006629a4457800c805b01f40198a690002001402e8483001a19cc06080b72ae215341c18e71013600b421b88ae806f00dc0394033800a017400680330182026c21b844f089201f40948fd480e7001402e800d00660304039809b086e11240948edc80e7001402e80c100e601fe224809a80e701cc03ed4af001901ce53480051e32001402e800d0182026c21b812880cb02f4876865c800311cc00680050066000477184950e761ebc2f083a106e2230a000c00d000a29a40328001008a446478f867b0fd10196534800d000a52bc4494037801a4c94995400d806e11cc006402d88924de403f848313ce13cc2e0897f0b460f4c3bc94b124fe2832015c4f3014900a6227809a801b001402e8483006603047728a690b823c84022809b086e112479592630fa23bdc799854d2afa4db2002c005008a48ac016845500520034002840500fa00cc7f292e50d32120493b8ff31ff6139492f87eb0ade3edc7f68da11fa100a6014815b00560014032826300e605640508439014604a4022840500fa498c80240a388722452050c40500fa02bc3ce905680e700a40514065800a101403e800d005600a4032845502b60134a07915d22be0c44012805b018601cc9d287d50fc24464118905680e711540ad8311005600140268029080a01f4032940f22be457401280730b760a3c21c8129085a324c51f8d0480e7039473e811f024a01cc0c484b12112028431693fe81cb127c25340c381fe039406184b10996136c081811f03124d6c84487d50fc249bc0478069087217b4829410385a60b9c0348699093e0e0425340c3824a0b9c17780c281cb01cc20782e705de039207fc6ab23ee178403982e7081e039625880c38d32127ca9e4073823e25a4092406588aa0a0c30c807322b900a603a802b28124aec2c592770b324adc12a8481000a101403e8065001a1a64972815b009a09ec92990db2a3a0d1419b86ab0d6e030c04992b3045a00a409284fb0b29030e22a828f0ce2127ca40875c80570034002840500fa03040158075089a4b9406192b7145a0ad413a88e30d32502403284810c2a076c35a8603117e1b2c35b83ef06ba1ddc1ea40c380564b9400680050d32101403e8033295e08147fd8ff307ca15ea015c02b000a101403e80332482205a015c02b01470014a5780a1880a01f4920907f053e1c3a015c00d009e0a34002840500fa0baca7883ff02b6115405094550b821a6404780a30962136c034802b0ab6555c0c4880e8147056c9b48e2d08e2028c29685f9104a0c42050c455001a00140ad93691c5a0a3405084b108e2028c2fc8311095614a429285cd1049028617580a12aae178420740a182b600bc012938722ba0624131878126b501a624185c1070601a204ed40909025034432400d801a00b6a578004801b001400680a1274a1f64425840500fa027401640a1a74a1f543f0829f262d027600680050b82120c9d287d5008a101403e86452186498c21c88e9206900b685f93ed21a9003600293a50faa43cc04e840500fa03fc006804d0066030495b8075089a4b94a048065090249dc12a84e511c6503430a890f03b624242e785e7081e00b401a80df01423abc81887b1031a0cac0b440a18bce103c6388263274a1f744eb840500fa00cc92f87eb200a08a43d88deb19062d842018226813b0014202807d041e28dc006815b009a0014202807d006602749d2840f21d61f743ea87d90962002c1f6880d10962c1410a82db024a03ac81892e5242a1dea04ec263001a056c0268005274a103c3ee87d90962203442583ad086e0c440908189040e160a006c005295e101403e80330019024644f829a800b1e7401b8033012200145348a5d2ab217849268fc4800b024401b8005006642ac7ee92e5213a114c85292010126549c45a4091806e001404890ab215e4b94081909c812300dc0198a69001b08145ac8ff6800b15fc02e874f000a00dc0198091013a4b04a1884b10faa474c0068fdc813b00dc7f58fd71fda55640c28fbf09523f82048c005006e00cc2098fdd1fb60aa40488da11f5a1f1c90e4091806600dc2098fdd0552072423e8fc907ba4c62002c1c908aa00dc23e8a69000a42bc04e907703420244852920120361a6429d85ad294e42ca04eca6908aa00dc04990a50123068c0e480bd0e0a1f5448b909c800b29a40e482a9261e1f8c3eb87f91026191c5148287286200140078091017e521c0d0822f2076411c049c5c700cd024653480c880cb4adc8b7940880bb01741c4806480d30f3c361406580ca52bc02e406580ba22c4034805d006603040488ee31dc23b6c76e87c11dae010c15280651dbd0246034805d14d23c7c78e8f190d323c8c3b2847f018207242da82a51e3614c4032859100024bd2034c0330122024c0348f1f14d23b8a034c09300d20fe402e863b013a29a478e931124de3bb43f19571034a060204ec05d012600cc7708edb00d200cc93787e30fae060499b85311dae33c476f4093aaa60172048c06900ba024c3f2885724d2024478e80930fd2227c02e860b0e6e1a64791409393be0172048c05d006629a440884a91dad019e3ab870c80bb019c01b805d01222c24865409180ce) (q (ReplayFast.packedGroup 6 0x4224258801a803f37340d0818d034605ac77a82851e61006e21c92491632095c9118f05090e006c0c38ee300a64d6c92e87db0bd61794403801f1dea03acab78a51289e04847988f3702d6051c2d9941a803f3b8c9ad87db100e3734243808f05923cc400f8f370842008c06f8e63276a06f406c82ad0715108679880530242051c20dd54b06f31a5c79f401fa6b61f6c40387d521e6014c05a8045274216cc0e080df16822fcc60d83350196007a164d35b0faa214c87990891b8e01142aa929b1e6e11d41ce93a10592002438886f10841061e21c8517139a067479887d5211243cc258932d2536241c9fc401b84ae488c21c8b1924923c1420d818926b6497484487dd0fb61784258883f100e006c0b583dd09f63b8c0dd81b50a8e2be4393829306f20dec16d80fb0d5e061a27dc16b07ba06249ad87dd13ae178405a805309f605748cf8ac50a0a0fa46f990848a0b014c0848115003e1c1a0aec15d268d13ee0b583dd04c60b1a00dc18926b61f6c40387dd13ae10e484484b124ba178412b9223163249247828697003513ce0178209151e0c7a00dc1891b9a121c0478f3f1bd6098c27992db0036005c27785b50b6e3cdc798893506622bc4a2444f39b9a00bc012820b09de16d42db8f372a2e3cc226dc04509ba136a12bc4f309b611dc12b44f388722c6434a92230859137623b860b0d75136e9118416829f10fc0a744cb829a2bf2259c0392446252c0ff44718892113c238824c862b0a0c12bc60b042105c62b288590cc1034618a80d10b7e10a40b8825700690f461e880fc895f3c3c78a81df1e1512b624883828797507c1af83cb01b112ae1e880d689531a442ce8612894f02a479943ed845e0a7c2b183ec892b1a6413b42ab861e4b1c155449399761e0c65c448f887e066a023c04704d612260a69305006511fe4c490e888fb1b8445642438d7a090a23cc577072e15d2239d2ff0cd6198c4da923288e3488c102440b87de12bc67542b1a69a108a076c0a1081603b42fc82b0866302d4198446fa3f24d6a0c3c34b030d0ef6a4680350d86080c1de8674871749fc1c5446b8172235491d400180023d1a234c00119fd119e0008de288a700046f2444d8002380a223c0011bf911060008df8886b00046ff4431800237ba217c0011ec510b60008ece882f000476843ff80023e5a1f6c0011eb90f160008f8e878300047c243bb800237b21d7c0011ea90eb60008f50874300046ef438980023d321c2c0011e9d0df60008f4286e300046f0436d80023e421b5c0011ef50d760008f58866700047b0432b80023b02193c0011eb50c6e0008f56861f00047a5430180023b2217bc0011f150bce0008eca85df000476242c58002367a15cc0011ec90ad60008ec2855700047a242a980023d7a14fc0011f350a3e0008f48851300047a9428380023e7a13bc0011f4d09d60008f9884e300047b9426f80023e2212ec0011f0d09360008ec6847b00047c6423980023b32118c0011f0508be0008f94844f00047ce421580023e82102c0011efd07fe0008f9283db00047d141e380023afa0f0c0011edd07660008f70839b00047b341c980023da20e3c0011f4906fe0008ed2836300047c041a580023daa0c9c0011b3906060008df682fb000470241798b6638da0bbd0ed286105a64fc866082b3068c90c414984022ce40a3838d024504fe3b2847b0b6a21fa08fc023002e047a09dc4b3096e228209ac1d314e503c63fe87fb102a1f6c078935e806700ec019410798aa06c41f7830d1ad902a609980a9026a041c027867300de036c5a88c0a826b0004150821911320a6c7c594090c1240fc4384107800221ac03786570ce6121c06d93652a9e0acc18d825d1cbe50241f9886f1f9e182c2ae8bb481e7000498e8f68815304cc05480f31cba4172079c13b01524d9414c8ea11cbe428c74f804f11b210dc22590b723964e92054c13b00de19cc24380db26ca2d44aa7831505660974a0480a901e62df4305886e81e719ac339936500de036c243954f05660974a048b5110de182c5b18bb50c5a11545ce40a9a6ca097412b830f063601bc06d84872a9e2b8405a804f01520ffc01a8107051a03cc333822c81e702a40bc84ad026a03cc2a49458820f013c187831b0472078c33186e7020e08b49148492827700047cb80010d321cf47cd413382663cc409d88431e0104ee0998f31027e1f742d592b50bc2227c09d85e71e3504ee8c88443027504fe4e693a51dbe29a478d413382660a84161881b10321f5c4098861285e3c049d28f1b0f8204ee14d8f2482670f9434c8f34825311ac326864f0cca52aa081c31d061605841e74101864e0f0207fc957078a255c9f9883681cb1ac435c86a90d6e126415840c387fe082c2f994f10c1e0ccc11e40c1890211244f340a58e8e53ca051c699009e11542e38481281201d493b89e7281a13dc05780c1014a1a94051916f01f1030604785c7016e151c48385d9006a193c1d78574815f01d426a815b22ba538c35590da814b503409f81b50d4a281414a8578814712042e380930eae53dc14689630d49028635e86ab0be62d4a03ec921047501ce3b285b51ad901762aa80b30b6e20c201bc5a125a24d3a019c14d020100b632b85550ec20fbc18691950fa500362a5871b0459001623792c4800300dc016807d0066) (ReplayFast.packedGroup 6 0xaee10a820d219a3de479d8093016609361398b60841b08547bc8f3b26561f64425820d049a1a5486b424d842a3de479d90e914d242b2106c24d20ce1124106424d8346486486c420da1b208547bc8f3b041a4cac3ee824d236642b410a8f79091e3cea126c0530b56435c8ba805d04470bac111420d842a3de479d8e25219a01c40d1882714d242b4224843f167606b41bf4187830e43620efc69504ee113c53483af236607640ce9218830f0b5c860417389261e443c58cde8283195c0ef809f23661a5434c80fd14d2477c41a820d090e4d9c0a08a271cd216bc25381b702e63d04796860b168905ce243824d02e6061c76b4173838205ca126c487030e3c0a106c1bf082e083411c418787ca061a106c13f03c5061e0c68043030e02fa0efc20d01fa077c2168699037e026c38f823883bf121c12686990d2a4d9c0a093b71cd2129c21c8f2b1e5a077c793424d887220a44b8420d81fa083434c8697085a3cf40c6935b0fba227ca3e823b85363ca2106c20d085a06fc34a83e50e4a105a106c0fd090e093479f820d031a0f9492e8b3b06fe2e442f0838f072612f41f8833d04750936243869526ce0504513824d1e822b64796424d8d2a289c24383e5172212f41f88341067a4d9c34a8487016a33043318669045a164c325420d880a09f41f993931e0a17b465f414180f622ec9de954f0282165a07ec0fd003a3bd207ec0ed01f9079e13684e10f5900760b48ef1003a02f43ee85ab0c824aa498e8a6e82d305a477a901301da3be20b4c1e71dee39740b48ee883cf50c43ee89d702d23ba41368deb0d263be20b4c0ed10223be40b4809e81db00740f3809f0d2e113c77b86991dea210c07688da83cf00749ad87dd0b561a5c34c8ef729323bd20b4c01d26b61f6c403954b0abe04b42db83e50fba275c19584871b4e36ac6f58403058613bc133807b01023bbc3f9851702a503f677c83e50e4a1a5477b40ed8bc2464477440e3933e17c489683190c2a1ad4871831309d2077204fc0e31e4209340b4849d01aa126c34b8f2301da3c742438db51b6616d41f280b517262de41f788c1097a0e5418f80fd0682027a0b4c1691e16079c3ee8a5483cf038c79086971e4603b478e81e70b6a05a41f78f0b07be083439785ab10c619843cc86290b8e35820b4c16903cf0aec78d416981c63c8434b8f2301da3c740b485471dda4dbc8c494a682d3038c79086971e460f940768f1d0b6a093424380b51b6a36cc11686530ca2171c4ab8a250aea11e41cf8cfa81db038c790824d090e02d46da8db301da3c7c0b48f0b03ce0aec78d825f0b7a150431c86510d2e3c8c24e86830d0a551c26194250b464c7478c8eed037a139477e936f031a0d543ee87d51db6275c8798853236e37ac48c86210c5a107a15dc0ed1e3e038c3d48f2083cf038c790895f1b6636d412680e31e4205a478582bb1e3603b40f342bb890e02d412f85bd0a82388432886850b461a1c89e84fd0046545a0b4c0e31e421a5c07681690575079e8098f1e82d305a40718f210d2e3c8c1ef836101da093424380b504be16f42a082d905fa1a141f785a906b6130c5c68eec82d3038c79086971e460f7c0768f1f0e5e0d8412680b5093a0fbc0d0901316c205a478d86210c5a097c3418d6281db038c34a8f2081c70a840f386991e3e038c05494310faa18ec3ee88152ace51ac78e889f0346236c9fe86210cf21d8c07680e3015209340f386991e3e50c43ea849f093a130c77685371f9a4f7c78c41e781c6108405440ed81da079c34c84491e460934339849b01c602a478c8a270c1616dc5d641e78d32079c9db8f1c83cf3c8c1268487094216bc07180a90ce602d42bf85310eca1c5c1c5933f2a8e4ef414c81e6871719cc126838b1e3103b607180a91e3e03b41e68f1d0956038c0548f1d0a6211ec31d824d0b5e50c43ea885f1582505c78c43cd9e3e19cc12684870a0a0f3477680e3015214dc78f8673049a4dbc3ea8fcd28fa3c62282c0e30152171437440ed8936038c0548f1f01da3c74255c5b3286223f43af40ed9e3e19cc1268487079a03b477643cd9016074c26183cd01ae0d4c15940ed81c602a429b936f0faa3f3435f40e381c63c7c31d85051dda4dbc3ea80ed00223c72076c5051dda4dbc3ee889f049a3c4414d8f1881c7093424380b51b6a36cc2858f0b0eae141477684ab031a486477e828d014203b476d804101c602fc3ea90f3250a3c741c180fe8a170a842828e331dd9141628287dd139a55c476d450593ae0a8416193ab07ca3c2c4458f2289f7202c96884c2895712ac2e380a8895717047768f1d031a070441688030abe17347914421aac23c8a1c5ca270c162eda164c77903ae12aa099cbb309362e8a00fc3e5003e04cc17980bd030f1f743ed89d7100e0b0c99381fc82670f94a1890130fba1f6c4eb88071bd60b0c2af826d053206f406b8257056a10b4408824c803f0f9400f8133286214c426290130e621f743ed84b113ae201c6f582c31caa09b414c81bd01ae0ad43d0842d05de2044a27824d223e078a099c13305e63c948208f32824350c48929094803f08e479d8f2f1e4e50c403d850a803710e49248b19008a488c782801b0b5e17042e685c71e6e3cfc798853112021c7c38481a326c63b8c77a952102d5006e12b922308722c64243808f003e))))) (q (q (q (ReplayFast.packedGroup 6 0x1f743ea85ab10a6051495a91750bc2179c177885d013e46442218f0d06aa492c0b484e50be9051625394310fba20fc2d594cf0266007c58c8f15013e10045b083dd0e660deca3a8f0704c60b6c2f08057233d05060998141126a4a6c393818900ca02f420b87dd066216ac273414189624e341f5809e8267007c2168f111e5202d46e68dc90266027c1f58f3128621f744eb81411e7a1a5c1b28f3f08764e4c6f54141a862024604887dc8267007c9d287dd113e006c14d8f3c8037007c00d40ff88ee109c9a486808187068ca3d40a18e420d7a04dc64f06f101f639883de803f028403e8695094e068c34c801e80fb01f409986951e0e02847809561042d01f603e80ff01421a5425395610432226406184370d32026c9ef829b1e59030e05084a728620a848e5808a80fb03fc0508695082e02d425684a70346374c6e888110116027c21c908924ba528c25885e100a651540a280c30d860bc403e84f3048103fe0508695094e050421b80ff1e72068ca188121098a1f5439384b1241e112404f8f2b24ba2b042f0933481ff03fc408809e81ff028434a80ff094d050634a81412366027c05084a71e72068ca1885b30a621a7c3ed84b12946201c891869900a63d041dc871f2a9612bc07e81471c9d05060508695094e46cc04f80ff87ee1a641b4837701cb1f54a1840a18d2a1a640dc814107ca0c340df8dd71bb63d0420f8757014202d410c889905363cb471285c701ca03fa0a0c6950d320cbc04f81b9008a4e9439287dd0fb2105c7a089d70f7e212c2438deb05860a641b98f2b0872103431586210d2a05043188b7f093a341a1b9c6951e82105c6e98dd1267e127c2438f1102520dcc483871f01f906e609981b8865f1a5434c813319e206e6784873d1e0d04ce34c8132803f117400f4133826606e40ac80a88373010c099820f0d2a129c7a080f70346138405f41338266083c34a8e5d1e2a03dc02186991e8237ac40d87d7017e4e9441a819d013e137c77241418cce117400f8907106904ce02181a1017e1f744eb83dd2a61007e34a86670cd606e41978133082e3ce405a84870b6a08b4210849b093e05042a384a7003e0482210c473093a11e4131827d1bd6464440d8715013d04ce0dc86950cd60cbc2108493094e16dca1887dd0fb6275c43188071bd60da43b294a70f2e03f4317862b016e1c5c099849d1afd124e0dc86950cce0cbc21080bd0fb6201c48380fd294e0da2210c4870932125c11c85b508e50cbe3928f408373199c34a81b909560cbc0df8f410662108420f87c2865f06e433384ab0282126c241866d0d2a124c2a08331065e1fd41168417286a0a8428144938372199c255814109361a5425385b7092512ae05b883c892706e4239cb93286a2d020dcc66b0cce1a5406e849d093e02d4198883d094e11cc2db81b9051a09f423cc479286a35846b4862d196911e66028c4f0c5a30fa0dcc3ef037230d2239c6950cce037419880b5107a12743358f410842107c05981b916c230dc3168c3288bb0f94186841f1e81112e0d184a688430fbc20fc28d1cba3c221efc5b70727068c893438b84c244821bcc0b5090e08b21b9cf3906d31cf479d435982021d342e394aa86330d640e883c901ad085e34c8f0883370de479e413585420c62045c07f1e220e2c1c98811078e01fc78881350b82085c1c5803f087e098c03f932b0faa1f6487987cd0116016c004849108ba03641b981bd26fa066c8114135871601fc78885c1072620441e3843f25aa09cc2488555034649742f083df026a0da40dc8c01093a2cd21efc19b1fc90f1e905909c872701fc788839320ae1a64ab09058872701fc78885c1071609cc10b827d016a12b4248855507260f1a1e6c1a308dd0f1e9988e5d21390e4e2e0808f089e29a434c810308e6104487f84d7240a480c41e91f71b3206dc30c8bf5060e0e021c5c07f0b82085c7888f2b0d325584796407f871601fc34c92e503fe55841b6407f80fe0c021c7c25d2ac209ba1c5c38b087e020c04d844903360db21c5c083071601fc102438b810600a21bfc05b29d50d6e971828e86ab11dc1e34339891e1a5413a432f8906150428a8509111215d218cc21911f10bfe0228039013d0406197808f09061504116810106710b6636b8758842f121c06d8a96841b15642c082ff110e16e20c3c5e90bda42c2025c04b1e76061c833820d1fea00ec0a6819d0576471c85687d9042e1f346d290c0842f09ac0a6803b033a1eb43ee87d9101a1f343f68087008e002c25882170bc24ee215dd35b232e46620c3c2bb21b2012c79d818705b2123c856418780963cec15d818685b31f0434d42bb8d2a435c1068ff500963cec01d8215090e02d47598eb125c642b421d8057089e194c20a919d045a1784258814d0aa2441481989291121012e22a82d92182085415d90d71d66397c8568eb111b21a54027804b21b10b6610a8eb326ca0a64758844b11b2013c5089066857708547598e5f215a08347fa8eb10576430422588d9009e419c2f792592ada433215dc2151d66397c8569365053210e4545420d842a3acc75882bb21ae083479d93652942397c14c8437151642b2106c2bb21ae08348608a69236242b215dceb11d660854a818f3b041a1a540c3404b8096419a106c2151ef23cec10690cd139e42b415d92e321ad) (ReplayFast.packedGroup 6 0x2d400f853f00f228cc12c80f780a603da073c0eb01a6035c469801700ee0b541e49529035d039607d8019003e37344cf8dc50c8236e456080e4800703ec0cc8019003e039c07f8f371dea05ac1a680030ada066a07fc05d14d203ec0cc809f05fe03f695680be800f03ec00d8007013e0bfc0a080be80ab017400d801d01fe027c02a8aa681ef0a4459b40e781f6017400e8019003e039c79b864128621f742d580f7013e2c848ea40f7803203ec00f80f71e6d039e07e836101f600640ea819900ba02d400f85b3038205a41489431098a0e4c3ee87d50fb64ed439386cf102a43cc40380df001e0b440738167294e07f41a5835107ae0e8c1d382e7022e09e40b892e9050e372c39a864921f105c61eb8299057a20ec24f8b5682d303f407d805d003a014c17585b3286205163ea87db21e6201c19a40fb8036007c79880ed81da191404f40ed94d2017600d80ed1dbe01743ee89cc80bb006c0768edf008203ec320805d013e00742d587411e022c8467b40ed81f6017404f801b003205c407681451dc23b94298816924323b5a0b8c0fb02e20bd407d805d013e0064770853102d21d0c76b4171828a05c20b4c0191dc2007402b8cf7257a178476e80a787f211d4053414581f6475c3ee805d013e007422784110bc23a8a07dc05d013e006c00e8019003e3cdc7988ee30352475c02087dd0fb6113c406880722464674208842300ae17847829219040e086c79e80fb0835017600d801f028a3cc477184b900b90516957801b1dbe03de32081772255006e00d809f0c8a051200dc01b02d203dc243818f0bae3b520c7c0191dc24dbc3ed8807294e05c634b8ee682d305143208a6902d1051600f801b1dc655c400f801b1dc6006479b8ef5028a05ac534809f031e4e920a2c01f1dea006c77180191e6e37346e48487016a00740d9802b05da3cfc41a871f294e027c4018b250fae1eb478240f7803e03dc79e86470542006c77180191e6e121c00e8e5d1e0a014c0a28ef50a7620d40e08e41260205ac401802b294e3cfa07bc0f702e2530404f801b1cba29a46788ed682e300641508219026a1c9444c862d0c4e0f741f288db207e03bc79d888b106903de32080f702d3027c17f8acc81ef006c77280191e721904243801d23aa21442f08f2b0cb62234472839d1ded006e00d81710b8e010424380b5003a007c0ce8169017e241c57c87dd0c721c9c130889f0caa03dc2ed829d13e208ea00dc1710b8e0104243801d033a05a44838af90bae1c9c04f8639003e1a0c4f8829d00363ca20b8c0410032007c79b87411e0633c4957809e82d3470407e4145a9be0cb2003c673003a006431d8007297603bc23d814523aa21442f08f0d07f2396a0a2c01d01da3b644e485e12795001e0548a69000e00649f88ee082830fdc00c87dd0faa16aca35917501dd03fe20284a71e2a1ccc0d582ff017e1f742d592aa81ef007c4f88f3c8057172c928401d896205a404f938d02d2007421c809e803b03dc00e801f00560504794402b81ee00ac00e8019003e050479b402b828a00ac00f8f3d096203fc0b4c4d101ed051623d80f709a2389417f80dd0f4e0a720a0c4b10f3d03de01584a70346050401584a701ee027c2588019028a18ec26280bd0fba16ac32d85e109b2113c770919100820e1c7814145896201720a0c02b094e12c400c814081ef00ac25384b1003203dc0a0c4c51e7103de01584a70032007c07b8f37026712c426240f7a8f600ac22540ed9056129a015c697005500de184948512a100ae258801f005610b40df803705e6134426a809f03c6179c0ce91fc806f007c809842c805703b404784850962134426984c7013e0bfc207803715aa241c07e85e7005503b624284b100ba03b407b80ff8f3e027a07bc01920263cbc2da844f14d2534476f80bd236e1f743ed85e113ae201c20a801709dd03b600c804b098a3cd202ec019003e3cdc2628f30806f267c00f8dcd114e36e2015c019003e3cdc38f8f3e803b134404f401980320074534809e8033006404f801d8c8a04ca00cc029089e007417e8697006e006404785c1020610ea00cc019005500de3a18132805704cc78490131e010076099802b082e02d46e98dd1090617047888f2b0f7a027c227801914d2129ca6894310fba1f543ed85ab13ae43cc8918037003a130c41e800d0c7210ec98e8f06806f29a47728dd3089e0064253801f0d3617040998dd102c614dc8f98195036e05c40de834b0e4e118c21d827d01ee0b1c0f78c04805704cc0158835017a1f742d5947b013e1f5407e803707d6129a01bc133108614dc7e681330c76113c0b482b51e223bfa015c133108618ec02e8483006e1f743ea85ab113e214ca4c809f23be1704015844f01ba17d4261816903a613943b18eff0c1603fa01bc9cd274a50c405e809f094e062426f85bd1116078c2fa803709850176099805d028210dc0a28e2101ba0cc431c80ed03422d8405e87dd0b5618b432d40ed828a01740a084371c4203741988639003e1a6c0998f1510863bec0b488950fbe4dbc4e680ed29363b620b4c1330cb652642f09191013d051602e8141086e04cc25394cf28621f742d589d7028a3c54a3d88db013e17848c8885c828b04cc1ee82c70c5a51d202ec133003e16bc2de85c5094e00b40fa805c828304cc0a084a72862)) (q (ReplayFast.packedGroup 6 0x1f743ea848113ce275c879812911da028c00c828281475024304869501a2012c1f280a32a620692068c47b042103360ce935b0fba227c01280cd0d2a034414d828281a306749ad87d521e6019422a8699004a033434a85c7223a024413b8333087216d46d0834e812302449ad40cd8d2a08f41b6847b26b61a643ee81ff113e0ff2032c19d014e000a017c02f004a0a3c1e0819d08620eec11885c70d2a097434c812904de16d409f876506ba041c6d08907137e249ca2e827109320d9a017c28f004a00bc118819d008209742e3863b0176019400887dd0e4e0d744eb94a5275609c2017c28f0082067432b84310776009411884850b8e1a5c13780b90b6a1f748e089d706ba29646f582850532098c1f782931075009606680d107d60a3c07383c1008206742a08483017e1f7440a89d70b5619041dd85bd147608d410291af00061a5c4f8931d0cb609bc6f587270e5e0ae42f082630aea1fd4138804f25b603e426384d3005e00941de40e78d2a03461f580cd051e01040ce825d00364b941028091017d0336066800325ca034434a80e7061e4abc1e240e78872033400185410b7a212440d80d10d2a115434b8b19075a071c0ce83e524ba13d416382950c4218ac12f86831b020dd46b140d1819a000c972804501a21cf4073830f075e21f434c83ac81cf000c972873d139a1f742d5889f01ca1a6414d92a90789039614d81fe81a3120c066800325ca16f42a08a3b05120db40ce843924ca42240f684b10d32040449a829504ed0336041801b127e10dc11a80cd03f603440ce9515211249740ff84b10bce0f841e240d18106095c18740cd8106006c49f82350a8216f421b884910aa1f2c27284fd2536062492e80a7061e018c2129106814f053415d4011802223da04fc1a3029a2ca499587db100e00e429885b308d62d04a0c85070b0e2cfa04cd561051101f6141823d08ee0c5202ec2b902b2097202ac26f20260f0200fc0a904e9005629983fb0072021c00a81f7094a1a7a00ec2bd07c650a43dd401b800e482c0014019a23a0cca007c77f0202150414a8ac8800f001c14185c101ba477c12e9405001d001e001801903da29343ec884b000e09dc874922304ba00141b64007803207b40018a4d0fb2212c0038003149a1f6c4038a69051206740a69490803300641b580030072037434c82770b6a0f9400d825d14d2122c14484cb04e9006e1f285b50e3e0ccc6d082750a624ca444d81a30fb60a2434f8807035a12c40a48b3680330d8400d80190512000c534825d274a1f64425801d003e0a0c00d85b50929007e1b0801b00320a24534825d01ba2274007401b800603741ee938103421f643ed884b100e50741448a6904ba006c14185c116f211cc34c801da1d207b200dc00303424e043ed8807283a0a241ee8a6904ba37040de80391f560ccc53182750a6247ec30082770d3207b200cc36b0006069c06e814d00320aec12e40198032477c14140198afe16d42d9827704ea4b142458456801f095c1b64007a1d20972001c01f0006003c179800705de5524216400f8006001c177801f085a19040c982c5003a003c0f1804109761f742d58325037e172c00c809f0e82106415a40198006007c2168641000e0bbc00781e3156612ea007c003000e0bbc00f842d003208e400e88690656065c29d834d003603c40b682ff001e3a3c05f401b8006006411c801f085a007442891d50602178405340078006006411c801d000e0bcc00d802b1116078c8e0832a8037006c04f8003000e0bcc0df83e50e4a105c016c485056d006e001801f0c8a10b2003c00301ba007c2168641003208e48099431037e1f5456092c50601000e07680fb00ba000c0d18007003a006400f8f370b66006ca2781ad0522515a00dc0fb00ba000c00c801f1e6e16cc29881a3000e02f43ed88070fba205407580b502d601f41ee8ad11e7e06f400d80cd00aa00d4101802d221e3cf202ac05d003e05ac1ee80fb034602f43ee89d700323cdc298807d1e7e16cc3ed880715a206f400d8299057e014c9c9402d803e0a4c00d805d000603ec0d180bd0fb6201c00c8f370b6608040a380eb003a049402a812f0059015615682af01ca03ec00c801f1e6e16cc149947f005b173467d401b81f6068c05e8019003e3cdc29887df21c63ca404c86971e79001e07d805d0006068c2438019003e039c0d6801b017a035c3ed81bd100e001c79b816b0b662b42003c05d0006039c0d680fb0346001c01680548037006c182830705660a6400f805d0006039c0d680fb034600b40b583dd0fcd00b607d805d0006039c0d686970059006e00180e5090e006c00b80d3146603440478d2081a3039c02e8003035a121c00d801701a60d5caa783e9022e007c14980fb03460d8c0b580071e29006e00f805d0006039c0d6829301ca121c00c808f0036034403c80770a7e0c7c25e8b2d120a2d32068c487016a034c519853f055a034200dc0e500ba000c0758487016a04e400d80252a9e0964519401b80ba000c072801f090e04e4073801b035a043c047829301d602d400c84eb00f601e418f853f097a035c08983c915ea153c0a18b7717062d341b1858901dd039e02e800301d6007407b9529024e0b4c07340f781f601740d1801f01ed039e001801d090e017407280e703a2073c07d81a301d6) (q (ReplayFast.packedGroup 6 0x48c092818901be0c4405e8263237a20941a287dd0faa2b2449a86ab13ae43cc29781db12f2502437193550d120f541a5816d1bd610ba014c4850b8e03742508437163211c200fc0050002171c534863b003e1c34393802105fe27b2010c0010b8e1c343aa84d5076200ac026815b29c625e200fc63b0ce6001432b80012ae213542e38a69011e007c3938ac9126a15f4236854303120084026815b08aa52041e7890d0d3602f437f87dd235216ac32d85e108d2082c0a1807505260922010c63b00060bfc8a3823100220d7200fc0012ae229a432e88950fbe4e943d2401984ee097438f8332800b001400f869507fe000453481b10bce00140228003003e02ec58c8e3b0fba10e439389d70f7e0bdc95b940904c618246f582c70c660a7c1eb86fb0b9a29e2002c00114d206c4002843f16320ffa002c00114d20ce40d840018002001400c83890042000c01481b1087e545417b837f235500a600280290043000400c8083003e1a541ff8389033a00840d891b914b900860008019071200140ce8083003e1a541ff92e524ca0bda00cc01900361a5c34a806d033e0064001814d00760064001800500361a5434b802d038e552c40287cd1b4a00841e2402d8032000c016800500361a5c809874103b2010444887cd1b4a00840ff40418c821a5c32d85e12322110c259402d8032006c34a8697000600b40a6819f23020f0413780652a964bdc8ab402d8032006c34a800306b60eb200cc0190d321a5401680190d2a1a64020800500fe11448e98a5d0cc612ac25891d70fba1f6c4eb91232366077c2db83e51cfe54c418d407f8d321a5492c838e808300b42f08a5d000a010412e851700fd0106016800523ae1f7444f829b00fd00b604c83ae8033006434b802d075a0a240d1947b11b60414147402d80321a5c002804123ae1f7444f802d03da4b9403ec29b0789010600280190d2e010497280a303521a5c03e926506d901f60d4947a8083097497282050082137200cc01900da001403e806524b2024439692e50147145c1e2406580ca0f0203ec07d0122028c17a83c0814716dc0d484b90ace21ec3ef91d68123071c2f3826e80fb06a403e85b7038e09bc3db845b0ae501f60d4884d07820bd4137406d80fa0eb200cc01900da01f680983ae80db0064016ca5d0bc206a48db4019800a0eb40e385b7086a474c52e86e50962023c264869b046e4dec29b82a8800b006434a802d003200140368019005a0eb48098697075d01b603692590bce226c113406d8d2e0152032c72d04dd00b600c8695000a00040d88389255e0ffa00cc005000200640d8801f091e09d200cc019000a00b41478289008a068c38c402d913609748eb87dd0faa20543e2864723c20dda00cc005000208bc1c28231050649642f382270d32558410a4005800a006400d818500f900660028697042a000411790130d2a089a002c001003200b41c482f7000a00041c4819d08861a541ff8641236e2914079400585ee007c002814d053e16d40ce89cd0fb6201ca47402d803200b400d8185061e399c00d402d805a000c09991d2805b00b4032805702664af2032c08301ba1a540418770805b0064187869703fe16cc0cf803b0a624f943968695078900660478001003200b403283890992135c0c08ad50d2e0a7c24285b500da000c52e85e1033a02440e49559236e0ffa048c19d03cd01b614f83e50302113c031803b029a0fb405b822d0aa20b3c0e4826b010e1f3c403819d040101960998018805f00e4158402d803212c4000802d005e0e2400f925b04e900be1fc85310b6600bc9bd8288805f108c43a85b30a6251ac9bd83ac805b113c0178415000217ec099801f005a09d2017c051003500668e98019003500b696381c88033006423a83f900020e242988697089e0ebc20885e10d2a0eb4396865e8033474c8d78002800300040168018804b1334375876e8033000400c81850549006601280030032000467882ab24b606740e694f509160f12012c413000100660008413000d000601780190002000c01f8025075a1a541528007292a0c3a012c0010b8e000c52680dd0fb2501442593ed061d0006000830f008a01941d680bb0fba16ac012869729320a22012c001061e0194a048025070a0ebc38f837d11da01ae341869a80cb171c012838507420dc434c8129075e23b438f837c800300941c287bd075a1a541448699075e024438f80011b420df200cc02f00320192024c14d033a0aea00cc019005e00940518049033a4d6c3ec884b00d651ec9f6836c80d701241138441088e0f140f6819d26b61f6403583f70faa0b8442987dd113e275c305926908720a9c036925d2112179425a84030f75012622a85c7011e01242428697033a02e43ee87d50fb216ac879884b019a089c21a83c5038e447421c85b505520a141a740cd890a44ac9f68639047a241c88e8326814701240ce80b90fb6201c3ea90f30fba275c2d580a30d2e133c47680cd223a0aa42338453085e296472a912b0bce100c6f582470396071431f863d106647f2066c0252552089a051c049033a02e43ea90f30fba16ac01280a3019a526411340cd804a01240ce80b90fba16ac3ea90f30146502430480d0814712040f68283223a0ccc4838639225500662e3808f005e00940ce869500ca11549ad80cd0d32) (ReplayFast.packedGroup 6 0x2050cffb03d23f1a04ecb2f172202145ad405188a2014204dc00508f902661f7830d0f85025682a82d720d102462f48c9a8103000411f9281041210a203fc00100f209445194069805e4342015c005000219fc1e880d6804300140008a5d090e023c2278a6923221054208801709ae1324268802b0d2e01a4456807f0b82025473181b71b320a44002827d00060284010809d013241ec9ae840a80ff0004227802b082a005c8c88a5d04fa01fc39f849f14661a2c660407f800a0004227919114ba00ac5348411082a005c26b84c909a21a5c034829104fa121c45684b121fe023c001810315aa0de403f81b71b32154c60d809d18422fec38e85191756028a03fc001000a2b5413e863524524fac2ef915101b202440ba809905f6219c205907b17f501a634a802b800a00042278415002e1044534808f14ba121c040809b0d32127c081920506f200ac9ce871680570004047844f0822026c52e8a690102127c081920506f2121c34c84c909ae105400b90ff00d201fc9f0854b0d860edc8fb80d90056186203fc001013601a4243844f0d32105400b808100fe0edc06c8939067e19b4047841114ba29a424f8103240a02dc26b859d232209f42688003016a19f4057869119b607cc3c18bdc80ff026c2278699011e104452e8a690102127c081920500d202dc26b859d232209f426884b1000601fc05ac04b016a06745fa407f84fa01fc05c8bf480ff16d403f40b787de50d41cb867080d30004047844f0822026c52e8a690102127c081920506f2464413e84870d32134426b84b1082a005c87f800300d206dc2558175245203648fb9151277a04f428080b7009609cc0e180c7029a00bc7f740b784fa060c001407f84fa000c01792cf193101a60008005011e113c208809b14ba29a4040849f020648141bc84870d32134426484d7082a005c87f9191016e02ec03f87ff09fe146417c813d07020c2418383050c3247dc901922900d21c8413081dd0d420e9462140bb8006532c0f4845e81730674a7d40b7811e113c208809b14ba29a4040849f0206481434c84d1000602dc6cc84ab0096067405a40b78002026c227919114ba000c243869904e6023c2088a690102127c081920506f209f420a801700fe02e406780b705f22fd205ccc0503de2faa05bc00500022ff406c8bfb0cda0dbc05983a50e4205ec1e540b59ff6004c7f7409b889e4644148869b016a020424f844f2322297413e8c990822026c3da85190946324204dc44f2322297413e809a816b2974057c2730005028e025826b098a418204ecbfb182e02145e1409b993e324c3148c9a81330e9c78b83a881230014390817b299a1b0a040c001089e10445b5806d0a22105400b8a332322297413e870080ff113c208919114ba000c619807f187214645e2808504fa2ffa03fc44f186618a461b40518002014403780db23a64d9c28980aa80230634008407d91be433a03bc00100f64f8422286e300eb0c24943406d8002143c5764065a35e427a02ec3f31981015600085c109f501060008077039e034a016c0010aa2026a015c3071271007e0008d99036e0fcc00f8b4301b6000c13e8273180d007e00f801a805315742f394e4803f36640db8697003e0004788802900064d9422a948b1676187c5a24029810609cc13e8b34803f000406d801f000500861488bfa803f0a4413e827317f5006e00d818720d5006e2f385e9209d006600080050662193424883830a8216f451d808f06b1003e000956d0005001e7888000800b02d4000c007001e006432b80050036030c002800114d2015200dc00114d209dc010825c8033003c00d800114d2007c00c83c0803f00140078007003e011401481a3017e1f744eb802b04ee174c0f0402b826a09b4ab081d88053007c022816f001e001c002801b08aa00040d180bf0fba1f6c4eb889f100e00a418683e5051a02740728276805300a43928276805300140d1801b0106000407a8deb0abe552c20182c304ce04b40a987f301021c94226401f800a003c003800114d20e3a007c01f0d2a00a42238441001e0114002800101ea068c2db83e5017e45cc3ee87db13ae201c6f584030586157c1008267060500a600f800f0043179c002872d1c75007e00780450d2a001c00281c7034603f2007c695000a00045348055000f0004534800f000e1a641e04007800e000c00786970d3200660f693a50fba1f5444f885f00fa07b4002800125ca49dc471822709ca05e415440078106001a007c007000201340028a690c8a068c05e87dd0b561a5c02e825d22ea088c13840078d2e006a002c005000e006400780012ae2007c3a38699055251440b5401f8032007c0008a69004203740148e250782136c1e24029803e008406e800109aa171c455957103b629a403383ef061a0a945c98b99169e161437e84db047900862e38001009a11544bc80af2811007e00084d50b8e006c49a804d02b61154a4087ab07b624ac43b4019800255c4534869507820aa434b81c70e3e089c4b0816b16c2000426a893512c2171c131827301f2000c1b2845523425202007c0012ae229a40be81ed0d3209dc00c800f0505001e00280012ae229a400f8029000e09741998021031a0dac932836d0e964ada014c0012ae213542e3808f0d2e00a4026815b08aa520401083db07de)))) (q (q (ReplayFast.packedGroup 6 0xc2c34a83f10032127436e809705ae3af200cc02501821bcc359801902f213549e3402580ce01d4024856903121a5400c84610d3204e407685470a861514047812926b61f743ed89d7100e009420493f3036a0fbc1868143058e0b0c131829902ba01cc0de81f9028e02149d9925d0c560f6c5ca849d1ac901ce1ea812c804b012434c80670d2a006403a80ed0ad606249ad87dd13ae01cca1a80ab08c204e413982c7004a0c3438680a7014101ce0a7944680cf01d4024818901da1a6401085470a861514047812900ce024c186881e80cf062400c8695011e06d4204827300ce1eb43ee87d513ae43cc16383e500963f7c88e901c80cf3eec7fe904d209204fc82740498092008403a854700e6549c03387c680e701cc0248699004202cc7ef809309aa0fbc186857d0cda3052059c07301da012400c802101663f64049824d01dd02ce02483e500e61a5400c807508c21a6409c80210b6a30d462a83ef0eca1d5c3868fdc80e703b434a801900ea151c34c8461027201240ce8021016601cc8e0901c81671a5400c80750a8e03b402480f50042023c09490ab05ae426403d8449015e093402c80ef244e101a039c3e5045616d49b0901a809303b402480ed02e21a5400c807508c21a6409c85470a861514047812900e61d5c3868a25081215f405086ab015609cc062802502061e342ce8cdc80e703bc1f780b3061a1c7c039901082e309340764075811e04a40b8404fa9f201d400180b1009e4d420c2c2730d39060e14c89da830304941f84095824a02520bed3550d36090c1d9408ba30e022a0bdc07f029105e618e830b01060f3a0b9c2a10582206c40e88130f9a469c190416d813a2da43c2878916ce2d9406e82d882b3028c03780cb01a604f40278159018502b6051806f0196034c09e804f02f2094405640ed819604f40764005800a05b20b3c337045209fa0b1c255068a0522073c0e70d1605da0b0c04101aa0c7a0afcb1908c9056e05d882081a7028c03780cb01a50566056828b0005020e041816080b3020c02c414981060a02055c08304f9000e0558002815b02b400140b18162000a09ec455000504860ad8002820b057c001404d809a000a065c0cb0005013e027800280df01bc00141038efe12a2062c77f018903fe0a481ba815f02bc09e409184da0242075c1a30241008e0758022801b003409c40f783162aba000c001028502d605a817a81d31e6c43c40ab80de02aa056c06f0159039605a85a481c702d451d409781823a6204ac33d07e101dea2785011c59008e01180e902650036006817a80db3db4a1d80c6803303fc00c40118c760042028c1b3144a1d1c072869a80630e9c1d282eb052100be03d802f0c0600d2017c07b015e10ca012c1730c250086028800304e600bc0288021011e113c53485c709a2040c711802f0146175c1f5844f09a2171c6788a6900a200840128031020a03dc27b91cd25624e140788075298d00c601780a30bae29a4028800300421784036875b00ee53f47f18063087a00c203bca6900a2000c01085e107ce05f49118fe50d2e3f9a036c02f0146175c1f58cf114d2014400180210bc201b41f3817d2446415c34b905880db014400180951f86418c801869704560f948354057837a03c2017c02f00ae110c07b8105018200842fb80a3011e001c27892430d2a038a02bca69004200bc2fd8051000600e42f0805700da4ca43ee89d700ee1a646f58fe680ef0144001803926521f6c40381a3004217ec2f0814d0eb6552c34c905880db3f843ad905080af00e40318da5087a1f2c3eb88092652015c0ce803080af4a9c7df402f889e0604534846500a2000c01c80210bc200bc0368057233a12c490480390f9a1fb48c384891fc501b6036875b235e4152036d2231fc500be2278a69030201440018039004204140ac800700da051c0a68feb1fe24ca401787dd0962275c8ce8057012e37ac7fc406d800e0604534846500a2000c01c80210bc2422c0368fc320ba418c72693290a6216cc3ec87db27ca132c3e687ed100e50a4043910100120184191406d8042113c08285d5011e0304051815909e2059c02880570bfa10ec95e800509fe01b428092b101e201dc5e08bdb17a62f545ec8bd1037606dc1da878d0d8e0d840b1897a80ef45bc490819100ed06060288003149a1f742d5928b004105f62708a4c800b00143904001863200020bdc2c9000105e6214800082ef0a74000417186f200020b6c3cb000105a6198800082cf00141c540e381c600020acc61d00010036002800c82a700141c8414984b600020a1c005042505060028232827b00143524139800a1c5a099c5bf000101c60388000822b001408a412f800a0b92096c5270001049625e8000822f0d4c0004113800a094a087c21d0001041e09c8000820b551c0004101aa9e000207fc005059903f64f4800081f74fdc00040f9a9aa000207bd3bd000103ce29f800081e3438c00040eda6ce0002073d33f000103969f5800081bb001413040db800a092206ac0d500010366454800081af211400040d3a27a000203cc07900010346002822c819f0abc00040cd800a087a065c0db000101be0378000806b001401a40c781ae0002061c0d3000102ee0e980008173075c00040b78196000205ac491000102be24680008147121c000407b80f6) (q (ReplayFast.packedGroup 6 0x28c3bf801700c61d841cf8025004e008c2e086dd0a2a1484091401780221dfc00d851b00b60036051800c800301443bf83db002e0004035801b81461dfc006816480031dfc0288001002f0e341f740018efe0f6c02880a300020e6c00d81648003028c0008075001e028c3bf815b005a00ac8c581648023003c00c805101461dfc0088083006200ec0118059020e147c28c805b0dae0ca4134866d0f66049c00b813280d7003ca0940598032028c00180110efe020c03f403b801e0064028877f0b82016c1d5832904d22fe427f850d024500c63bf80a30022020c00c800300a200c42e0803b075601ac02c809100da143405c80e480db0164379808f0042028c93f80d50ef20a4409582eb00a60202018c0a300550046051877f002200ac00886f50032014404780a30efe170401d806b006250d40928923071a49fc08f852b0b42030a018c0190efe004401d806b01f61704028806301464384018806d0b4214ac088852280db045c20e80c680d70a4c02840638146018c039808c8023003c00c805101461dfc00881e50dba170419482690cda008c04d8127004b014c14840118032000c04780a30efe192c0b281251246004404a927f004a1a72001c13d000501360c08095067e02c200cc01901461dfc015804d00d6028c3bf81650302025419f869d04e6019e09e80b0804b0214012404d80d6028c3bf86f301060264033809d00b6013428f851b00da0404037807f80b20242036c00f014606dc020808f063e01fc04880b080cf003c04c86f30032023c051877f1b32024c036806702c1024e05180990efe020c379806b011e016c28f851b01260564058807f04f5024e00780a300a2024c6cc8041031202643bf80830de601ac04780a100fe059c079831f074a0f2406340a18efe028c041806b00b6146c28f80908133003c3bf80a301060064035809300420d141a3833b0132062459e83a5137e016c28d80b1087e09cc5ae4099801e0cec18283070efe028c041801900d601440498099036e027402d851b01421a5433380d1056605d406340a1801e0d141a380b10efe028c041827302d902763bf80a3003200aa04cc77f074a26fc02640838682060200cc00f00d60144051877f0b82006406b8d9901322d040c083410d9901ae007805101261dfc1ca839f00d6170406b8d9916722d043c5879316962d1c01d80e880d7003c05180dd0efe0144049839500c619b416c806b073e023c36e86c1010605641484083801e028c6cc80410936037433687590d56026c16c86ad128a027406a80e70c2e330427c8082813b19b434d4083810614a2049c0510efe023400780930efe0fbc0518867037600ac04cc5c10da1024e007877f07de219c0dd804c8107041c1a1808281230f9404e408d801e261203ac00f0efe0262039c00f07360e7c07e808f0dea00ec38980b50eb203543ba86e10dbe0c7c148812306861302035c00f0d4e1ac43ac406787a6033c0634063935e186c063405b80b62e645cb87831725016e02d8bbd0f222eca02dc7850f162ec2026cb4b16721e145a4400382420134001405980fe023c379834502f6056413d405180b22e0c02d8b710f0a1e2c3c48b8116f22dfc8de851f0936014202dc0591706028c3bf8181012a0cfc1a0805116fe1e1c24d8b7880b3028c3bf800d801a00aa028cb2d16ae2dcc04280b0801b028c0068775025e1a3c2cf80c68077028c00dc6950019006600780fe80230c2c394400f80ea0f94035801b041e016401d801900a2003c1398021007229348b98b610fb20f641f187cd0fda016c0088fd9202e39d473c814d01ee323404386d528cd0046007803900421a5c0318fad00223f72031c14d238205cc80d405b8042003c4458fc9029a1a5c0b9907680a3006402c8021001e01ac7ef804b2446470484f901d00ce23b200cc0590036171c0478021001e01ac00c957100b63a24025901d04e645cc911818d0a76070450e830d213e10dc028405b8e8e014cab8800f04e6008401c922316c203bc837900900f605dc9d086970c06037c01a4059800e0084007806b00b2488c84f40598a82171c071800702d2023c010800f0b92170c01ed223078d00ee010806b0032032200dc02100d600640648021001e006403580ab012601cc00d8961007a05a431c8273149a1f743ec85ab0f9a1fb401d931d1f7500ee007814d033a021c0048153096200ca00dc019001e01ac01080ab012601cc00d809101ea01640a6803b04e629343ec87cd010e002c02d8749209d016e007803b029a09cc52687d90f9a021c031805b0016023421b80f50042222c34b80af0ded0246010806b003242c4854888b23824062039c3f3052e05ac048903a8037008403580190cee003c055801900420fcc03582730b8e01cc00d904f199600e4526917303ee23ea039c021001e222c3a3803d1f5a3eec3b38fd880d701ac00c807301420294a7e888b108d029600c95710149028600c819d031a3fe4ab8903680e701cc0bb860908924d6c3ee87bf0b8e003c139843f057618dc84481470df6464a039c06b00e6003c01f935b0fb21f346d2800f0032029c7f1407380d601cc00c874702d6024e1ee8075a2e6003a039c00f0032488c862406ba5c6003a033c01900d605da024c6d52511009604a8273165500662e380ed0d32009437a86f3062e) (ReplayFast.packedGroup 6 0x2c010801326521f643e680171b4a427a00bc0010012000c01c93290fb21f34008800b0026005c6d29058802f00241e6800280270004003804b0006008400b80192162004c34a90b28033000400180070096005c0d1801920d61a54009906c803311bc00140178002003c0018021214e181c8304015801e000485d85b3056212c4276833520490046007800100160024001827300420f641f18039149a488c4ed87dd0faa1f643ed82990b56217c3e6884b224650a487490a71d0e3a0c84f81a300e2001c07884e5009606f42d98531056203ac0ab920b0056163c3678459003a1dac32d88c71192178c44187f104960052005c00b053200244ed80028017003c00480030d2e1a6400580210022005c0038019019200fc8cc87cb0f921f5c429932900f9006623f803c802f09cc00b8019026a42aa00cc03f23320efc3e54017801e428423f90c88023002400186970d32002c0108273026a00e400b9329034600443ec82bb037a1f3407891872139005e00790a508fe433a008c5b311cd002e00881eb03e207dc0048003029605440a385cd01ea023c01080a307ae0f741ec8023093a00641e7802d0292005c055800b02c601e4122824f025a083c02987ab0f4600d4a2c857f005e00c4019882305ba355467681310c3e3562019c001118a24bc16586a30eda3572018c0011b1e36346ad94412a7250aa017c6ed0dde363a016c3d7001217340a381f703e207ac00880030046006424e8911005a329c0428d36805b12741ec83dd03d607dc0048003029605440a386970b9a03d41eb82bd122632f465880b7005a14b4667810b023200bc3118115199900b600082cb0f561e8c6688cd328821bb441188c5125e0a8c99e4023970a05ec49240198006127400c852d00460bac055883b07322442011ce7d097e008c41d8911044a042401a80b7122631ea011ce7d029231bc09b822100f2036c60d4019823a043408d891102260522008c1f7028e1a642e6800907ae1c0c008834905ce0ba414b883a80231c0c19b800b8012000c05581eb03e207dc0a385cd01ea004424e852d0032002c6288c8b021602dc0668d1c803307ac0f881f7190230ac05b810b019a33b2008cbaf1716002e000851d041e02aa001c0cb00050026007801904e6008c1ec83dd07c6008459e80110072002c01693290fb21f343f68da5006e3f54736814d0d32021c004909a805b003c91190968017003c00c803904e6008c1ec83dd07c6008459e8011005a3f5c7378e73029a1a648e390a30fb21f343f680870013002c004805f0e920b8c0248032805b008c008802d00421a64064402d801e008400c8023167a00e499487d90fda00dc3ed8807005a276c018829900ad00de83c8e0e806300847098007283216cc73c402d804600644ed829901e206f4139803926521f643e680210022482c00e8087029a1a5c7ee401d80724ca43ec87cd0fba20542d583d907ba002c0048061276a007441c9157287a4d7a015c72b0a69008e0078019087e09cc0088b190056057c01182bb26b6422496a817f028e1f742588fe30b9a1efc0bb84490c120fd4296402b8d320042011c00f087e2c640af80a71fd5006600886990002008c00c80cb0022173434b80270056143428c87ab0f460a445bc8b7717062dd41068b808057034c05180cb027a00440378101018600642e6804f0082023c0118697004e04145c4935100420172013c00f019604f4069802100ce4d441a2817d0a5a05dc01b40238022006e007808f0042173409e81590d4e1acc2718088803300440078001019601bc07c86990042007c34b80ac8023000400c83d907ba0f8c022801b0096008c9b687d90f9a004401380010096001c6d28fe6802301bc06580f90021009e000936d0fb21fb43e681a3008a41e425c9259029a545402380330856002407086d3010e0b7c1328823125e001c74b4023801e000404780211fde3a9c00390bb2a2a01bc06580a902b203e48698695003d006e00780010032006c01190d1001e00049578fee8047000444d936d1ff21f742d5912b000219047fc401b80020064022865702de008c44d936d0b6614c41588e270faa1f6c1e184b722461a5400d8ffb0e16190c09d88b902a9008e000800f0032008c29780270d2a434a013c00f07ee02a423d923c80470004007810f21a6482c054401b80020fdc715896f1ff5006600080190036008c025401b800200847ef80190196001c0324019801e000400c81b70036012c02a854d0176170406c401b801e00040518021214e3f7c8eb87dd13ae16cc00d806f01a6030c14c81bd11ce00960a3806704c60b0200cc00f000200847ef90a723ae1f54879801900961704003909f004a003c00090a7033e2d0406b81ef23e64072012d1af0195006600080211fbe0064011c0cb0037003c0008021214e3f7c8eb87db100e16cca0c81bd0faa004c859869521621904560909f030603c200cc00f0002008485391d70faa067c46a8b3706ee42cc34a800f000200848538e89011e42c41488641013e0562000c0011436032a00bc313060a0522008c0a300de0404061813d01a64edc027400da4860502000c051000219b400b877f001a006400180510146025404181e503090006007801900060144051877f000202549f780830efe00340c24001801e0004008801900a2))) (q (ReplayFast.packedGroup 4 0xa440024017800e04f400b4019800e000a00bc037000e008c00c81470162098c0169133002d008e00380330045006601d8017034646240094017a74a002e00380170032003c0054019807600b401b80070032010c05f87dd0fb6275c4038025002500660d18018807706f4004402d853200e2010c021006e00b2004c021006e002201cc00701a500de00380ca8043001c037401f81460132007c08f02b100060008021001e007a01ac0a3008100ce00780a88063023c5c440298042003c014402f801e008459e402d81460402002c00516e100ae01083f28047000400790d2803b003c0008ea6803300840078001214d005e00080211d1100560008e28802700140fc4011800a0b0a006c001012d002e0108001209d002605180c2800f45cc002c00f000200241eb800300160c34008801300a60bac00a807b018201c400384f100ee012c01c800521a201a44ac90370b6612c40a24005801e023c05180050ea60032002c2eb000a54ca00ac00900160c340098011000600e400b93290fb21f346d28001000600e499487db100e1f643e687d521e60bac02990c5002a012c34a808a802f003c0008009000600e4008800b21a242ec34a949521a5004e000800f0022002c00480030042004c00b90a72176444c83040178002002400180390022) (q (ReplayFast.packedGroup 3 0x2400086270005001e00680bd0fba275c003400580160014014400d803200ba004c009001a340a001c0030012326a000c0010012348a007c03b001e004a008c00500160a42003c02d0021000e001800526a200e2000c0030042000401880388007000c0038104801f051c0014009800a002c0154003800a001c0058003001e002400c8026800b0064003801b0009003e34b8004801b001c09e40098b9a0012000c001006e00d2001c00101760022000c0370042001c01c80090016001409e800300360004027400b8d320016003800b00320014007800d003a145c00a4005806e001c09e801f000a1a5400b4005806e) (ReplayFast.packedGroup 0 0xe0004002936d0346462400740018022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36264 : (runProg 6 (evenMask 217) (s36264,get4 s36264 0) p36264).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1.H2 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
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
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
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
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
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
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 49] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 12] [58] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [58] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6107 := (m.poolC false [6, 12] [58] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6163 := (m.poolC false [6, 54] [58] 0 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [58] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 46] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 54] [58] 0 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6231 := (m.poolC false [9, 63] [58] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 46] [58] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6565 := (m.poolC false [33, 63] [24] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [58] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6683 := (m.poolC false [46, 54] [58] 0 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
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
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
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
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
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
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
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
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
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
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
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
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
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
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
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
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h16 h21 h24 h38 h52 h70 h80 h85 h102 h104 h108 h120
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u22 := (R u24 (R u21 (R u6 Z1098 6) 21) 24)
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have good : Claims4 f s36264 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3469,Z7315,(R u1 Z3 1)⟩,⟨(R u16 (R Z803 u8 8) 16),(R Z4346 u22 22),(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5078,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2589 u116 116),Z6162,(R Z2589 u116 116),(R Z2589 u116 116)⟩⟩,⟨⟨Z139,Z3754,Z7704,Z139⟩,⟨(R (R Z1040 u88 88) u116 116),Z4528,(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨(R u104 (R u101 Z1985 101) 104),Z5240,(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨Z2832,Z6562,Z2832,Z2832⟩⟩,⟨⟨Z481,(R Z4026 u8 8),Z481,Z481⟩,⟨(R u27 Z1377 27),Z4674,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2253 108),(R Z5465 u22 22),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u108 Z3094 108),Z6800,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z666,Z4188,Z666,Z666⟩,⟨Z1530,(R (R Z4811 u8 8) u22 22),Z1530,Z1530⟩,⟨Z2388,Z5780,Z2388,Z2388⟩,⟨Z3265,Z7131,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3551,Z7367,(R u65 Z24 65)⟩,⟨Z911,Z4398,Z911,Z911⟩,⟨Z1787,(R Z5100 u22 22),Z1787,Z1787⟩,⟨(R u52 Z2651 52),Z6226,(R u52 Z2651 52),(R u52 Z2651 52)⟩⟩,⟨⟨Z184,Z3833,Z7754,Z184⟩,⟨(R u24 (R u21 Z1152 21) 24),Z4564,(R u24 (R u21 Z1152 21) 24),(R u24 (R u21 Z1152 21) 24)⟩,⟨(R u104 (R Z2059 u102 102) 104),(R Z5325 u22 22),(R u104 (R Z2059 u102 102) 104),(R u104 (R Z2059 u102 102) 104)⟩,⟨(R u57 Z2924 57),Z6664,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z507,Z4070,Z507,Z507⟩,⟨Z1394,Z4726,Z1394,Z1394⟩,⟨(R u108 Z2269 108),(R Z5493 u22 22),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 Z3149 121),Z6846,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u16 (R u6 Z685 6) 16),Z4228,(R u16 (R u6 Z685 6) 16),(R u16 (R u6 Z685 6) 16)⟩,⟨Z1547,(R Z4866 u8 8),Z1547,Z1547⟩,⟨Z2427,Z5961,Z2427,Z2427⟩,⟨Z3294,Z7166,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3604,Z7519,(R u6 (R u1 Z40 1) 6)⟩,⟨Z934,Z4442,Z934,Z934⟩,⟨(R (R Z1840 u40 40) u44 44),Z5151,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6357,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨Z300,Z3879,Z7790,Z300⟩,⟨(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56),Z4598,(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56)⟩,⟨(R Z2140 u44 44),Z5377,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u121 Z2944 121),Z6732,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4114,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1427 91),(R Z4761 u8 8),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u101 Z2304 101),Z5550,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3192,Z6883,Z3192,Z3192⟩⟩,⟨⟨(R u16 Z728 16),Z4270,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R u91 Z1580 91),Z4905,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u108 (R u104 Z2466 104) 108),Z6009,(R u108 (R u104 Z2466 104) 108),(R u108 (R u104 Z2466 104) 108)⟩,⟨Z3331,Z7210,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3665,Z7556,(R u1 Z91 1)⟩,⟨Z985,Z4480,Z985,Z985⟩,⟨(R u101 Z1895 101),(R Z5193 u22 22),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R (R (R Z2779 u22 22) u38 38) u56 56),Z6524,(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z2779 u22 22) u38 38) u56 56)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z3990 u8 8) u22 22),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1330,Z4638,Z1330,Z1330⟩,⟨Z2162,(R Z5421 u22 22),Z2162,Z2162⟩,⟨(R u121 Z2978 121),Z6759,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z612 u80 80),Z4148,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1500,(R Z4793 u8 8),Z1500,Z1500⟩,⟨(R Z2351 u38 38),Z5710,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3210,Z7066,Z3210,Z3210⟩⟩,⟨⟨(R Z775 u80 80),Z4308,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u16 Z1622 16),Z4973,(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨Z2541,Z6104,Z2541,Z2541⟩,⟨Z3382,Z7259,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3489,Z7343,(R u1 Z9 1)⟩,⟨(R u65 Z859 65),(R Z4358 u22 22),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1728,Z5083,Z1728,Z1728⟩,⟨Z2594,Z6172,Z2594,Z2594⟩⟩,⟨⟨(R Z163 u8 8),Z3763,Z7722,(R Z163 u8 8)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),Z4536,(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R u101 Z1995 101),Z5276,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u120 Z2837 120),Z6568,(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨Z491,(R Z4038 u8 8),Z491,Z491⟩,⟨(R u91 Z1381 91),Z4686,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2257 108),(R Z5471 u22 22),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u57 Z3106 57),Z6805,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z671,Z4202,Z671,Z671⟩,⟨Z1535,(R Z4825 u8 8),Z1535,Z1535⟩,⟨Z2401,Z5814,Z2401,Z2401⟩,⟨Z3271,Z7136,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3569,Z7385,(R u65 Z28 65)⟩,⟨Z920,Z4410,Z920,Z920⟩,⟨Z1799,Z5116,Z1799,Z1799⟩,⟨(R u52 Z2661 52),Z6232,(R u52 Z2661 52),(R u52 Z2661 52)⟩⟩,⟨⟨Z188,Z3854,Z7760,Z188⟩,⟨(R u24 Z1158 24),Z4572,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u121 Z2100 121),Z5334,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2931 121),Z6678,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z511,Z4084,Z511,Z511⟩,⟨(R u27 Z1398 27),(R Z4733 u8 8),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2273 108),(R Z5507 u22 22),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3161,Z6853,Z3161,Z3161⟩⟩,⟨⟨(R u6 Z689 6),Z4236,(R u6 Z689 6),(R u6 Z689 6)⟩,⟨Z1551,(R Z4876 u8 8),Z1551,Z1551⟩,⟨Z2432,Z5966,Z2432,Z2432⟩,⟨Z3300,Z7174,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3633,Z7526,(R u1 Z44 1)⟩,⟨(R u27 Z945 27),Z4450,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u108 (R u104 Z1849 104) 108),Z5156,(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨(R u37 (R u21 Z2719 21) 37),Z6381,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3883,Z7834,(R (R Z324 u5 5) u8 8)⟩,⟨Z1254,Z4610,Z1254,Z1254⟩,⟨(R u108 Z2145 108),Z5388,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u57 Z2949 57),Z6739,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u16 Z566 16),Z4122,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1446,(R Z4766 u8 8),Z1446,Z1446⟩,⟨(R u101 Z2313 101),Z5574,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3196,Z7043,Z3196,Z3196⟩⟩,⟨⟨(R u16 Z733 16),Z4278,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R u91 Z1590 91),Z4914,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u108 Z2473 108),Z6018,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3351,Z7238,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3710,Z7564,(R u1 Z101 1)⟩,⟨(R u52 Z999 52),Z4490,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u101 Z1899 101),Z5202,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u120 Z2790 120),Z6532,(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4000 u8 8),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1347,Z4646,Z1347,Z1347⟩,⟨(R Z2193 u44 44),(R Z5431 u22 22),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2982 121),Z6765,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z640 u5 5),Z4156,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1506,(R Z4798 u8 8),Z1506,Z1506⟩,⟨Z2362,Z5732,Z2362,Z2362⟩,⟨Z3232,Z7089,Z3232,Z3232⟩⟩,⟨⟨(R u16 Z781 16),(R Z4318 u22 22),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5044,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u52 Z2554 52),Z6114,(R u52 Z2554 52),(R u52 Z2554 52)⟩,⟨Z3388,Z7278,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3517,Z7351,(R u1 Z16 1)⟩,⟨Z898,(R Z4366 u22 22),Z898,Z898⟩,⟨(R Z1759 u102 102),(R Z5089 u22 22),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2639,Z6194,Z2639,Z2639⟩⟩,⟨⟨Z172,Z3813,Z7730,Z172⟩,⟨(R (R (R Z1144 u70 70) u85 85) u88 88),Z4548,(R (R (R Z1144 u70 70) u85 85) u88 88),(R (R (R Z1144 u70 70) u85 85) u88 88)⟩,⟨(R u101 Z1999 101),(R Z5316 u22 22),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2858,Z6594,Z2858,Z2858⟩⟩,⟨⟨Z498,(R Z4046 u8 8),Z498,Z498⟩,⟨(R u91 Z1385 91),Z4698,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2261 108),(R Z5478 u22 22),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u57 Z3123 57),Z6834,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R u16 Z675 16),Z4212,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨Z1539,(R Z4849 u8 8),Z1539,Z1539⟩,⟨Z2406,Z5850,Z2406,Z2406⟩,⟨Z3280,Z7143,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3575,Z7390,(R u65 Z32 65)⟩,⟨Z925,Z4424,Z925,Z925⟩,⟨Z1813,Z5136,Z1813,Z1813⟩,⟨(R (R u52 Z2668 52) u56 56),Z6257,(R (R u52 Z2668 52) u56 56),(R (R u52 Z2668 52) u56 56)⟩⟩,⟨⟨Z192,Z3861,Z7767,Z192⟩,⟨(R (R Z1195 u85 85) u88 88),Z4584,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨Z2117,Z5345,Z2117,Z2117⟩,⟨(R u121 Z2935 121),Z6686,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4094,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1403 27),(R Z4748 u8 8),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u37 Z2278 37),Z5532,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3174,Z6871,Z3174,Z3174⟩⟩,⟨⟨Z707,Z4250,Z707,Z707⟩,⟨(R u27 Z1559 27),(R Z4887 u8 8),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2438,Z5985,Z2438,Z2438⟩,⟨(R u120 Z3305 120),Z7182,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3641,Z7533,(R u65 Z65 65)⟩,⟨(R u91 Z967 91),Z4462,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u104 Z1857 104),Z5175,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u101 Z2738 101),Z6394,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z343,(R Z3976 u8 8),Z7841,Z343⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4618,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2154 108),Z5401,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u57 Z2953 57),Z6746,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u16 Z582 16),(R Z4130 u22 22),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u21 Z1467 21),(R Z4776 u8 8),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R u101 Z2322 101),Z5579,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3201,Z7050,Z3201,Z3201⟩⟩,⟨⟨Z764,Z4288,Z764,Z764⟩,⟨(R u91 Z1597 91),Z4938,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u57 Z2490 57),Z6022,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3357,Z7246,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3719,Z7691,(R u65 Z116 65)⟩,⟨(R u52 (R u24 Z1007 24) 52),Z4504,(R u52 (R u24 Z1007 24) 52),(R u52 (R u24 Z1007 24) 52)⟩,⟨(R (R u101 Z1904 101) u102 102),(R Z5216 u22 22),(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,⟨(R Z2804 u102 102),Z6546,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4010 u8 8),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1353,Z4654,Z1353,Z1353⟩,⟨(R u108 Z2198 108),(R Z5443 u22 22),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6773,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z645,Z4168,Z645,Z645⟩,⟨Z1513,(R (R Z4802 u8 8) u22 22),Z1513,Z1513⟩,⟨Z2371,Z5759,Z2371,Z2371⟩,⟨Z3245,Z7094,Z3245,Z3245⟩⟩,⟨⟨(R u16 Z789 16),(R Z4326 u22 22),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5065,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2573,Z6134,Z2573,Z2573⟩,⟨Z3425,Z7284,Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3545,Z7359,(R u65 Z20 65)⟩,⟨Z907,Z4388,Z907,Z907⟩,⟨(R Z1763 u102 102),(R Z5093 u22 22),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2645 u116 116),Z6212,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨Z177,Z3820,Z7736,Z177⟩,⟨Z1148,Z4556,Z1148,Z1148⟩,⟨(R u120 (R u104 Z2047 104) 120),(R Z5320 u22 22),(R u120 (R u104 Z2047 104) 120),(R u120 (R u104 Z2047 104) 120)⟩,⟨(R u120 (R u104 Z2899 104) 120),Z6600,(R u120 (R u104 Z2899 104) 120),(R u120 (R u104 Z2899 104) 120)⟩⟩,⟨⟨Z503,Z4054,Z503,Z503⟩,⟨(R u91 Z1390 91),Z4706,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2265 108),(R Z5485 u22 22),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z3138 121),Z6839,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u6 Z680 6),Z4220,(R u6 Z680 6),(R u6 Z680 6)⟩,⟨Z1543,(R Z4858 u8 8),Z1543,Z1543⟩,⟨Z2418,Z5910,Z2418,Z2418⟩,⟨(R Z3290 u56 56),Z7161,(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3591,Z7397,(R u6 (R u1 Z36 1) 6)⟩,⟨Z930,Z4432,Z930,Z930⟩,⟨(R u52 Z1821 52),Z5145,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z2700,Z6286,Z2700,Z2700⟩⟩,⟨⟨(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38),Z3873,Z7785,(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38)⟩,⟨(R Z1199 u88 88),Z4590,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2135,Z5371,Z2135,Z2135⟩,⟨(R u121 Z2940 121),Z6706,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4102,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1423 91),(R Z4757 u8 8),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u37 Z2290 37),Z5545,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3182,Z6876,Z3182,Z3182⟩⟩,⟨⟨(R (R Z721 u70 70) u80 80),Z4258,(R (R Z721 u70 70) u80 80),(R (R Z721 u70 70) u80 80)⟩,⟨(R u27 Z1566 27),(R Z4901 u8 8),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R (R Z2456 u40 40) u44 44),Z5996,(R (R Z2456 u40 40) u44 44),(R (R Z2456 u40 40) u44 44)⟩,⟨Z3313,Z7204,Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3649,Z7538,(R Z87 u70 70)⟩,⟨(R u91 Z977 91),Z4470,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1880 37),Z5184,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R (R Z2774 u38 38) u56 56),Z6514,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨Z352,(R Z3982 u8 8),Z7848,Z352⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4626,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2158 108),Z5409,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u121 Z2974 121),Z6753,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z605,Z4140,Z605,Z605⟩,⟨(R Z1495 u85 85),(R Z4785 u8 8),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2341,Z5632,Z2341,Z2341⟩,⟨Z3205,Z7058,Z3205,Z3205⟩⟩,⟨⟨(R Z771 u80 80),Z4296,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u24 (R u16 Z1614 16) 24),Z4949,(R u24 (R u16 Z1614 16) 24),(R u24 (R u16 Z1614 16) 24)⟩,⟨(R u121 Z2523 121),Z6027,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3375,Z7252,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3747,Z7696,(R u65 Z126 65)⟩,⟨(R Z1036 u88 88),Z4518,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u37 Z1971 37),Z5225,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R Z2828 u56 56),Z6551,(R Z2828 u56 56),(R Z2828 u56 56)⟩⟩,⟨⟨Z472,(R Z4020 u8 8),Z472,Z472⟩,⟨Z1357,Z4666,Z1357,Z1357⟩,⟨Z2222,(R Z5453 u22 22),Z2222,Z2222⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6778,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z657,Z4180,Z657,Z657⟩,⟨(R Z1524 u22 22),(R (R Z4806 u8 8) u22 22),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R Z2379 u102 102),Z5773,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3259,Z7125,Z3259,Z3259⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),(R Z4334 u22 22),(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5072,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2585,Z6157,Z2585,Z2585⟩,⟨Z3443,Z7291,Z3443,Z3443⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3470,Z7317,(R u1 Z5 1)⟩,⟨Z830,(R Z4348 u22 22),Z830,Z830⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5079,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2590 u116 116),Z6163,(R Z2590 u116 116),(R Z2590 u116 116)⟩⟩,⟨⟨Z141,Z3756,Z7718,Z141⟩,⟨(R (R Z1041 u88 88) u116 116),Z4530,(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,⟨(R u104 (R u101 Z1986 101) 104),Z5241,(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨(R u120 Z2833 120),Z6565,(R u120 Z2833 120),(R u120 Z2833 120)⟩⟩,⟨⟨Z484,(R Z4028 u8 8),Z484,Z484⟩,⟨(R u91 Z1378 91),Z4676,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2254 108),(R Z5467 u22 22),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u108 Z3097 108),Z6801,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z668,Z4190,Z668,Z668⟩,⟨Z1531,(R (R Z4812 u8 8) u22 22),Z1531,Z1531⟩,⟨Z2389,Z5782,Z2389,Z2389⟩,⟨Z3267,Z7132,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3563,Z7368,(R u65 Z25 65)⟩,⟨Z913,Z4400,Z913,Z913⟩,⟨Z1788,(R Z5101 u22 22),Z1788,Z1788⟩,⟨(R u52 Z2655 52),Z6227,(R u52 Z2655 52),(R u52 Z2655 52)⟩⟩,⟨⟨Z185,Z3835,Z7756,Z185⟩,⟨(R u24 Z1155 24),Z4566,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u57 Z2067 57),(R Z5326 u22 22),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2925 57),Z6665,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z508,Z4078,Z508,Z508⟩,⟨(R u27 Z1395 27),Z4728,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2270 108),(R Z5494 u22 22),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u121 Z3150 121),Z6847,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u16 (R u6 Z686 6) 16),Z4230,(R u16 (R u6 Z686 6) 16),(R u16 (R u6 Z686 6) 16)⟩,⟨Z1548,(R Z4867 u8 8),Z1548,Z1548⟩,⟨Z2429,Z5962,Z2429,Z2429⟩,⟨(R u120 Z3295 120),Z7170,(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3613,Z7521,(R u6 (R u1 Z41 1) 6)⟩,⟨Z935,Z4444,Z935,Z935⟩,⟨(R u104 Z1845 104),Z5152,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u37 Z2712 37),Z6362,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3880,Z7794,(R (R Z321 u5 5) u8 8)⟩,⟨(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56),Z4600,(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56)⟩,⟨(R Z2141 u44 44),Z5379,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u121 Z2945 121),Z6734,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4116,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1428 91),(R Z4762 u8 8),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u101 Z2307 101),Z5566,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3193,Z7037,Z3193,Z3193⟩⟩,⟨⟨(R u16 Z729 16),Z4272,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u91 Z1584 91),(R Z4906 u22 22),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u108 Z2467 108),Z6010,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3337,Z7212,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3666,Z7558,(R u1 Z92 1)⟩,⟨Z989,Z4482,Z989,Z989⟩,⟨(R u101 Z1896 101),Z5194,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u120 Z2780 120),Z6525,(R u120 Z2780 120),(R u120 Z2780 120)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z3992 u8 8) u22 22),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1331,Z4640,Z1331,Z1331⟩,⟨Z2168,(R Z5424 u22 22),Z2168,Z2168⟩,⟨(R u121 Z2979 121),Z6761,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z618,Z4150,Z618,Z618⟩,⟨Z1501,(R Z4794 u8 8),Z1501,Z1501⟩,⟨(R Z2353 u38 38),Z5712,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3211,Z7067,Z3211,Z3211⟩⟩,⟨⟨Z776,Z4310,Z776,Z776⟩,⟨(R u24 (R u16 Z1623 16) 24),Z5005,(R u24 (R u16 Z1623 16) 24),(R u24 (R u16 Z1623 16) 24)⟩,⟨(R u52 Z2542 52),Z6105,(R u52 Z2542 52),(R u52 Z2542 52)⟩,⟨Z3384,Z7262,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3491,Z7347,(R u1 Z10 1)⟩,⟨(R u65 Z866 65),(R Z4360 u22 22),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1734 u38 38),Z5085,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u52 Z2600 52),Z6177,(R u52 Z2600 52),(R u52 Z2600 52)⟩⟩,⟨⟨(R Z164 u8 8),Z3799,Z7724,(R Z164 u8 8)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),Z4542,(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨(R u101 Z1996 101),Z5295,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u120 Z2839 120),Z6577,(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨Z492,(R Z4040 u8 8),Z492,Z492⟩,⟨(R u91 Z1382 91),Z4688,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2258 108),(R Z5472 u22 22),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u57 Z3110 57),Z6829,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u16 Z672 16),Z4204,(R u16 Z672 16),(R u16 Z672 16)⟩,⟨Z1536,(R Z4831 u8 8),Z1536,Z1536⟩,⟨Z2403,Z5842,Z2403,Z2403⟩,⟨Z3274,Z7139,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3570,Z7386,(R u65 Z29 65)⟩,⟨Z921,Z4412,Z921,Z921⟩,⟨Z1800,Z5120,Z1800,Z1800⟩,⟨(R u52 Z2662 52),Z6237,(R u52 Z2662 52),(R u52 Z2662 52)⟩⟩,⟨⟨Z189,Z3858,Z7761,Z189⟩,⟨(R u21 Z1164 21),Z4578,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u121 Z2106 121),Z5335,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2932 121),Z6680,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z512,Z4086,Z512,Z512⟩,⟨(R u27 Z1399 27),(R Z4735 u8 8),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2274 108),Z5511,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3166,Z6854,Z3166,Z3166⟩⟩,⟨⟨(R u6 Z691 6),Z4242,(R u6 Z691 6),(R u6 Z691 6)⟩,⟨Z1552,(R Z4882 u8 8),Z1552,Z1552⟩,⟨Z2433,Z5967,Z2433,Z2433⟩,⟨(R u120 Z3301 120),Z7177,(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3635,Z7528,(R u1 Z45 1)⟩,⟨(R u27 Z947 27),Z4452,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R u104 Z1851 104),Z5165,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u101 Z2729 101),Z6390,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z331,Z3885,Z7835,Z331⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4612,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2147 108),Z5397,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u57 Z2950 57),Z6742,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u16 Z570 16),Z4124,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1447,(R Z4767 u8 8),Z1447,Z1447⟩,⟨(R u101 Z2316 101),Z5575,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3197,Z7044,Z3197,Z3197⟩⟩,⟨⟨(R u16 Z734 16),Z4280,(R u16 Z734 16),(R u16 Z734 16)⟩,⟨(R u91 Z1591 91),Z4918,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u104 Z2475 104),Z6019,(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3352,Z7242,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3713,Z7565,(R u1 Z103 1)⟩,⟨(R u24 Z1001 24),Z4492,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u101 Z1901 101),(R Z5213 u22 22),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u120 Z2792 120),Z6534,(R u120 Z2792 120),(R u120 Z2792 120)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4004 u8 8),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1350,Z4648,Z1350,Z1350⟩,⟨(R Z2194 u44 44),(R Z5432 u22 22),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6768,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z642 u5 5),Z4162,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1507,(R (R Z4799 u8 8) u22 22),Z1507,Z1507⟩,⟨Z2365,Z5736,Z2365,Z2365⟩,⟨Z3233,Z7090,Z3233,Z3233⟩⟩,⟨⟨(R u16 Z783 16),(R Z4320 u22 22),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R Z1654 u88 88),Z5057,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u52 Z2555 52),Z6125,(R u52 Z2555 52),(R u52 Z2555 52)⟩,⟨Z3390,Z7280,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3519,Z7352,(R u1 Z17 1)⟩,⟨(R Z904 u22 22),Z4378,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R Z1760 u102 102),(R Z5090 u22 22),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R Z2641 u116 116),Z6195,(R Z2641 u116 116),(R Z2641 u116 116)⟩⟩,⟨⟨Z173,Z3816,Z7731,Z173⟩,⟨(R (R (R Z1145 u70 70) u85 85) u88 88),Z4550,(R (R (R Z1145 u70 70) u85 85) u88 88),(R (R (R Z1145 u70 70) u85 85) u88 88)⟩,⟨(R u101 Z2000 101),(R Z5317 u22 22),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u120 Z2887 120),Z6596,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z499,(R Z4048 u8 8),Z499,Z499⟩,⟨(R u91 Z1387 91),Z4700,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2262 108),(R Z5479 u22 22),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z3132 121),Z6836,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u6 Z676 6),Z4214,(R u6 Z676 6),(R u6 Z676 6)⟩,⟨Z1540,(R Z4852 u8 8),Z1540,Z1540⟩,⟨Z2411,Z5854,Z2411,Z2411⟩,⟨Z3283,Z7144,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3578,Z7391,(R u65 Z33 65)⟩,⟨Z926,Z4426,Z926,Z926⟩,⟨Z1814,Z5138,Z1814,Z1814⟩,⟨(R (R u52 Z2669 52) u56 56),Z6269,(R (R u52 Z2669 52) u56 56),(R (R u52 Z2669 52) u56 56)⟩⟩,⟨⟨Z193,Z3864,Z7768,Z193⟩,⟨(R (R Z1196 u85 85) u88 88),Z4586,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨Z2122,Z5363,Z2122,Z2122⟩,⟨(R u121 Z2937 121),Z6688,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z534,Z4096,Z534,Z534⟩,⟨(R u27 Z1404 27),(R Z4751 u8 8),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u37 Z2281 37),Z5536,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3178,Z6872,Z3178,Z3178⟩⟩,⟨⟨Z716,Z4252,Z716,Z716⟩,⟨(R u27 Z1560 27),(R Z4888 u8 8),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u16 Z2439 16),Z5990,(R u16 Z2439 16),(R u16 Z2439 16)⟩,⟨(R u120 Z3307 120),Z7183,(R u120 Z3307 120),(R u120 Z3307 120)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3642,Z7534,(R u65 Z69 65)⟩,⟨(R u91 Z970 91),Z4464,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u108 Z1859 108),Z5176,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u101 Z2740 101),Z6497,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z348,(R Z3978 u8 8),Z7842,Z348⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4620,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2155 108),Z5402,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u57 Z2955 57),Z6747,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4132 u22 22),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1470,(R Z4777 u8 8),Z1470,Z1470⟩,⟨Z2325,Z5580,Z2325,Z2325⟩,⟨Z3202,Z7051,Z3202,Z3202⟩⟩,⟨⟨Z765,Z4290,Z765,Z765⟩,⟨(R u91 Z1598 91),Z4940,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u57 Z2493 57),Z6024,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3359,Z7247,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3722,Z7692,(R u65 Z117 65)⟩,⟨(R u52 (R u24 Z1008 24) 52),Z4506,(R u52 (R u24 Z1008 24) 52),(R u52 (R u24 Z1008 24) 52)⟩,⟨Z1958,(R Z5219 u22 22),Z1958,Z1958⟩,⟨Z2806,Z6547,Z2806,Z2806⟩⟩,⟨⟨Z455,(R Z4012 u8 8),Z455,Z455⟩,⟨Z1354,Z4656,Z1354,Z1354⟩,⟨(R u108 Z2201 108),(R Z5445 u22 22),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6774,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z647,Z4170,Z647,Z647⟩,⟨Z1516,(R (R Z4803 u8 8) u22 22),Z1516,Z1516⟩,⟨Z2374,Z5760,Z2374,Z2374⟩,⟨Z3251,Z7118,Z3251,Z3251⟩⟩,⟨⟨(R u16 Z790 16),(R Z4328 u22 22),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5066,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2574,Z6145,Z2574,Z2574⟩,⟨Z3432,Z7285,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3546,Z7360,(R u65 Z21 65)⟩,⟨(R Z908 u22 22),Z4390,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1765,(R Z5095 u22 22),Z1765,Z1765⟩,⟨Z2646,Z6216,Z2646,Z2646⟩⟩,⟨⟨Z178,Z3822,Z7738,Z178⟩,⟨(R u24 (R u21 Z1149 21) 24),Z4558,(R u24 (R u21 Z1149 21) 24),(R u24 (R u21 Z1149 21) 24)⟩,⟨(R u120 (R u104 Z2054 104) 120),(R Z5321 u22 22),(R u120 (R u104 Z2054 104) 120),(R u120 (R u104 Z2054 104) 120)⟩,⟨(R u120 (R (R Z2907 u88 88) u116 116) 120),Z6654,(R u120 (R (R Z2907 u88 88) u116 116) 120),(R u120 (R (R Z2907 u88 88) u116 116) 120)⟩⟩,⟨⟨Z504,Z4058,Z504,Z504⟩,⟨(R u91 Z1391 91),Z4708,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2266 108),(R Z5487 u22 22),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 Z3142 121),Z6842,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z681,Z4222,Z681,Z681⟩,⟨Z1544,(R Z4861 u8 8),Z1544,Z1544⟩,⟨Z2420,Z5946,Z2420,Z2420⟩,⟨Z3291,Z7162,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3593,Z7512,(R u1 Z37 1)⟩,⟨Z931,Z4434,Z931,Z931⟩,⟨Z1822,Z5146,Z1822,Z1822⟩,⟨(R u37 Z2703 37),Z6288,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R (R (R (R u6 (R Z270 u5 5) 6) u8 8) u22 22) u38 38),Z3874,Z7786,(R (R (R (R u6 (R Z270 u5 5) 6) u8 8) u22 22) u38 38)⟩,⟨(R Z1200 u85 85),Z4592,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2137,Z5372,Z2137,Z2137⟩,⟨(R u121 Z2941 121),Z6710,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4104,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1424 91),(R Z4758 u8 8),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u37 Z2291 37),Z5546,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3183,Z6877,Z3183,Z3183⟩⟩,⟨⟨(R (R Z723 u70 70) u80 80),Z4262,(R (R Z723 u70 70) u80 80),(R (R Z723 u70 70) u80 80)⟩,⟨(R u27 Z1570 27),(R Z4902 u8 8),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u108 Z2462 108),Z6005,(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3317,Z7205,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z88,Z3658,Z7552,Z88⟩,⟨(R u91 Z979 91),Z4472,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1885 37),Z5190,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R (R (R Z2776 u22 22) u38 38) u56 56),Z6515,(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R (R Z2776 u22 22) u38 38) u56 56)⟩⟩,⟨⟨(R u104 Z386 104),(R Z3984 u8 8),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1307,Z4628,Z1307,Z1307⟩,⟨(R u108 Z2159 108),Z5415,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u121 Z2975 121),Z6754,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u108 Z606 108),Z4142,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1496,(R Z4788 u8 8),Z1496,Z1496⟩,⟨Z2342,Z5633,Z2342,Z2342⟩,⟨Z3206,Z7059,Z3206,Z3206⟩⟩,⟨⟨(R Z772 u80 80),Z4302,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u16 Z1616 16),Z4950,(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨(R u121 Z2525 121),Z6028,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3376,Z7254,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3749,Z7700,(R u65 Z127 65)⟩,⟨(R (R Z1037 u88 88) u116 116),Z4520,(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨(R u37 Z1972 37),Z5228,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R Z2829 u56 56),Z6558,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z475,(R Z4022 u8 8),Z475,Z475⟩,⟨Z1358,Z4668,Z1358,Z1358⟩,⟨(R u108 Z2250 108),(R Z5457 u22 22),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨Z3052,Z6795,Z3052,Z3052⟩⟩,⟨⟨Z660,Z4182,Z660,Z660⟩,⟨(R Z1526 u22 22),(R (R Z4807 u8 8) u22 22),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R Z2380 u102 102),Z5774,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3260,Z7126,Z3260,Z3260⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),(R Z4336 u22 22),(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z5073 u22 22),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2586,Z6158,Z2586,Z2586⟩,⟨Z3446,Z7292,Z3446,Z3446⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3471,Z7318,(R u1 Z6 1)⟩,⟨(R u1 Z833 1),(R Z4350 u22 22),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1712,Z5081,Z1712,Z1712⟩,⟨(R Z2591 u116 116),Z6164,(R Z2591 u116 116),(R Z2591 u116 116)⟩⟩,⟨⟨Z161,Z3757,Z7720,Z161⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),Z4532,(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨(R u104 (R u101 Z1987 101) 104),Z5258,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨(R u120 Z2834 120),Z6566,(R u120 Z2834 120),(R u120 Z2834 120)⟩⟩,⟨⟨Z485,(R Z4030 u8 8),Z485,Z485⟩,⟨(R u91 Z1379 91),Z4682,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2255 108),(R Z5468 u22 22),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R Z3100 u116 116),Z6803,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z669,(R Z4194 u22 22),Z669,Z669⟩,⟨Z1533,(R Z4819 u8 8),Z1533,Z1533⟩,⟨Z2392,Z5788,Z2392,Z2392⟩,⟨Z3268,Z7134,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3564,Z7369,(R u65 Z26 65)⟩,⟨Z914,Z4402,Z914,Z914⟩,⟨Z1789,Z5108,Z1789,Z1789⟩,⟨(R u52 Z2656 52),Z6228,(R u52 Z2656 52),(R u52 Z2656 52)⟩⟩,⟨⟨Z186,Z3840,Z7757,Z186⟩,⟨(R u24 Z1156 24),Z4568,(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨(R u57 Z2074 57),Z5329,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u57 Z2929 57),Z6666,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z509,Z4080,Z509,Z509⟩,⟨(R u27 Z1396 27),Z4730,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2271 108),(R Z5496 u22 22),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3155,Z6850,Z3155,Z3155⟩⟩,⟨⟨(R u16 Z687 16),Z4232,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨Z1549,(R Z4869 u8 8),Z1549,Z1549⟩,⟨Z2430,Z5963,Z2430,Z2430⟩,⟨(R u120 Z3298 120),Z7171,(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3620,Z7522,(R u6 (R u1 Z42 1) 6)⟩,⟨Z936,Z4446,Z936,Z936⟩,⟨(R u108 Z1846 108),Z5154,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u37 Z2714 37),Z6377,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3881,Z7795,(R (R Z322 u5 5) u8 8)⟩,⟨(R (R u24 (R Z1226 u8 8) 24) u56 56),Z4602,(R (R u24 (R Z1226 u8 8) 24) u56 56),(R (R u24 (R Z1226 u8 8) 24) u56 56)⟩,⟨(R Z2143 u44 44),Z5381,(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨Z2946,Z6737,Z2946,Z2946⟩⟩,⟨⟨Z560,Z4118,Z560,Z560⟩,⟨(R u91 Z1429 91),(R Z4763 u8 8),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u101 Z2310 101),Z5567,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3194,Z7039,Z3194,Z3194⟩⟩,⟨⟨(R u16 Z731 16),Z4274,(R u16 Z731 16),(R u16 Z731 16)⟩,⟨(R u91 Z1585 91),Z4910,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u104 Z2469 104),Z6012,(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3339,Z7213,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3670,Z7559,(R u1 Z99 1)⟩,⟨(R u24 Z995 24),Z4486,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u101 Z1897 101),Z5198,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u120 Z2781 120),Z6526,(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨(R u1 Z417 1),(R Z3994 u8 8),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1344,Z4642,Z1344,Z1344⟩,⟨Z2170,(R Z5426 u22 22),Z2170,Z2170⟩,⟨(R u121 Z2980 121),Z6762,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z621,Z4152,Z621,Z621⟩,⟨Z1503,(R Z4796 u8 8),Z1503,Z1503⟩,⟨(R Z2354 u38 38),Z5714,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3219,Z7085,Z3219,Z3219⟩⟩,⟨⟨(R u16 Z778 16),Z4312,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u24 (R u16 Z1626 16) 24),Z5020,(R u24 (R u16 Z1626 16) 24),(R u24 (R u16 Z1626 16) 24)⟩,⟨(R u52 Z2544 52),Z6107,(R u52 Z2544 52),(R u52 Z2544 52)⟩,⟨Z3385,Z7263,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3495,Z7348,(R u1 Z11 1)⟩,⟨(R Z878 u85 85),(R Z4362 u22 22),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R Z1735 u38 38),Z5086,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2632,Z6189,Z2632,Z2632⟩⟩,⟨⟨(R Z166 u8 8),Z3810,Z7725,(R Z166 u8 8)⟩,⟨Z1139,Z4544,Z1139,Z1139⟩,⟨(R u101 Z1997 101),(R Z5313 u22 22),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u120 Z2840 120),Z6590,(R u120 Z2840 120),(R u120 Z2840 120)⟩⟩,⟨⟨Z495,(R Z4042 u8 8),Z495,Z495⟩,⟨(R u91 Z1383 91),Z4690,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2259 108),(R Z5473 u22 22),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u57 Z3112 57),Z6830,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u16 (R u6 Z673 6) 16),Z4206,(R u16 (R u6 Z673 6) 16),(R u16 (R u6 Z673 6) 16)⟩,⟨Z1537,(R Z4838 u8 8),Z1537,Z1537⟩,⟨Z2404,Z5845,Z2404,Z2404⟩,⟨Z3276,Z7140,Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3572,Z7387,(R u65 Z30 65)⟩,⟨Z922,Z4414,Z922,Z922⟩,⟨Z1801,Z5125,Z1801,Z1801⟩,⟨(R u52 Z2663 52),Z6249,(R u52 Z2663 52),(R u52 Z2663 52)⟩⟩,⟨⟨Z190,Z3859,Z7762,Z190⟩,⟨Z1193,Z4580,Z1193,Z1193⟩,⟨(R u121 Z2109 121),Z5337,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2933 121),Z6682,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4088,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1400 27),(R (R Z4736 u8 8) u22 22),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2275 108),Z5515,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3172,Z6855,Z3172,Z3172⟩⟩,⟨⟨Z703,Z4244,Z703,Z703⟩,⟨(R u27 Z1554 27),(R Z4884 u8 8),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2434,Z5973,Z2434,Z2434⟩,⟨Z3303,Z7178,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3637,Z7529,(R u65 Z63 65)⟩,⟨(R u27 Z954 27),Z4458,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u108 Z1853 108),Z5171,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u101 Z2732 101),Z6391,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z332,Z3891,Z7836,Z332⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4614,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2148,Z5398,Z2148,Z2148⟩,⟨(R u57 Z2951 57),Z6743,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u16 Z576 16),Z4126,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u21 Z1455 21),(R (R Z4769 u8 8) u22 22),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u101 Z2317 101),Z5576,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3198,Z7047,Z3198,Z3198⟩⟩,⟨⟨Z739,Z4282,Z739,Z739⟩,⟨(R u91 Z1592 91),Z4930,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u108 (R u104 Z2478 104) 108),Z6020,(R u108 (R u104 Z2478 104) 108),(R u108 (R u104 Z2478 104) 108)⟩,⟨Z3353,Z7243,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3716,Z7566,(R u1 Z104 1)⟩,⟨(R u52 (R u24 Z1002 24) 52),Z4494,(R u52 (R u24 Z1002 24) 52),(R u52 (R u24 Z1002 24) 52)⟩,⟨(R u101 Z1902 101),(R Z5214 u22 22),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u120 Z2794 120),Z6535,(R u120 Z2794 120),(R u120 Z2794 120)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4006 u8 8),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1351,Z4650,Z1351,Z1351⟩,⟨(R Z2195 u44 44),(R Z5436 u22 22),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6769,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z643 u5 5),Z4164,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1510,(R (R Z4800 u8 8) u22 22),Z1510,Z1510⟩,⟨Z2367,Z5737,Z2367,Z2367⟩,⟨Z3234,Z7092,Z3234,Z3234⟩⟩,⟨⟨(R u16 Z784 16),(R Z4322 u22 22),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R Z1655 u80 80),Z5062,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u52 Z2557 52),Z6130,(R u52 Z2557 52),(R u52 Z2557 52)⟩,⟨Z3415,Z7281,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3524,Z7356,(R (R u1 Z18 1) u5 5)⟩,⟨(R Z905 u22 22),Z4382,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R Z1761 u102 102),(R Z5091 u22 22),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2642 u116 116),Z6196,(R Z2642 u116 116),(R Z2642 u116 116)⟩⟩,⟨⟨Z175,Z3817,Z7732,Z175⟩,⟨(R (R Z1146 u70 70) u85 85),Z4552,(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨(R u120 (R u104 Z2043 104) 120),(R Z5318 u22 22),(R u120 (R u104 Z2043 104) 120),(R u120 (R u104 Z2043 104) 120)⟩,⟨(R u120 (R u104 Z2888 104) 120),Z6598,(R u120 (R u104 Z2888 104) 120),(R u120 (R u104 Z2888 104) 120)⟩⟩,⟨⟨Z501,Z4050,Z501,Z501⟩,⟨(R u91 Z1388 91),Z4702,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2263 108),(R Z5480 u22 22),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z3136 121),Z6837,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z678,Z4216,Z678,Z678⟩,⟨Z1541,(R Z4856 u8 8),Z1541,Z1541⟩,⟨Z2414,Z5862,Z2414,Z2414⟩,⟨(R Z3288 u56 56),Z7158,(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3579,Z7395,(R u65 Z34 65)⟩,⟨Z927,Z4428,Z927,Z927⟩,⟨Z1817,Z5141,Z1817,Z1817⟩,⟨(R (R u52 Z2670 52) u56 56),Z6282,(R (R u52 Z2670 52) u56 56),(R (R u52 Z2670 52) u56 56)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3866,Z7782,(R u101 (R u65 Z233 65) 101)⟩,⟨(R (R Z1197 u85 85) u88 88),Z4587,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨Z2126,Z5366,Z2126,Z2126⟩,⟨(R u121 Z2938 121),Z6702,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4098,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1421 91),(R Z4752 u8 8),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u37 Z2284 37),Z5537,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3180,Z6873,Z3180,Z3180⟩⟩,⟨⟨(R (R Z718 u70 70) u80 80),(R Z4254 u22 22),(R (R Z718 u70 70) u80 80),(R (R Z718 u70 70) u80 80)⟩,⟨(R u27 Z1564 27),(R Z4889 u8 8),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u16 Z2445 16),Z5992,(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨(R u120 Z3308 120),Z7185,(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3644,Z7536,(R u65 Z70 65)⟩,⟨(R u91 Z971 91),Z4466,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u108 (R u104 Z1862 104) 108),Z5177,(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨(R Z2748 u85 85),Z6509,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z349,(R Z3979 u8 8),Z7846,Z349⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4622,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2156 108),Z5403,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u57 Z2956 57),Z6748,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u108 Z595 108),Z4134,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1483,(R Z4783 u8 8),Z1483,Z1483⟩,⟨Z2329,Z5610,Z2329,Z2329⟩,⟨Z3203,Z7052,Z3203,Z3203⟩⟩,⟨⟨Z768,Z4292,Z768,Z768⟩,⟨Z1603,Z4945,Z1603,Z1603⟩,⟨(R u121 Z2516 121),Z6025,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3372,Z7248,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3742,Z7694,(R u65 Z118 65)⟩,⟨Z1018,Z4514,Z1018,Z1018⟩,⟨(R u37 Z1969 37),(R Z5221 u22 22),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2824,Z6549,Z2824,Z2824⟩⟩,⟨⟨Z459,(R Z4016 u8 8),Z459,Z459⟩,⟨Z1355,Z4662,Z1355,Z1355⟩,⟨(R u108 Z2203 108),(R Z5451 u22 22),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6776,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z648,Z4172,Z648,Z648⟩,⟨Z1519,(R (R Z4804 u8 8) u22 22),Z1519,Z1519⟩,⟨(R Z2376 u102 102),Z5767,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3257,Z7122,Z3257,Z3257⟩⟩,⟨⟨(R u16 Z793 16),(R Z4330 u22 22),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1659,Z5067,Z1659,Z1659⟩,⟨Z2577,Z6146,Z2577,Z2577⟩,⟨Z3433,Z7286,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3547,Z7361,(R u65 Z22 65)⟩,⟨(R Z909 u22 22),Z4394,(R Z909 u22 22),(R Z909 u22 22)⟩,⟨Z1773,(R Z5097 u22 22),Z1773,Z1773⟩,⟨(R u52 Z2649 52),Z6222,(R u52 Z2649 52),(R u52 Z2649 52)⟩⟩,⟨⟨Z179,Z3823,Z7739,Z179⟩,⟨(R u24 (R u21 Z1150 21) 24),Z4560,(R u24 (R u21 Z1150 21) 24),(R u24 (R u21 Z1150 21) 24)⟩,⟨(R u120 (R u104 Z2056 104) 120),(R Z5322 u22 22),(R u120 (R u104 Z2056 104) 120),(R u120 (R u104 Z2056 104) 120)⟩,⟨(R u57 Z2915 57),Z6656,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z505,Z4060,Z505,Z505⟩,⟨(R u91 Z1392 91),Z4722,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2267 108),(R Z5491 u22 22),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 Z3143 121),Z6843,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u16 (R u6 Z682 6) 16),Z4224,(R u16 (R u6 Z682 6) 16),(R u16 (R u6 Z682 6) 16)⟩,⟨Z1545,(R Z4863 u8 8),Z1545,Z1545⟩,⟨Z2421,Z5958,Z2421,Z2421⟩,⟨(R u120 Z3292 120),Z7164,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3596,Z7513,(R u1 Z38 1)⟩,⟨Z932,Z4436,Z932,Z932⟩,⟨(R u52 Z1828 52),Z5148,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u37 Z2706 37),Z6290,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R (R (R (R u6 (R Z271 u5 5) 6) u8 8) u22 22) u38 38),Z3875,Z7788,(R (R (R (R u6 (R Z271 u5 5) 6) u8 8) u22 22) u38 38)⟩,⟨(R u24 Z1206 24),Z4594,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R Z2138 u44 44),Z5375,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 Z2942 121),Z6712,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4110,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1425 91),(R Z4759 u8 8),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u37 Z2294 37),Z5548,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z3184,Z6881,Z3184,Z3184⟩⟩,⟨⟨Z724,Z4264,Z724,Z724⟩,⟨(R u27 Z1571 27),(R Z4903 u8 8),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u104 Z2463 104),Z6006,(R u104 Z2463 104),(R u104 Z2463 104)⟩,⟨Z3322,Z7206,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3661,Z7554,(R u1 Z89 1)⟩,⟨(R u91 Z980 91),Z4474,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5191,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R (R (R Z2777 u22 22) u38 38) u56 56),Z6516,(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R (R Z2777 u22 22) u38 38) u56 56)⟩⟩,⟨⟨(R (R (R Z400 u70 70) u80 80) u88 88),(R Z3986 u8 8),(R (R (R Z400 u70 70) u80 80) u88 88),(R (R (R Z400 u70 70) u80 80) u88 88)⟩,⟨Z1328,Z4630,Z1328,Z1328⟩,⟨Z2160,Z5416,Z2160,Z2160⟩,⟨(R u121 Z2976 121),Z6755,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u108 Z607 108),Z4144,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R Z1498 u85 85),(R Z4789 u8 8),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2345,Z5637,Z2345,Z2345⟩,⟨Z3207,Z7062,Z3207,Z3207⟩⟩,⟨⟨(R Z773 u80 80),Z4304,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u24 (R u16 Z1620 16) 24),Z4951,(R u24 (R u16 Z1620 16) 24),(R u24 (R u16 Z1620 16) 24)⟩,⟨(R u121 Z2529 121),Z6101,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3378,Z7255,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3750,Z7702,(R u65 Z129 65)⟩,⟨(R (R Z1038 u88 88) u116 116),Z4522,(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨(R u37 Z1973 37),Z5229,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R Z2830 u56 56),Z6560,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z478,(R Z4023 u8 8),Z478,Z478⟩,⟨(R u27 Z1365 27),Z4670,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2251 108),(R Z5459 u22 22),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R Z3075 u44 44),Z6796,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z663,Z4184,Z663,Z663⟩,⟨Z1527,(R (R Z4808 u8 8) u22 22),Z1527,Z1527⟩,⟨(R Z2381 u102 102),Z5776,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3262,Z7127,Z3262,Z3262⟩⟩,⟨⟨(R u16 (R Z801 u8 8) 16),(R Z4342 u22 22),(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5075,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2587,Z6159,Z2587,Z2587⟩,⟨Z3447,Z7310,Z3447,Z3447⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3472,Z7319,(R u1 Z7 1)⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z4352 u22 22),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1726,Z5082,Z1726,Z1726⟩,⟨(R Z2593 u116 116),Z6166,(R Z2593 u116 116),(R Z2593 u116 116)⟩⟩,⟨⟨(R Z162 u8 8),Z3758,Z7721,(R Z162 u8 8)⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),Z4534,(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨(R u104 (R u101 Z1988 101) 104),Z5261,(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨(R u120 Z2836 120),Z6567,(R u120 Z2836 120),(R u120 Z2836 120)⟩⟩,⟨⟨Z488,(R Z4032 u8 8),Z488,Z488⟩,⟨(R u91 Z1380 91),Z4684,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2256 108),(R Z5470 u22 22),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨Z3105,Z6804,Z3105,Z3105⟩⟩,⟨⟨Z670,Z4198,Z670,Z670⟩,⟨Z1534,(R Z4823 u8 8),Z1534,Z1534⟩,⟨Z2400,Z5797,Z2400,Z2400⟩,⟨Z3270,Z7135,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3566,Z7383,(R u65 Z27 65)⟩,⟨Z918,Z4404,Z918,Z918⟩,⟨Z1791,Z5115,Z1791,Z1791⟩,⟨(R u52 Z2657 52),Z6231,(R u52 Z2657 52),(R u52 Z2657 52)⟩⟩,⟨⟨Z187,Z3841,Z7758,Z187⟩,⟨(R u24 Z1157 24),Z4570,(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨(R u121 Z2093 121),Z5333,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2930 121),Z6672,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z510,Z4082,Z510,Z510⟩,⟨(R u27 Z1397 27),Z4732,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2272 108),(R Z5506 u22 22),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3158,Z6851,Z3158,Z3158⟩⟩,⟨⟨(R u6 Z688 6),Z4234,(R u6 Z688 6),(R u6 Z688 6)⟩,⟨Z1550,(R Z4874 u8 8),Z1550,Z1550⟩,⟨Z2431,Z5965,Z2431,Z2431⟩,⟨(R u120 Z3299 120),Z7172,(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3632,Z7525,(R u1 Z43 1)⟩,⟨(R u27 Z941 27),Z4448,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1848,Z5155,Z1848,Z1848⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6380,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3882,Z7796,(R (R Z323 u5 5) u8 8)⟩,⟨(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56),Z4604,(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56)⟩,⟨(R u108 Z2144 108),Z5383,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u57 Z2947 57),Z6738,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z565,Z4120,Z565,Z565⟩,⟨(R u91 Z1430 91),(R Z4765 u8 8),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u101 Z2311 101),Z5572,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3195,Z7042,Z3195,Z3195⟩⟩,⟨⟨(R u16 Z732 16),Z4276,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u91 Z1586 91),Z4911,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u108 (R u104 Z2472 104) 108),Z6017,(R u108 (R u104 Z2472 104) 108),(R u108 (R u104 Z2472 104) 108)⟩,⟨Z3341,Z7214,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3708,Z7560,(R u1 Z100 1)⟩,⟨(R u52 (R u24 Z996 24) 52),Z4488,(R u52 (R u24 Z996 24) 52),(R u52 (R u24 Z996 24) 52)⟩,⟨(R u101 Z1898 101),Z5201,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u120 Z2783 120),Z6530,(R u120 Z2783 120),(R u120 Z2783 120)⟩⟩,⟨⟨(R u1 Z424 1),(R Z3996 u8 8),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1345,Z4644,Z1345,Z1345⟩,⟨Z2188,(R Z5428 u22 22),Z2188,Z2188⟩,⟨(R u121 Z2981 121),Z6763,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z639 u5 5),Z4154,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1504,(R Z4797 u8 8),Z1504,Z1504⟩,⟨(R Z2355 u38 38),Z5716,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3231,Z7086,Z3231,Z3231⟩⟩,⟨⟨(R u16 Z780 16),(R Z4314 u22 22),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1636,Z5039,Z1636,Z1636⟩,⟨(R u52 Z2553 52),Z6113,(R u52 Z2553 52),(R u52 Z2553 52)⟩,⟨Z3386,Z7264,Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3496,Z7350,(R u1 Z15 1)⟩,⟨Z883,(R Z4364 u22 22),Z883,Z883⟩,⟨(R Z1737 u38 38),(R Z5088 u22 22),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2636,Z6193,Z2636,Z2636⟩⟩,⟨⟨(R Z167 u8 8),Z3811,Z7726,(R Z167 u8 8)⟩,⟨(R (R (R Z1142 u70 70) u85 85) u88 88),Z4546,(R (R (R Z1142 u70 70) u85 85) u88 88),(R (R (R Z1142 u70 70) u85 85) u88 88)⟩,⟨(R u101 Z1998 101),(R Z5315 u22 22),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u120 Z2841 120),Z6593,(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨Z497,(R Z4044 u8 8),Z497,Z497⟩,⟨(R u91 Z1384 91),Z4692,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2260 108),(R Z5474 u22 22),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u57 Z3118 57),Z6833,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u16 Z674 16),Z4210,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1538,(R Z4842 u8 8),Z1538,Z1538⟩,⟨Z2405,Z5846,Z2405,Z2405⟩,⟨Z3277,Z7142,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3574,Z7389,(R u65 Z31 65)⟩,⟨Z924,Z4416,Z924,Z924⟩,⟨Z1812,Z5127,Z1812,Z1812⟩,⟨(R u52 Z2667 52),Z6254,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨Z191,Z3860,Z7766,Z191⟩,⟨Z1194,Z4582,Z1194,Z1194⟩,⟨Z2112,Z5339,Z2112,Z2112⟩,⟨(R u121 Z2934 121),Z6683,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4090,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1401 27),(R Z4740 u8 8),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2276,Z5516,Z2276,Z2276⟩,⟨Z3173,Z6869,Z3173,Z3173⟩⟩,⟨⟨Z704,Z4246,Z704,Z704⟩,⟨(R u27 Z1558 27),(R Z4886 u8 8),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2435,Z5974,Z2435,Z2435⟩,⟨(R u120 Z3304 120),Z7179,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3639,Z7530,(R u65 Z64 65)⟩,⟨(R u91 Z964 91),Z4460,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u108 (R u104 Z1855 104) 108),Z5172,(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨(R u101 Z2734 101),Z6393,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z334,(R Z3974 u8 8),Z7840,Z334⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4616,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2150,Z5400,Z2150,Z2150⟩,⟨(R u57 Z2952 57),Z6745,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u16 Z577 16),Z4128,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u21 Z1461 21),(R Z4773 u8 8),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u101 Z2320 101),Z5578,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3200,Z7048,Z3200,Z3200⟩⟩,⟨⟨Z761,Z4286,Z761,Z761⟩,⟨(R u91 Z1596 91),(R Z4937 u22 22),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2488,Z6021,Z2488,Z2488⟩,⟨Z3355,Z7245,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3718,Z7688,(R u65 Z115 65)⟩,⟨(R u52 Z1005 52),Z4502,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u101 Z1903 101),(R Z5215 u22 22),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2797,Z6545,Z2797,Z2797⟩⟩,⟨⟨(R u65 Z443 65),(R Z4008 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1352,Z4652,Z1352,Z1352⟩,⟨(R u108 Z2197 108),(R Z5441 u22 22),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6770,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R Z644 u5 5),Z4166,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1512,(R (R Z4801 u8 8) u22 22),Z1512,Z1512⟩,⟨Z2368,Z5754,Z2368,Z2368⟩,⟨Z3240,Z7093,Z3240,Z3240⟩⟩,⟨⟨(R u16 Z787 16),(R Z4324 u22 22),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5063,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2560,Z6132,Z2560,Z2560⟩,⟨Z3417,Z7282,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3525,Z7357,(R u65 Z19 65)⟩,⟨(R Z906 u22 22),Z4384,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1762,(R Z5092 u22 22),Z1762,Z1762⟩,⟨(R Z2644 u116 116),Z6209,(R Z2644 u116 116),(R Z2644 u116 116)⟩⟩,⟨⟨Z176,Z3818,Z7735,Z176⟩,⟨(R (R Z1147 u70 70) u88 88),Z4554,(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨(R u120 (R u104 Z2045 104) 120),(R Z5319 u22 22),(R u120 (R u104 Z2045 104) 120),(R u120 (R u104 Z2045 104) 120)⟩,⟨(R u120 (R u104 Z2893 104) 120),Z6599,(R u120 (R u104 Z2893 104) 120),(R u120 (R u104 Z2893 104) 120)⟩⟩,⟨⟨Z502,Z4052,Z502,Z502⟩,⟨(R u91 Z1389 91),Z4704,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2264 108),(R Z5481 u22 22),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z3137 121),Z6838,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u6 Z679 6),Z4218,(R u6 Z679 6),(R u6 Z679 6)⟩,⟨Z1542,(R Z4857 u8 8),Z1542,Z1542⟩,⟨Z2415,Z5890,Z2415,Z2415⟩,⟨(R Z3289 u56 56),Z7160,(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩⟩,⟨⟨⟨Z35,Z3589,Z7396,Z35⟩,⟨Z929,Z4430,Z929,Z929⟩,⟨Z1818,Z5142,Z1818,Z1818⟩,⟨(R (R u52 Z2672 52) u56 56),Z6285,(R (R u52 Z2672 52) u56 56),(R (R u52 Z2672 52) u56 56)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3868,Z7784,(R u101 (R u65 Z238 65) 101)⟩,⟨(R (R Z1198 u85 85) u88 88),Z4588,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨Z2134,Z5370,Z2134,Z2134⟩,⟨(R u121 Z2939 121),Z6704,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4100,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1422 91),(R (R Z4753 u8 8) u22 22),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u37 Z2285 37),Z5544,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3181,Z6875,Z3181,Z3181⟩⟩,⟨⟨(R (R Z719 u70 70) u80 80),(R Z4256 u22 22),(R (R Z719 u70 70) u80 80),(R (R Z719 u70 70) u80 80)⟩,⟨(R u27 Z1565 27),(R Z4897 u8 8),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u16 Z2451 16),Z5994,(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨(R u120 Z3310 120),Z7186,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3645,Z7537,(R u65 Z71 65)⟩,⟨(R u91 Z973 91),Z4468,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1879 37),Z5180,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2753,Z6513,Z2753,Z2753⟩⟩,⟨⟨Z350,(R Z3980 u8 8),Z7847,Z350⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4624,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2157 108),Z5405,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2973 121),Z6750,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u108 Z600 108),Z4138,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R Z1494 u85 85),(R (R Z4784 u8 8) u22 22),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2335,Z5616,Z2335,Z2335⟩,⟨Z3204,Z7054,Z3204,Z3204⟩⟩,⟨⟨Z770,Z4294,Z770,Z770⟩,⟨Z1606,Z4946,Z1606,Z1606⟩,⟨(R u121 Z2519 121),Z6026,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3373,Z7251,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3746,Z7695,(R u65 Z125 65)⟩,⟨Z1029,Z4516,Z1029,Z1029⟩,⟨(R u37 Z1970 37),Z5224,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R Z2827 u56 56),Z6550,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z471,(R Z4018 u8 8),Z471,Z471⟩,⟨Z1356,Z4664,Z1356,Z1356⟩,⟨(R u108 Z2205 108),(R Z5452 u22 22),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6777,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z651,Z4178,Z651,Z651⟩,⟨(R Z1521 u22 22),(R (R Z4805 u8 8) u22 22),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R Z2377 u102 102),Z5772,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3258,Z7123,Z3258,Z3258⟩⟩,⟨⟨(R u16 Z796 16),(R Z4332 u22 22),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5070,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2584,Z6148,Z2584,Z2584⟩,⟨Z3441,Z7290,Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3550,Z7364,(R u65 Z23 65)⟩,⟨Z910,Z4396,Z910,Z910⟩,⟨Z1786,(R Z5099 u22 22),Z1786,Z1786⟩,⟨(R u52 Z2650 52),Z6225,(R u52 Z2650 52),(R u52 Z2650 52)⟩⟩,⟨⟨Z181,Z3824,Z7740,Z181⟩,⟨(R u24 (R u21 Z1151 21) 24),Z4562,(R u24 (R u21 Z1151 21) 24),(R u24 (R u21 Z1151 21) 24)⟩,⟨(R u120 (R u104 Z2057 104) 120),(R Z5324 u22 22),(R u120 (R u104 Z2057 104) 120),(R u120 (R u104 Z2057 104) 120)⟩,⟨(R u57 Z2917 57),Z6662,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z506,(R Z4062 u22 22),Z506,Z506⟩,⟨(R u91 Z1393 91),Z4724,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2268 108),(R Z5492 u22 22),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 Z3144 121),Z6845,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u16 Z684 16),Z4226,(R u16 Z684 16),(R u16 Z684 16)⟩,⟨Z1546,(R Z4865 u8 8),Z1546,Z1546⟩,⟨Z2424,Z5960,Z2424,Z2424⟩,⟨Z3293,Z7165,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3603,Z7517,(R u1 Z39 1)⟩,⟨Z933,Z4438,Z933,Z933⟩,⟨(R u52 Z1834 52),Z5150,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u37 Z2708 37),Z6292,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R (R (R u6 (R Z272 u5 5) 6) u22 22) u38 38),Z3876,Z7789,(R (R (R u6 (R Z272 u5 5) 6) u22 22) u38 38)⟩,⟨(R u24 (R (R Z1222 u8 8) u22 22) 24),Z4596,(R u24 (R (R Z1222 u8 8) u22 22) 24),(R u24 (R (R Z1222 u8 8) u22 22) 24)⟩,⟨(R Z2139 u44 44),Z5376,(R Z2139 u44 44),(R Z2139 u44 44)⟩,⟨(R u121 Z2943 121),Z6731,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4112,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1426 91),(R Z4760 u8 8),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u37 Z2296 37),Z5549,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z3187,Z6882,Z3187,Z3187⟩⟩,⟨⟨(R u16 Z726 16),Z4266,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R u27 Z1572 27),Z4904,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2464,Z6008,Z2464,Z2464⟩,⟨Z3326,Z7209,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3663,Z7555,(R u1 Z90 1)⟩,⟨(R u91 Z982 91),Z4476,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1894 101),Z5192,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6522,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨Z406,(R Z3988 u8 8),Z406,Z406⟩,⟨Z1329,Z4632,Z1329,Z1329⟩,⟨Z2161,Z5417,Z2161,Z2161⟩,⟨(R u121 Z2977 121),Z6758,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u108 Z611 108),Z4146,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R Z1499 u85 85),(R Z4792 u8 8),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2348,Z5671,Z2348,Z2348⟩,⟨Z3208,Z7065,Z3208,Z3208⟩⟩,⟨⟨(R Z774 u80 80),Z4306,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u24 Z1621 24),Z4969,(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨Z2537,Z6102,Z2537,Z2537⟩,⟨Z3380,Z7256,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3752,Z7703,(R u65 Z130 65)⟩,⟨(R Z1039 u116 116),Z4526,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u37 Z1974 37),Z5234,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R Z2831 u56 56),Z6561,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z480,(R Z4024 u8 8),Z480,Z480⟩,⟨(R u27 Z1372 27),Z4672,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2252 108),(R Z5462 u22 22),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u108 Z3090 108),Z6797,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z665,Z4186,Z665,Z665⟩,⟨Z1528,(R (R Z4810 u8 8) u22 22),Z1528,Z1528⟩,⟨Z2382,Z5778,Z2382,Z2382⟩,⟨Z3264,Z7128,Z3264,Z3264⟩⟩,⟨⟨(R u16 (R Z802 u8 8) 16),(R Z4344 u22 22),(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5077,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2588 u116 116),Z6160,(R Z2588 u116 116),(R Z2588 u116 116)⟩,⟨Z3449,Z7314,Z3449,Z3449⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36264 ok36264)
