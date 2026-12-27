import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1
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
private def s32072 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522841) (lf 8707854098070271393852) (lf 57349)) (node (lf 15503532199) (lf 1026927929504596020) (lf 15503532199) (lf 15503532199)) (node (lf 1459221260487139332) (lf 6862999529118679597084) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 7584145481) (lf 846775146571595802) (lf 7584145481) (lf 7584145481))) (node (node (lf 1171595) (lf 3408215) (lf 1171595) (lf 1171595)) (node (lf 62125695688745) (lf 1035944471856726100) (lf 62125695688745) (lf 62125695688745)) (node (lf 1513262256791076936) (lf 9371981909726180720680) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 132506990543024) (lf 15839158380) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 10671546503) (lf 14362894422) (lf 10671546503) (lf 10671546503)) (node (lf 4362543157) (lf 116558702215196) (lf 4362543157) (lf 4362543157)) (node (lf 16711852233) (lf 8412580087702768582708) (lf 16711852233) (lf 16711852233)) (node (lf 16980599003) (lf 6493920524759159963662) (lf 16980599003) (lf 16980599003))) (node (node (lf 990895282651873428) (lf 878307491057238046) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 139101174472877) (lf 136351925076026) (lf 139101174472877) (lf 139101174472877)) (node (lf 123710025097375) (lf 9372026976508780085344) (lf 123710025097375) (lf 123710025097375)) (node (lf 70926889525313) (lf 114359142055956) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 1204363) (lf 3326251) (lf 122058944790596) (lf 1204363)) (node (lf 12416589993) (lf 1008908580441292858) (lf 12416589993) (lf 12416589993)) (node (lf 5436416069) (lf 8855446047466539712540) (lf 5436416069) (lf 5436416069)) (node (lf 893035) (lf 846775148047990832) (lf 893035) (lf 893035))) (node (node (lf 927837191354310794) (lf 3244397) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 132504104607917) (lf 1117010368419266646) (lf 132504104607917) (lf 132504104607917)) (node (lf 6107619411) (lf 9150449846254446313516) (lf 6107619411) (lf 6107619411)) (node (lf 2056419) (lf 5682263782215928414216) (lf 2056419) (lf 2056419))) (node (node (lf 10268876937) (lf 878288798956634136) (lf 10268876937) (lf 10268876937)) (node (lf 16711688377) (lf 136350046027806) (lf 16711688377) (lf 16711688377)) (node (lf 6241869851) (lf 9371810782835944980538) (lf 6241869851) (lf 6241869851)) (node (lf 141304224768237) (lf 7231970431693979353102) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 105014032031887) (lf 878307491728326696) (lf 105014032031887) (lf 105014032031887)) (node (lf 4228341791) (lf 139651399532616) (lf 4228341791) (lf 4228341791)) (node (lf 1585337444088905808) (lf 1112467182413004808) (lf 1585337444088905808) (lf 1585337444088905808)) (node (lf 141304224751841) (lf 7231970438291049119770) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 13221568645) (lf 3522875) (lf 122060555403356) (lf 13221568645)) (node (lf 401453) (lf 1026927930309902400) (lf 401453) (lf 401453)) (node (lf 1925325) (lf 7379472340983537303592) (lf 1925325) (lf 1925325)) (node (lf 130307900350637) (lf 1112510066856788028) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 46731190509587) (lf 3187075) (lf 46731190509587) (lf 46731190509587)) (node (lf 1466515) (lf 1144037463741677664) (lf 1466515) (lf 1466515)) (node (lf 14295916693) (lf 9372062976718496792620) (lf 14295916693) (lf 14295916693)) (node (lf 7852433461) (lf 84671522357256) (lf 7852433461) (lf 7852433461))) (node (node (lf 10404369013426501156891) (lf 1080947482781679640) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1548349) (lf 95669054717996) (lf 1548349) (lf 1548349)) (node (lf 53332555816989) (lf 9298185939426093072448) (lf 53332555816989) (lf 53332555816989)) (node (lf 9445872513900345131228) (lf 8707863079980758712334) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 123158188507292) (lf 963877534184423468) (lf 123158188507292) (lf 123158188507292)) (node (lf 35738356260913) (lf 136354743648356) (lf 35738356260913) (lf 35738356260913)) (node (lf 1843409) (lf 9127223304) (lf 1843409) (lf 1843409)) (node (lf 3227907) (lf 8191345245313766752282) (lf 3227907) (lf 3227907)))) (node (node (node (lf 9740061028098481635332) (lf 3211591) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 3288719375) (lf 1008916280780783688) (lf 3288719375) (lf 3288719375)) (node (lf 15906480325) (lf 8412616109902717845544) (lf 15906480325) (lf 15906480325)) (node (lf 8657969261) (lf 1112510068198965328) (lf 8657969261) (lf 8657969261))) (node (node (lf 117110136348821) (lf 10604339230) (lf 117110136348821) (lf 117110136348821)) (node (lf 93696104730989123072213014) (lf 1135039056821846128) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 6376054807) (lf 8486511175887282241582) (lf 6376054807) (lf 6376054807)) (node (lf 2089207) (lf 8707745983091911983112) (lf 2089207) (lf 2089207))) (node (node (lf 51131384569883) (lf 954870333855924252) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723839311901) (lf 126455514972206) (lf 68723839311901) (lf 68723839311901)) (node (lf 139103322218701) (lf 9150593976835685220424) (lf 139103322218701) (lf 139103322218701)) (node (lf 1148555360443547838) (lf 8117360107336654782484) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 12148121733) (lf 1080971124630487086) (lf 12148121733) (lf 12148121733)) (node (lf 141300197728433) (lf 9298239960631389061144) (lf 141300197728433) (lf 141300197728433)) (node (lf 16443613413) (lf 882803943187972116) (lf 16443613413) (lf 16443613413)) (node (lf 3260685) (lf 8191291214212866113584) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 286727) (lf 3277083) (lf 129754989428796) (lf 286727)) (node (lf 15503581351) (lf 1116999922052169780) (lf 15503581351) (lf 15503581351)) (node (lf 8412670172895966150788) (lf 9150422815860589019164) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6912811049) (lf 936847139119169562) (lf 6912811049) (lf 6912811049))) (node (node (lf 17985536004) (lf 3178845) (lf 17985536004) (lf 17985536004)) (node (lf 62126769446957) (lf 1117009265149542484) (lf 62126769446957) (lf 62126769446957)) (node (lf 123709085573321) (lf 8486285994806401679404) (lf 123709085573321) (lf 123709085573321)) (node (lf 958547) (lf 17180917879) (lf 958547) (lf 958547))) (node (node (lf 1253401) (lf 15302418532) (lf 1253401) (lf 1253401)) (node (lf 4362543145) (lf 131951865233436) (lf 4362543145) (lf 4362543145)) (node (lf 15101141145) (lf 8265042163909842763828) (lf 15101141145) (lf 15101141145)) (node (lf 17114816699) (lf 81373390077966) (lf 17114816699) (lf 17114816699))) (node (node (lf 10551960982613777399830) (lf 1008913529518686238) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 139100905906333) (lf 123158187999296) (lf 139100905906333) (lf 139100905906333)) (node (lf 8265145767599913156766) (lf 8855473108646722584676) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 70926620958785) (lf 120956211920916) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 1597587) (lf 3391797) (lf 140750642741316) (lf 1597587)) (node (lf 828759099802173576) (lf 1135009370007896122) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 14027399365) (lf 9150611967044938924060) (lf 14027399365) (lf 14027399365)) (node (lf 1941613) (lf 990890336124108848) (lf 1941613) (lf 1941613))) (node (node (lf 1812127763) (lf 3482023) (lf 1812127763) (lf 1812127763)) (node (lf 1080961229026328744) (lf 1144031966183538774) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14698602707) (lf 8486403088396713525292) (lf 14698602707) (lf 14698602707)) (node (lf 1859763) (lf 7674512142180183867400) (lf 1859763) (lf 1859763))) (node (node (lf 10268876937) (lf 878300893584719896) (lf 10268876937) (lf 10268876937)) (node (lf 1531963) (lf 95668786282536) (lf 1531963) (lf 1531963)) (node (lf 14967087323) (lf 9150539925943575281722) (lf 14967087323) (lf 14967087323)) (node (lf 139105067180221) (lf 7674728318260832927758) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10671595673) (lf 1008898684836642856) (lf 10671595673) (lf 10671595673)) (node (lf 8523341855) (lf 123159664394326) (lf 8523341855) (lf 8523341855)) (node (lf 15101321425) (lf 806229004821676040) (lf 15101321425) (lf 15101321425)) (node (lf 141304224555201) (lf 103364428267546) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1105927) (lf 3375425) (lf 129757271130206) (lf 1105927)) (node (lf 892973) (lf 1080971125838446656) (lf 892973) (lf 892973)) (node (lf 1925327) (lf 7379508369780556333096) (lf 1925327) (lf 1925327)) (node (lf 139104396091565) (lf 936856486645727300) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 46732801155093) (lf 3416479) (lf 46732801155093) (lf 46732801155093)) (node (lf 93091568025198314593337364) (lf 1135032459752079460) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14832804037) (lf 8486313017503677579310) (lf 14832804037) (lf 14832804037)) (node (lf 16712114357) (lf 8117360100739585015816) (lf 16712114357) (lf 16712114357))) (node (node (lf 120409073901723) (lf 1135014318682636312) (lf 120409073901723) (lf 120409073901723)) (node (lf 68723839311931) (lf 109962706092076) (lf 68723839311931) (lf 68723839311931)) (node (lf 68725987057693) (lf 9298239982621621616704) (lf 68725987057693) (lf 68725987057693)) (node (lf 9335178535360133824700) (lf 9445795893325266255886) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1368227) (lf 1035935128222482476) (lf 1368227) (lf 1368227)) (node (lf 96718788228421268288241712) (lf 136354877866086) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 15504023779) (lf 1153057303420731400) (lf 15504023779) (lf 15504023779)) (node (lf 3416479) (lf 8707863086577828479002) (lf 3416479) (lf 3416479)))) (node (node (node (lf 9740205152083657170950) (lf 3195211) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 105015240155279) (lf 1080973871060746312) (lf 105015240155279) (lf 105015240155279)) (node (lf 663631) (lf 9371846801737359360040) (lf 663631) (lf 663631)) (node (lf 70926084186161) (lf 13960110160) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 7822230218758660702340) (lf 11543863340) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1515671) (lf 1135043458626453624) (lf 1515671) (lf 1515671)) (node (lf 1108007568553951382) (lf 9371972905825460846638) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 13872528070710259515448) (lf 8707800026287440527368) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 6241624093) (lf 1080949681804935196) (lf 6241624093) (lf 6241624093)) (node (lf 68723570745373) (lf 102266661453876) (lf 68723570745373) (lf 68723570745373)) (node (lf 8265136760400524181660) (lf 8855464086054305038408) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 70927023841377) (lf 8117414150532183326740) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 1026919682631073954) (lf 1144009972192886830) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 17248559289) (lf 7379454319987958022172) (lf 17248559289) (lf 17248559289)) (node (lf 1892455) (lf 990890334245060628) (lf 1892455) (lf 1892455)) (node (lf 3211535) (lf 8707854091473201627184) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1138821) (lf 3408159) (lf 8707800059272789360708) (lf 1138821)) (node (lf 26940786663433) (lf 1144021519816441908) (lf 26940786663433) (lf 26940786663433)) (node (lf 1468229558850879494) (lf 8486403079600620503068) (lf 1468229558850879494) (lf 1468229558850879494)) (node (lf 8121000009) (lf 1112511164086730778) (lf 8121000009) (lf 8121000009))) (node (node (lf 1215997190170861574) (lf 3318163) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 11216124835161333678120) (lf 1144030862913814612) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 8855446076609906966728) (lf 8264952087519248678956) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 2056437) (lf 6936615357632695353352) (lf 2056437) (lf 2056437))) (node (node (lf 1261038683667218452) (lf 16107724912) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 8120639529) (lf 92369580261406) (lf 8120639529) (lf 8120639529)) (node (lf 1008923978503880856) (lf 9298167918430513791028) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 2072701) (lf 7674539167076483022862) (lf 2072701) (lf 2072701))) (node (node (lf 12819095707) (lf 1116999920575774750) (lf 12819095707) (lf 12819095707)) (node (lf 9298023808194401632412) (lf 139650862661696) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 9371950412022486253726) (lf 9150666050922397696102) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 141304359002353) (lf 129752305074196) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 73733) (lf 3359031) (lf 9445723872015111913552) (lf 73733)) (node (lf 7181017123) (lf 900827140743299136) (lf 7181017123) (lf 7181017123)) (node (lf 114362699776136) (lf 9298239962830412316700) (lf 114362699776136) (lf 114362699776136)) (node (lf 68726792429613) (lf 12013928496) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 14161191059) (lf 3539315) (lf 14161191059) (lf 14161191059)) (node (lf 1466419) (lf 1035951072684589152) (lf 1466419) (lf 1466419)) (node (lf 46734814781461) (lf 9371954890327439704108) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389599349) (lf 81372987424776) (lf 8389599349) (lf 8389599349))) (node (node (lf 1515673) (lf 900827138058944536) (lf 1515673) (lf 1515673)) (node (lf 94905178124558541550665754) (lf 117659019165736) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14967070931) (lf 8265042170506912530496) (lf 14967070931) (lf 14967070931)) (node (lf 141304224719037) (lf 9445615749340171108366) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 15100797081) (lf 1080971124227833896) (lf 15100797081) (lf 15100797081)) (node (lf 17114341567) (lf 139652339056726) (lf 17114341567) (lf 17114341567)) (node (lf 17248821471) (lf 1112492471180820488) (lf 17248821471) (lf 17248821471)) (node (lf 9482770506747171700960) (lf 8707745992987516633114) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 9597689991) (lf 3547567) (lf 9597689991) (lf 9597689991)) (node (lf 7315365933) (lf 1135014321366990912) (lf 7315365933) (lf 7315365933)) (node (lf 1925339) (lf 7379562412976084877352) (lf 1925339) (lf 1925339)) (node (lf 139104127393965) (lf 1062957276212330564) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 83418980840614172431630340) (lf 3383707) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12685058197) (lf 1080990367493259366) (lf 12685058197) (lf 12685058197)) (node (lf 14295802005) (lf 8486367060699206123566) (lf 14295802005) (lf 14295802005)) (node (lf 16443547861) (lf 7231970428395444469768) (lf 16443547861) (lf 16443547861))) (node (node (lf 8043618171440365453450) (lf 774704907143184412) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 33539064438813) (lf 125355869110316) (lf 33539064438813) (lf 33539064438813)) (node (lf 12839492374438441861148) (lf 9372081002112122585152) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 115457138711704186634616894) (lf 7674539170375017906196) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 15369314467) (lf 1135001673426501676) (lf 15369314467) (lf 15369314467)) (node (lf 11806492703664571351088) (lf 138555109113976) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 1876069) (lf 936847138313863182) (lf 1876069) (lf 1876069)) (node (lf 3178761) (lf 8707709976285125509168) (lf 3178761) (lf 3178761)))) (node (node (node (lf 92919001325701) (lf 3178833) (lf 92919001325701) (lf 92919001325701)) (node (lf 104465417232526) (lf 1135017070347386952) (lf 104465417232526) (lf 104465417232526)) (node (lf 647183) (lf 8855446054063609479208) (lf 647183) (lf 647183)) (node (lf 7583965233) (lf 14764703795) (lf 7583965233) (lf 7583965233))) (node (node (lf 2080579607) (lf 13087703092) (lf 2080579607) (lf 2080579607)) (node (lf 1466519) (lf 1144052856904466556) (lf 1466519) (lf 1466519)) (node (lf 14430150809) (lf 7084387492795500675124) (lf 14430150809) (lf 14430150809)) (node (lf 1153058410315284664) (lf 8707854069482969071624) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14832345243) (lf 1135014318951071772) (lf 14832345243) (lf 14832345243)) (node (lf 139101174472891) (lf 131953475846196) (lf 139101174472891) (lf 139101174472891)) (node (lf 9298167940976408625308) (lf 9371981927318366765128) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 70927023808577) (lf 8117450179329202356244) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 1026919682631073924) (lf 900818890849321012) (lf 1026919682631073924) (lf 1026919682631073924)) (node (lf 1728707) (lf 9150341751067296202780) (lf 1728707) (lf 1728707)) (node (lf 135255434215590) (lf 1112518860265586708) (lf 135255434215590) (lf 135255434215590)) (node (lf 3358995) (lf 129754184122416) (lf 3358995) (lf 3358995))))) (node (node (node (node (lf 1138823) (lf 3506473) (lf 8707854102468317904964) (lf 1138823)) (node (lf 10920724719606218145800) (lf 900827140340645946) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 4899512329) (lf 8855392004271011168284) (lf 4899512329) (lf 4899512329)) (node (lf 8121098281) (lf 12013748250) (lf 8121098281) (lf 8121098281))) (node (node (lf 9961593105864873598982) (lf 3514795) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 132503030849705) (lf 1026938375871692886) (lf 132503030849705) (lf 132503030849705)) (node (lf 1080987069898670280) (lf 8855274919476792344620) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 2056439) (lf 8190993954647226564616) (lf 2056439) (lf 2056439))) (node (node (lf 10268893333) (lf 16913031292) (lf 10268893333) (lf 10268893333)) (node (lf 12416622745) (lf 117658348077086) (lf 12416622745) (lf 12416622745)) (node (lf 1117015867118911640) (lf 7896071256936496496698) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 70926889361469) (lf 7674638246268285353998) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 12819095695) (lf 878296496611885096) (lf 12819095695) (lf 12819095695)) (node (lf 4362592315) (lf 126457259802696) (lf 4362592315) (lf 4362592315)) (node (lf 70925010329681) (lf 9372081028500401651824) (lf 70925010329681) (lf 70925010329681)) (node (lf 141304358969537) (lf 7674638252865355120666) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 565253) (lf 3359035) (lf 129756331606096) (lf 565253)) (node (lf 1342130966965370924) (lf 963877535526600768) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 181426532859982) (lf 9150539910550412492830) (lf 181426532859982) (lf 181426532859982)) (node (lf 13429788193594314358828) (lf 882808885621522483) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 7748434236364146507923) (lf 3424633) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 417811) (lf 1117015865977405536) (lf 417811) (lf 417811)) (node (lf 12544308438262509879364) (lf 9150666019036560490540) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 8389566565) (lf 7674539163777948139528) (lf 8389566565) (lf 8389566565))) (node (node (lf 50029859676187) (lf 1008913529116033048) (lf 50029859676187) (lf 50029859676187)) (node (lf 1126004373065261234) (lf 131952670539816) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 16846119067) (lf 8855446067257749012544) (lf 16846119067) (lf 16846119067)) (node (lf 139104664527069) (lf 114358739402766) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 15101075609) (lf 1144006673658003496) (lf 15101075609) (lf 15101075609)) (node (lf 12819226783) (lf 138553498501216) (lf 12819226783) (lf 12819226783)) (node (lf 141302345474257) (lf 1112503466297262088) (lf 141302345474257) (lf 141302345474257)) (node (lf 9482770504547611443392) (lf 8191291202118238208026) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 11208351879) (lf 3260741) (lf 11208351879) (lf 11208351879)) (node (lf 15906349229) (lf 954873085252239432) (lf 15906349229) (lf 15906349229)) (node (lf 14027432133) (lf 9150449844055423057960) (lf 14027432133) (lf 14027432133)) (node (lf 9298240007368015970476) (lf 16577495108) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 99516339658901) (lf 10201686040) (lf 99516339658901) (lf 99516339658901)) (node (lf 9002857885867424759956) (lf 1144040758518464614) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134705007206549) (lf 9150485876150976970798) (lf 134705007206549) (lf 134705007206549)) (node (lf 1040503) (lf 9445579717244617195528) (lf 1040503) (lf 1040503))) (node (node (lf 33537051025429) (lf 878304192388087836) (lf 33537051025429) (lf 33537051025429)) (node (lf 35738221977629) (lf 139649520484396) (lf 35738221977629) (lf 35738221977629)) (node (lf 121510733455517) (lf 9298113886230101524552) (lf 121510733455517) (lf 121510733455517)) (node (lf 1153061709118619870) (lf 84672327663636) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 15369347241) (lf 954870335063883822) (lf 15369347241) (lf 15369347241)) (node (lf 17248559295) (lf 8855211858086892765208) (lf 17248559295) (lf 17248559295)) (node (lf 130307497681093) (lf 9529876494) (lf 130307497681093) (lf 130307497681093)) (node (lf 3326217) (lf 8707746005082144538672) (lf 3326217) (lf 3326217)))) (node (node (node (lf 900812293645844612) (lf 3342673) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 26941189365801) (lf 963886881576763476) (lf 26941189365801) (lf 26941189365801)) (node (lf 14966972559) (lf 8855464068462118993960) (lf 14966972559) (lf 14966972559)) (node (lf 132507057660081) (lf 14899634270) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10671562903) (lf 13422911560) (lf 10671562903) (lf 10671562903)) (node (lf 1368215) (lf 94568469331996) (lf 1368215) (lf 1368215)) (node (lf 14430052505) (lf 8855274923874838855732) (lf 14430052505) (lf 14430052505)) (node (lf 8389615675) (lf 122054918258696) (lf 8389615675) (lf 8389615675))) (node (node (lf 12684861589) (lf 878297595452440606) (lf 12684861589) (lf 12684861589)) (node (lf 106115557138605) (lf 117660227125306) (lf 106115557138605) (lf 106115557138605)) (node (lf 69825498701855) (lf 9298185957018279116896) (lf 69825498701855) (lf 69825498701855)) (node (lf 70926889590897) (lf 9445615752638705991700) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 6912598055) (lf 963877534721294388) (lf 6912598055) (lf 6912598055)) (node (lf 1459221260487163973) (lf 7379472334386467536924) (lf 1459221260487163973) (lf 1459221260487163973)) (node (lf 8121016421) (lf 16577101844) (lf 8121016421) (lf 8121016421)) (node (lf 3375385) (lf 8707746011679214305340) (lf 3375385) (lf 3375385)))))) (node (node (node (node (node (lf 155653) (lf 3162395) (lf 120958896275516) (lf 155653)) (node (lf 11745419427) (lf 1035926879670681652) (lf 11745419427) (lf 11745419427)) (node (lf 7822338331541218279556) (lf 7084360458003596869660) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7584145449) (lf 1112492472388780058) (lf 7584145449) (lf 7584145449))) (node (node (lf 1269899) (lf 3424599) (lf 1269899) (lf 1269899)) (node (lf 62126769446959) (lf 1035944475614822484) (lf 62126769446959) (lf 62126769446959)) (node (lf 1513271052884099144) (lf 9150666016837537234984) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 140753663295664) (lf 16577822828) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 14429708439) (lf 15033524320) (lf 14429708439) (lf 14429708439)) (node (lf 3825639465) (lf 117658213859356) (lf 3825639465) (lf 3825639465)) (node (lf 14295834777) (lf 8486367063997741006900) (lf 14295834777) (lf 14295834777)) (node (lf 16980598971) (lf 7231790287708884205582) (lf 16980598971) (lf 16980598971))) (node (node (lf 1302559) (lf 900806796221415454) (lf 1302559) (lf 1302559)) (node (lf 139101174472861) (lf 138550948364346) (lf 139101174472861) (lf 139101174472861)) (node (lf 140202833862815) (lf 9298276029010826690656) (lf 140202833862815) (lf 140202833862815)) (node (lf 70926889394241) (lf 9445669795834234535956) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 1335435) (lf 3211569) (lf 9445732872617296904260) (lf 1335435)) (node (lf 11879653513) (lf 1080971125435793466) (lf 11879653513) (lf 11879653513)) (node (lf 44535120437257) (lf 9371954881531346681884) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906726115) (lf 882803945067020336) (lf 15906726115) (lf 15906726115))) (node (node (lf 7600842271574514024582) (lf 3309933) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 132504104607913) (lf 1135024763170685014) (lf 132504104607913) (lf 132504104607913)) (node (lf 14430150867) (lf 9298023798844391161900) (lf 14430150867) (lf 14430150867)) (node (lf 2056403) (lf 6493920521460625080328) (lf 2056403) (lf 2056403))) (node (node (lf 12416393365) (lf 878296495538143256) (lf 12416393365) (lf 12416393365)) (node (lf 12416524441) (lf 138549069316126) (lf 12416524441) (lf 12416524441)) (node (lf 6376087579) (lf 9298059835337991585850) (lf 6376087579) (lf 6376087579)) (node (lf 141304224768221) (lf 8117414147233648443406) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 122606218076303) (lf 900827139132686376) (lf 122606218076303) (lf 122606218076303)) (node (lf 8523341883) (lf 123159530176596) (lf 8523341883) (lf 8523341883)) (node (lf 15101321437) (lf 806225706286743560) (lf 15101321437) (lf 15101321437)) (node (lf 141304224751809) (lf 8117414153830718210074) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 1220741) (lf 3178813) (lf 9445732885811436437596) (lf 1220741)) (node (lf 7315267629) (lf 1035933476740448320) (lf 7315267629) (lf 7315267629)) (node (lf 1679499) (lf 8486276985408123666472) (lf 1679499) (lf 1679499)) (node (lf 139104127639725) (lf 1062952874139287612) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 29139004497941) (lf 3219847) (lf 29139004497941) (lf 29139004497941)) (node (lf 1482805) (lf 1035953271707844708) (lf 1482805) (lf 1482805)) (node (lf 121510330785989) (lf 9372080991117006307372) (lf 121510330785989) (lf 121510330785989)) (node (lf 16980582645) (lf 6936768480020026228744) (lf 16980582645) (lf 16980582645))) (node (node (lf 10404369013426366930962) (lf 1080971123154092056) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 35738222026805) (lf 98967589650476) (lf 35738222026805) (lf 35738222026805)) (node (lf 68725718605853) (lf 8855473088855513284672) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445872513900345131196) (lf 122055320911886) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 123158188507288) (lf 1008900883859898412) (lf 123158188507288) (lf 123158188507288)) (node (lf 35738222010417) (lf 138553766936676) (lf 35738222010417) (lf 35738222010417)) (node (lf 2105569) (lf 12013600776) (lf 2105569) (lf 2105569)) (node (lf 3252619) (lf 8707854079378573721626) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9740205143286557491204) (lf 3227975) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 26941189316623) (lf 1026930679290298440) (lf 26941189316623) (lf 26941189316623)) (node (lf 15906611405) (lf 8486403086197690269736) (lf 15906611405) (lf 15906611405)) (node (lf 7584194641) (lf 1062963873282097232) (lf 7584194641) (lf 7584194641))) (node (node (lf 6641530511650192507012) (lf 13087522846) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1515699) (lf 1135039060579942512) (lf 1515699) (lf 1515699)) (node (lf 12618104422856248672278) (lf 8486529190285791756334) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2023655) (lf 107761266884616) (lf 2023655) (lf 2023655))) (node (node (lf 4093878293) (lf 963877533110681628) (lf 4093878293) (lf 4093878293)) (node (lf 33538661785629) (lf 131953073193006) (lf 33538661785629) (lf 33538661785629)) (node (lf 139103322218653) (lf 9298167929425630068808) (lf 139103322218653) (lf 139103322218653)) (node (lf 2105473) (lf 8707655917696434176020) (lf 2105473) (lf 2105473))) (node (node (lf 15369412781) (lf 1116999921649516590) (lf 15369412781) (lf 15369412781)) (node (lf 17248559293) (lf 7895918118056491204636) (lf 17248559293) (lf 17248559293)) (node (lf 15906676933) (lf 1112496870032703508) (lf 15906676933) (lf 15906676933)) (node (lf 3293453) (lf 8707800048277673082928) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 286739) (lf 3293467) (lf 140750105870396) (lf 286739)) (node (lf 15503515783) (lf 1135006071473012788) (lf 15503515783) (lf 15503515783)) (node (lf 6912925769) (lf 8855301932278463594524) (lf 6912925769) (lf 6912925769)) (node (lf 8121098341) (lf 1112503467505221658) (lf 8121098341) (lf 8121098341))) (node (node (lf 17985536028) (lf 3195229) (lf 17985536028) (lf 17985536028)) (node (lf 62126769446953) (lf 1117009268907638868) (lf 62126769446953) (lf 62126769446953)) (node (lf 123709085556937) (lf 9150368781461153497132) (lf 123709085556937) (lf 123709085556937)) (node (lf 1007699) (lf 17181892736) (lf 1007699) (lf 1007699))) (node (node (lf 13745439023113) (lf 15436177510) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362543129) (lf 136349911810076) (lf 4362543129) (lf 4362543129)) (node (lf 16711950489) (lf 8486403092794760036404) (lf 16711950489) (lf 16711950489)) (node (lf 16846250171) (lf 6493947546356924235790) (lf 16846250171) (lf 16846250171))) (node (node (lf 10551960982613777367054) (lf 1035914785042776094) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 7084401006900703232156) (lf 131954281152576) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 9371954918371161194654) (lf 9150621013826612281444) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 70926084087873) (lf 9445723839029763080212) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 1597603) (lf 3473717) (lf 8191345275000580702288) (lf 1597603)) (node (lf 3154485283) (lf 1144016569262653498) (lf 3154485283) (lf 3154485283)) (node (lf 114912455598217) (lf 8855473069064303984668) (lf 114912455598217) (lf 114912455598217)) (node (lf 68726792478821) (lf 999897535378866224) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 82814444134824463330082835) (lf 3359091) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1080969475564880044) (lf 1026943869671735392) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14430134419) (lf 8855337969871575646252) (lf 14430134419) (lf 14430134419)) (node (lf 1728691) (lf 8117233999950018412552) (lf 1728691) (lf 1728691))) (node (node (lf 12416393365) (lf 878304192119652376) (lf 12416393365) (lf 12416393365)) (node (lf 4094124059) (lf 102265856147496) (lf 4094124059) (lf 4094124059)) (node (lf 14832853203) (lf 9298122885732774887482) (lf 14832853203) (lf 14832853203)) (node (lf 139105067049149) (lf 8117450176030667472910) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 12953313437) (lf 1008913530189774888) (lf 12953313437) (lf 12953313437)) (node (lf 12953575611) (lf 131955757547606) (lf 12953575611) (lf 12953575611)) (node (lf 17248821471) (lf 1112473779482869768) (lf 17248821471) (lf 17248821471)) (node (lf 141303956250849) (lf 7674728324857902694426) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 1006706695) (lf 3408193) (lf 140752387571806) (lf 1006706695)) (node (lf 4094042157) (lf 1116998270033264704) (lf 4094042157) (lf 4094042157)) (node (lf 1695883) (lf 8486313014205142695976) (lf 1695883) (lf 1695883)) (node (lf 139104127590605) (lf 1112503470323793988) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 46732801187861) (lf 3441021) (lf 46732801187861) (lf 46732801187861)) (node (lf 11363716797751741530132) (lf 1135032463510175844) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 16443482325) (lf 7379562416274619760686) (lf 16443482325) (lf 16443482325)) (node (lf 16980549861) (lf 8191147077034557440008) (lf 16980549861) (lf 16980549861))) (node (node (lf 6862900449933387776138) (lf 1143997877564981272) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 33539064504365) (lf 116559775957036) (lf 33539064504365) (lf 33539064504365)) (node (lf 68725718556701) (lf 9372026958916594040896) (lf 68725718556701) (lf 68725718556701)) (node (lf 9445872510601273245884) (lf 140747018862606) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1859747) (lf 1080971124496269356) (lf 1859747) (lf 1859747)) (node (lf 11806492703664705601592) (lf 136355548954736) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15772459235) (lf 806229005224329230) (lf 15772459235) (lf 15772459235)) (node (lf 3514795) (lf 122056126218266) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9740205152083657170948) (lf 3260747) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 855780697969049742) (lf 1080973874818842696) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 6376005711) (lf 8486466136592473571368) (lf 6376005711) (lf 6376005711)) (node (lf 62129722499121) (lf 13959618640) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 7822230220957683957892) (lf 13087637548) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 2023609) (lf 1144050654123114616) (lf 2023609) (lf 2023609)) (node (lf 15101255893) (lf 9150620984139798331438) (lf 15101255893) (lf 15101255893)) (node (lf 17249018101) (lf 114358336749576) (lf 17249018101) (lf 17249018101))) (node (node (lf 10478164998020038606868) (lf 1080971123422527516) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 95509714816837451367415836) (lf 105565196386356) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 9298167940976811344028) (lf 9150611991234194735176) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 70927023841345) (lf 8707709960891962720276) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 1026915284316078212) (lf 878304193998700596) (lf 1026915284316078212) (lf 1026915284316078212)) (node (lf 17248559281) (lf 8412471988117571960860) (lf 17248559281) (lf 17248559281)) (node (lf 843815) (lf 1112510064172433428) (lf 843815) (lf 843815)) (node (lf 3244303) (lf 120958090969136) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1204357) (lf 3440927) (lf 114362363281476) (lf 1204357)) (node (lf 2751782921) (lf 864793392365174842) (lf 2751782921) (lf 2751782921)) (node (lf 1646665) (lf 8855337961075482624028) (lf 1646665) (lf 1646665)) (node (lf 8120999977) (lf 1062947928685772826) (lf 8120999977) (lf 8120999977))) (node (node (lf 1216014782356905990) (lf 3375457) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 11216124835161333661736) (lf 1144030866671910996) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1008921229322191048) (lf 8855247897879028072492) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2007267) (lf 7231763262812585050120) (lf 2007267) (lf 2007267))) (node (node (lf 10330428896601853558792) (lf 16644137080) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 8120639513) (lf 94568603549726) (lf 8120639513) (lf 8120639513)) (node (lf 1117015867253227672) (lf 8855473082258443518004) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 70926889607277) (lf 8707556835206096961550) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 14966579355) (lf 1134993976845107230) (lf 14966579355) (lf 14966579355)) (node (lf 9298010295745849426076) (lf 117661166649416) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1843297) (lf 9372026979807314968678) (lf 1843297) (lf 1843297)) (node (lf 141304359002337) (lf 9445795896623801139220) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1409359877) (lf 3408183) (lf 8707863116264642429008) (lf 1409359877)) (node (lf 7181131821) (lf 954868683447631936) (lf 7181131821) (lf 7181131821)) (node (lf 745551) (lf 9372026939125384740892) (lf 745551) (lf 745551)) (node (lf 13429734148749317144620) (lf 11812134960) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 10403111059) (lf 3252619) (lf 10403111059) (lf 10403111059)) (node (lf 434227) (lf 1080987065200279648) (lf 434227) (lf 434227)) (node (lf 64327672045637) (lf 8855464070661142249516) (lf 64327672045637) (lf 64327672045637)) (node (lf 8121131109) (lf 6493947543058389352456) (lf 8121131109) (lf 8121131109))) (node (node (lf 12416393353) (lf 954870333587488792) (lf 12416393353) (lf 12416393353)) (node (lf 105016045559963) (lf 123156577386536) (lf 105016045559963) (lf 105016045559963)) (node (lf 16846151899) (lf 8486403099391829803072) (lf 16846151899) (lf 16846151899)) (node (lf 141304224653533) (lf 8117504219226196017166) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 15101075615) (lf 1116999921246863400) (lf 15101075615) (lf 15101075615)) (node (lf 12819325103) (lf 125359358771296) (lf 12819325103) (lf 12819325103)) (node (lf 15101305041) (lf 882803942382665736) (lf 15101305041) (lf 15101305041)) (node (lf 9482770506747171700928) (lf 107762474844186) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 10134560903) (lf 3178821) (lf 10134560903) (lf 10134560903)) (node (lf 12685025453) (lf 1144019867797536832) (lf 12685025453) (lf 12685025453)) (node (lf 1794187) (lf 8265006128515753967656) (lf 1794187) (lf 1794187)) (node (lf 9298240007368016167116) (lf 13153894451) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 83418980840616371454885892) (lf 3441023) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 16443220149) (lf 1117019164512288870) (lf 16443220149) (lf 16443220149)) (node (lf 16443416725) (lf 8265042160611307880494) (lf 16443416725) (lf 16443416725)) (node (lf 16443547829) (lf 8117414143935113560072) (lf 16443547829) (lf 16443547829))) (node (node (lf 8043618172539877081226) (lf 878296495806578716) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 68723570860077) (lf 131952938975276) (lf 68723570860077) (lf 68723570860077)) (node (lf 12839492372788973043740) (lf 8265096218100487585864) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 141304358985951) (lf 8117261028144852451348) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 12148121763) (lf 1135014320024813612) (lf 12148121763) (lf 12148121763)) (node (lf 12953575613) (lf 139654620758136) (lf 12953575613) (lf 12953575613)) (node (lf 6778806341) (lf 1112503466699915278) (lf 6778806341) (lf 6778806341)) (node (lf 3211529) (lf 103365904662576) (lf 3211529) (lf 3211529)))) (node (node (node (lf 110512261243017) (lf 3211601) (lf 110512261243017) (lf 110512261243017)) (node (lf 855780697969049742) (lf 1144024265844047944) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 6375989263) (lf 9298167911833444024360) (lf 6375989263) (lf 6375989263)) (node (lf 70926083956785) (lf 14765416540) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 5838675991) (lf 13087752250) (lf 5838675991) (lf 5838675991)) (node (lf 1564839) (lf 131951596797976) (lf 1564839) (lf 1564839)) (node (lf 15101255881) (lf 7379535397975390371892) (lf 15101255881) (lf 15101255881)) (node (lf 2056315) (lf 120955406614536) (lf 2056315) (lf 2056315))) (node (node (lf 103914386186389) (lf 1144000076588236828) (lf 103914386186389) (lf 103914386186389)) (node (lf 139100906021045) (lf 138550545711156) (lf 139100906021045) (lf 139100906021045)) (node (lf 1826911) (lf 9150666034429723279432) (lf 1826911) (lf 1826911)) (node (lf 70927023743073) (lf 8191237155624174780436) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 1368103) (lf 900827139937992756) (lf 1368103) (lf 1368103)) (node (lf 1859779) (lf 6641602571436743295004) (lf 1859779) (lf 1859779)) (node (lf 16510673062) (lf 9932529684) (lf 16510673062) (lf 16510673062)) (node (lf 3391763) (lf 140749300564016) (lf 3391763) (lf 3391763))))) (node (node (node (node (lf 1204359) (lf 3162411) (lf 120959433146436) (lf 1204359)) (node (lf 11879653543) (lf 954865384912748602) (lf 11879653543) (lf 11879653543)) (node (lf 663625) (lf 8265105201110486532124) (lf 663625) (lf 663625)) (node (lf 7583899689) (lf 10335739930) (lf 7583899689) (lf 7583899689))) (node (node (lf 783713206178758790) (lf 3539297) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 132504104607919) (lf 1035945571368353878) (lf 132504104607919) (lf 132504104607919)) (node (lf 1080987069898653896) (lf 9297996777246626889772) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 2023651) (lf 8707502788712033533960) (lf 2023651) (lf 2023651))) (node (node (lf 84122774184073) (lf 17046790270) (lf 84122774184073) (lf 84122774184073)) (node (lf 16711622837) (lf 123155906297886) (lf 16711622837) (lf 16711622837)) (node (lf 1794139) (lf 8265006138411358617658) (lf 1794139) (lf 1794139)) (node (lf 68726792364093) (lf 8117360104038119899150) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14966579343) (lf 810740301231980584) (lf 14966579343) (lf 14966579343)) (node (lf 4362592303) (lf 131954818023496) (lf 4362592303) (lf 4362592303)) (node (lf 70925010313297) (lf 9372081032898448162936) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304358904001) (lf 8117360110635189665818) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 4630683653) (lf 3391803) (lf 9445795929609149972560) (lf 4630683653)) (node (lf 1342130966965354530) (lf 1008911878976176192) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 1695949) (lf 6641602578033813061672) (lf 1695949) (lf 1695949)) (node (lf 132507057873125) (lf 882808893070671932) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 1220629) (lf 3449251) (lf 1220629) (lf 1220629)) (node (lf 1482931) (lf 1135030260728823904) (lf 1482931) (lf 1482931)) (node (lf 12544308438262509879316) (lf 9298239971626505338924) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8389566549) (lf 8117261021547782684680) (lf 8389566549) (lf 8389566549))) (node (node (lf 50031738724379) (lf 1026927927625547800) (lf 50031738724379) (lf 50031738724379)) (node (lf 9224227824150620029082) (lf 136350717116456) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956933029675162) (lf 9150593972437638709312) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139104664527037) (lf 9445669792535699652622) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 105563720745112) (lf 878304193461829676) (lf 105563720745112) (lf 105563720745112)) (node (lf 17114325167) (lf 139653010145376) (lf 17114325167) (lf 17114325167)) (node (lf 15101305041) (lf 990890333439754248) (lf 15101305041) (lf 15101305041)) (node (lf 9482761497348356702400) (lf 8707800036183045177370) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 747680011046158471) (lf 3293509) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 129754989985965) (lf 963880280748900424) (lf 129754989985965) (lf 129754989985965)) (node (lf 14832771277) (lf 9371810772940340330536) (lf 14832771277) (lf 14832771277)) (node (lf 9298226494919463764140) (lf 1153057307447263300) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 117108525703317) (lf 13087473688) (lf 117108525703317) (lf 117108525703317)) (node (lf 516153) (lf 1144040762276560998) (lf 516153) (lf 516153)) (node (lf 134704470204565) (lf 9298059828740921819182) (lf 134704470204565) (lf 134704470204565)) (node (lf 974951) (lf 7674728314962298044424) (lf 974951) (lf 974951))) (node (node (lf 51129237069845) (lf 878307490923020316) (lf 51129237069845) (lf 51129237069845)) (node (lf 68723839311925) (lf 105564793733166) (lf 68723839311925) (lf 68723839311925)) (node (lf 139103053766813) (lf 9371909869724328706120) (lf 139103053766813) (lf 139103053766813)) (node (lf 1153061709118619838) (lf 9445426601454356086804) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 12148088965) (lf 963865987097739310) (lf 12148088965) (lf 12148088965)) (node (lf 106115557171377) (lf 7379508360984463310872) (lf 106115557171377) (lf 106115557171377)) (node (lf 15906676963) (lf 12013649934) (lf 15906676963) (lf 15906676963)) (node (lf 3178765) (lf 107763951239216) (lf 3178765) (lf 3178765)))) (node (node (node (lf 7379454317793297612932) (lf 3391829) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 35737416622125) (lf 1008922874092453972) (lf 35737416622125) (lf 35737416622125)) (node (lf 122059751022734) (lf 9150611973642008690728) (lf 122059751022734) (lf 122059751022734)) (node (lf 141303419117745) (lf 14899142750) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 14429659287) (lf 13423370312) (lf 14429659287) (lf 14429659287)) (node (lf 2023591) (lf 102265050841116) (lf 2023591) (lf 2023591)) (node (lf 15101239497) (lf 9297996781644673400884) (lf 15101239497) (lf 15101239497)) (node (lf 8523833403) (lf 9445732839631948070920) (lf 8523833403) (lf 8523833403))) (node (node (lf 14832345237) (lf 810734803673841694) (lf 14832345237) (lf 14832345237)) (node (lf 106115557138589) (lf 123157785346106) (lf 106115557138589) (lf 106115557138589)) (node (lf 52232909938719) (lf 8855473106447699329120) (lf 52232909938719) (lf 52232909938719)) (node (lf 70926889590881) (lf 8117504222524730900500) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 11342766243) (lf 1008905281906409524) (lf 11342766243) (lf 11342766243)) (node (lf 1459212463588810756) (lf 8264916049926136627228) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 6913040457) (lf 1153019920830693396) (lf 6913040457) (lf 6913040457)) (node (lf 3408153) (lf 107764756545596) (lf 3408153) (lf 3408153)))))) (node (node (node (node (node (lf 286725) (lf 3195163) (lf 8707863105269526151228) (lf 286725)) (node (lf 15503515811) (lf 1080971125033140276) (lf 15503515811) (lf 15503515811)) (node (lf 8412634141899923931268) (lf 7379508363183486566428) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8121016393) (lf 882803943590625306) (lf 8121016393) (lf 8121016393))) (node (node (lf 3020136453) (lf 3490135) (lf 3020136453) (lf 3020136453)) (node (lf 35737416605737) (lf 1080980468130512980) (lf 35737416605737) (lf 35737416605737)) (node (lf 1513271053890756686) (lf 9372026945722454507560) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 1153054011597390000) (lf 17180917811) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 14429642887) (lf 15033983072) (lf 14429642887) (lf 14429642887)) (node (lf 3825639449) (lf 123155772080156) (lf 3825639449) (lf 3825639449)) (node (lf 16711852185) (lf 8855301945472603127860) (lf 16711852185) (lf 16711852185)) (node (lf 17114816747) (lf 7674512145478718750734) (lf 17114816747) (lf 17114816747))) (node (node (lf 34636696870927) (lf 954849991749959710) (lf 34636696870927) (lf 34636696870927)) (node (lf 103915996946589) (lf 139650460008506) (lf 103915996946589) (lf 103915996946589)) (node (lf 140202699579551) (lf 9372063005305799114848) (lf 140202699579551) (lf 140202699579551)) (node (lf 70926621089889) (lf 8191345242015231868948) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 1597579) (lf 3309873) (lf 129755526299716) (lf 1597579)) (node (lf 12416524425) (lf 1116994971498381370) (lf 12416524425) (lf 12416524425)) (node (lf 4899512329) (lf 8486529180390187106332) (lf 4899512329) (lf 4899512329)) (node (lf 16846266603) (lf 1112496871911751728) (lf 16846266603) (lf 16846266603))) (node (node (lf 1204243) (lf 3342701) (lf 1204243) (lf 1204243)) (node (lf 864788446912544936) (lf 1135024766928781398) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14698586323) (lf 9371810775139363586092) (lf 14698586323) (lf 14698586323)) (node (lf 2056371) (lf 6936642379230459625480) (lf 2056371) (lf 2056371))) (node (node (lf 1253525) (lf 878297595049787416) (lf 1253525) (lf 1253525)) (node (lf 16711622825) (lf 139648580960286) (lf 16711622825) (lf 16711622825)) (node (lf 6107586587) (lf 8412670162993851039802) (lf 6107586587) (lf 6107586587)) (node (lf 141304224768189) (lf 8707709957593427836942) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 122606218043535) (lf 954855489308098600) (lf 122606218043535) (lf 122606218043535)) (node (lf 4228243487) (lf 131955623329876) (lf 4228243487) (lf 4228243487)) (node (lf 123710025212113) (lf 666607519627640840) (lf 123710025212113) (lf 123710025212113)) (node (lf 141304224686305) (lf 8191201130125690634266) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 13221666949) (lf 3277117) (lf 129757136912476) (lf 13221666949)) (node (lf 499757) (lf 1035935129564659776) (lf 499757) (lf 499757)) (node (lf 1695939) (lf 8855211866882985787432) (lf 1695939) (lf 1695939)) (node (lf 139104396091621) (lf 12616958003) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 46731190542357) (lf 3375485) (lf 46731190542357) (lf 46731190542357)) (node (lf 64325255864341) (lf 1080989267981631588) (lf 64325255864341) (lf 64325255864341)) (node (lf 121510330785941) (lf 7379508373079091216430) (lf 121510330785941) (lf 121510330785941)) (node (lf 16712114405) (lf 7231916385199915925512) (lf 16712114405) (lf 16712114405))) (node (node (lf 10404369013426501148690) (lf 1116999920173121560) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 35738222026797) (lf 102266124582956) (lf 35738222026797) (lf 35738222026797)) (node (lf 68725987057749) (lf 9298194946625347829824) (lf 68725987057749) (lf 68725987057749)) (node (lf 9445872513900345000124) (lf 9445732842930482954254) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 123158188490904) (lf 1008913530458210348) (lf 123158188490904) (lf 123158188490904)) (node (lf 70922862567473) (lf 139653278580836) (lf 70922862567473) (lf 70922862567473)) (node (lf 17248821457) (lf 16577003528) (lf 17248821457) (lf 17248821457)) (node (lf 3318163) (lf 120956614574106) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9740205152082650513412) (lf 3342663) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 4228243471) (lf 1035937874786959432) (lf 4228243471) (lf 4228243471)) (node (lf 1062970472298815684) (lf 8855337967672552390696) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 7584194609) (lf 1112518864292118608) (lf 7584194609) (lf 7584194609))) (node (node (lf 7822122132367603810436) (lf 11275427880) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1564857) (lf 1144046256076603504) (lf 1564857) (lf 1564857)) (node (lf 14967038163) (lf 9150611976940543574062) (lf 14967038163) (lf 14967038163)) (node (lf 2023639) (lf 9445615746041636225032) (lf 2023639) (lf 2023639))) (node (node (lf 6241361941) (lf 1008913529384468508) (lf 6241361941) (lf 6241361941)) (node (lf 68723570810925) (lf 136351119769646) (lf 68723570810925) (lf 68723570810925)) (node (lf 139103053717661) (lf 9371954905720602493000) (lf 139103053717661) (lf 139103053717661)) (node (lf 70927023841401) (lf 96766955749396) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 15369412741) (lf 1135002772938129454) (lf 15369412741) (lf 15369412741)) (node (lf 12953526449) (lf 8264852999531353325596) (lf 12953526449) (lf 12953526449)) (node (lf 16443547845) (lf 936847138716516372) (lf 16443547845) (lf 16443547845)) (node (lf 3326221) (lf 114361021104176) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1161947396767268868) (lf 3326235) (lf 8117504248913009967172) (lf 1161947396767268868)) (node (lf 8486285992611741450374) (lf 1135014320561684532) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1468229559387799624) (lf 7822320292945868685340) (lf 1468229559387799624) (lf 1468229559387799624)) (node (lf 7584129097) (lf 990890334647713818) (lf 7584129097) (lf 7584129097))) (node (node (lf 147337511141380) (lf 3277149) (lf 147337511141380) (lf 147337511141380)) (node (lf 11216124826914795126824) (lf 1135023663659057236) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 132505178579145) (lf 6862999537914772619308) (lf 132505178579145) (lf 132505178579145)) (node (lf 111830139851395718072385586) (lf 5460875831733246869512) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 31337759285257) (lf 15436636262) (lf 31337759285257) (lf 31337759285257)) (node (lf 8120705081) (lf 138548935098396) (lf 8120705081) (lf 8120705081)) (node (lf 16711753881) (lf 8855337974269622157364) (lf 16711753881) (lf 16711753881)) (node (lf 16846119099) (lf 6936669404126758780942) (lf 16846119099) (lf 16846119099))) (node (node (lf 10671579287) (lf 1080971123556745246) (lf 10671579287) (lf 10671579287)) (node (lf 9298023808194401697964) (lf 136352327729216) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 9371954918371161129118) (lf 9150666049822886068324) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 116061638510497148122693696) (lf 8707863083279293595668) (lf 116061638510497148122693696) (lf 116061638510497148122693696)))) (node (node (node (lf 7158066364012550996100) (lf 3506485) (lf 8707854109065387671632) (lf 7158066364012550996100)) (node (lf 3959808045) (lf 1144021520219095098) (lf 3959808045) (lf 3959808045)) (node (lf 13490495625) (lf 9150620974244193681436) (lf 13490495625) (lf 13490495625)) (node (lf 68727060930661) (lf 1112518862144634928) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 10134659219) (lf 3391859) (lf 10134659219) (lf 10134659219)) (node (lf 1080969475564880040) (lf 1026943873429831776) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 8043744303020015894674) (lf 8855446056262632734764) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9224480056518695862450) (lf 8191020976244990836744) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12416393353) (lf 864774700667502616) (lf 12416393353) (lf 12416393353)) (node (lf 4228341787) (lf 105564391079976) (lf 4228341787) (lf 4228341787)) (node (lf 16846135515) (lf 9150611983537613340730) (lf 16846135515) (lf 16846135515)) (node (lf 141304224719085) (lf 8191237152325639897102) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 15100797085) (lf 1026927928699289640) (lf 15100797085) (lf 15100797085)) (node (lf 12953575599) (lf 136353804124246) (lf 12953575599) (lf 12953575599)) (node (lf 1843423) (lf 806241099449761800) (lf 1843423) (lf 1843423)) (node (lf 141303956250817) (lf 8117450182627737239578) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 73735) (lf 3440961) (lf 140753327095916) (lf 73735)) (node (lf 59927477755949) (lf 1116999922857476160) (lf 59927477755949) (lf 59927477755949)) (node (lf 1794243) (lf 8855247895680004816936) (lf 1794243) (lf 1794243)) (node (lf 139104127590573) (lf 1112510067393658948) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 83417800140907063963435012) (lf 3539325) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12685090997) (lf 1144039659006836836) (lf 12685090997) (lf 12685090997)) (node (lf 14832803989) (lf 8265006131814288850990) (lf 14832803989) (lf 14832803989)) (node (lf 16980549845) (lf 8707655911099364409352) (lf 16980549845) (lf 16980549845))) (node (node (lf 8043492070650799079562) (lf 1144021517937393688) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 33539064504349) (lf 117659287601196) (lf 33539064504349) (lf 33539064504349)) (node (lf 12839492374438441861204) (lf 9298276011418640646208) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2089087) (lf 6936669407425293664276) (lf 2089087) (lf 2089087))) (node (node (lf 11611218083) (lf 1116987274916986924) (lf 11611218083) (lf 11611218083)) (node (lf 11806492703664705601584) (lf 138554572243056) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 15504007331) (lf 1112473779885522958) (lf 15504007331) (lf 15504007331)) (node (lf 3547567) (lf 129752707727386) (lf 3547567) (lf 3547567)))) (node (node (node (lf 92919001325703) (lf 3293515) (lf 92919001325703) (lf 92919001325703)) (node (lf 104465417232550) (lf 1117002671837872200) (lf 104465417232550) (lf 104465417232550)) (node (lf 5436465167) (lf 8855401018067335692328) (lf 5436465167) (lf 5436465167)) (node (lf 8657969233) (lf 16577593424) (lf 8657969233) (lf 8657969233))) (node (node (lf 7822230220957885309060) (lf 13087653934) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1564851) (lf 1144050657881211000) (lf 1564851) (lf 1564851)) (node (lf 14430150857) (lf 9298194936729743179822) (lf 14430150857) (lf 14430150857)) (node (lf 16712114361) (lf 9445669789237164769288) (lf 16712114361) (lf 16712114361))) (node (node (lf 10537361557) (lf 1116978478823964700) (lf 10537361557) (lf 10537361557)) (node (lf 106115557187765) (lf 109963242962996) (lf 106115557187765) (lf 106115557187765)) (node (lf 9298167940976811278492) (lf 8855473093253559795784) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 70927023808625) (lf 103364025614356) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 1026919682362589316) (lf 864790093830291508) (lf 1026919682362589316) (lf 1026919682362589316)) (node (lf 9445602264933595545776) (lf 8486258964412544385052) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16510673122) (lf 1062930883168067604) (lf 16510673122) (lf 16510673122)) (node (lf 3293455) (lf 9445723854422925869104) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1335429) (lf 3490079) (lf 9445669822222513602628) (lf 1335429)) (node (lf 3288670217) (lf 878307492936286266) (lf 3288670217) (lf 3288670217)) (node (lf 5436416069) (lf 9150485866255372320796) (lf 5436416069) (lf 5436416069)) (node (lf 6778593321) (lf 1112518860668239898) (lf 6778593321) (lf 6778593321))) (node (node (lf 1216014783430647814) (lf 3440993) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 132503030849709) (lf 1008923973604081750) (lf 132503030849709) (lf 132503030849709)) (node (lf 1080978823360118984) (lf 9297969755648862617644) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 2007251) (lf 7674485120582419595272) (lf 2007251) (lf 2007251))) (node (node (lf 1261038683667218440) (lf 16644595832) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 12953526453) (lf 102265185058846) (lf 12953526453) (lf 12953526453)) (node (lf 1117010369560772760) (lf 9150666023434607001652) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 70926889492573) (lf 84671925010446) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 10671546511) (lf 1144001176099864606) (lf 10671546511) (lf 10671546511)) (node (lf 9298023808193998979228) (lf 123158724870216) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 53332690051153) (lf 9298276037806919712880) (lf 53332690051153) (lf 53332690051153)) (node (lf 141304359002305) (lf 140747421515796) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 4630585349) (lf 3424567) (lf 122059750096976) (lf 4630585349)) (node (lf 1342104577880981538) (lf 954870336271843392) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 876623) (lf 9372062967922403770396) (lf 876623) (lf 876623)) (node (lf 13429788193594314407980) (lf 16577331248) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 14161207443) (lf 3375481) (lf 14161207443) (lf 14161207443)) (node (lf 483379) (lf 1080987068958376032) (lf 483379) (lf 483379)) (node (lf 51132995510293) (lf 9150611975841031946284) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121131093) (lf 6936669400828223897608) (lf 8121131093) (lf 8121131093))) (node (node (lf 1269787) (lf 963853892469833752) (lf 1269787) (lf 1269787)) (node (lf 138001394393243) (lf 125355600674856) (lf 138001394393243) (lf 138001394393243)) (node (lf 14967070875) (lf 8855337980866691924032) (lf 14967070875) (lf 14967070875)) (node (lf 141304224653501) (lf 8191291195521168441358) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12953297049) (lf 1134999474403246120) (lf 12953297049) (lf 12953297049)) (node (lf 12819325087) (lf 131956428636256) (lf 12819325087) (lf 12819325087)) (node (lf 17248821469) (lf 1112496869227397128) (lf 17248821469) (lf 17248821469)) (node (lf 9482770506747171569856) (lf 9445615755937240875034) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 11208302727) (lf 3195205) (lf 11208302727) (lf 11208302727)) (node (lf 15906250925) (lf 1144021520621748288) (lf 15906250925) (lf 15906250925)) (node (lf 1925259) (lf 8486367057400671240232) (lf 1925259) (lf 1925259)) (node (lf 9298240007368016167084) (lf 13154803780) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 83418980840616371656237060) (lf 3506559) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 134702859460757) (lf 1135033559263707238) (lf 134702859460757) (lf 134702859460757)) (node (lf 134705007206597) (lf 8412616113201252728878) (lf 134705007206597) (lf 134705007206597)) (node (lf 16443416757) (lf 8707709954294892953608) (lf 16443416757) (lf 16443416757))) (node (node (lf 1286173) (lf 878297595318222876) (lf 1286173) (lf 1286173)) (node (lf 68723570860061) (lf 136350985551916) (lf 68723570860061) (lf 68723570860061)) (node (lf 12839492374438441811996) (lf 8486457146985404858440) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 141304358985919) (lf 8191048004439824875540) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 15369412771) (lf 1144008872681259052) (lf 15369412771) (lf 15369412771)) (node (lf 12953575601) (lf 7379400274593406222360) (lf 12953575601) (lf 12953575601)) (node (lf 7315693637) (lf 1062947927880466446) (lf 7315693637) (lf 7315693637)) (node (lf 3227913) (lf 7674728336952530599984) (lf 3227913) (lf 3227913)))) (node (node (node (lf 756688309476966532) (lf 3244369) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 104465350049934) (lf 1144024269602144328) (lf 104465350049934) (lf 104465350049934)) (node (lf 14966989007) (lf 9371954888128416448552) (lf 14966989007) (lf 14966989007)) (node (lf 141303419347153) (lf 16577691740) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 2080563219) (lf 12886040640) (lf 2080563219) (lf 2080563219)) (node (lf 1564823) (lf 86871887822876) (lf 1564823) (lf 1564823)) (node (lf 16711950551) (lf 7896044232040197341236) (lf 16711950551) (lf 16711950551)) (node (lf 8523849851) (lf 9445723832432693313544) (lf 8523849851) (lf 8523849851))) (node (node (lf 121506572230805) (lf 1144021518205829148) (lf 121506572230805) (lf 121506572230805)) (node (lf 139100906021037) (lf 105565599039546) (lf 139100906021037) (lf 139100906021037)) (node (lf 69825498701911) (lf 9372026963314640552008) (lf 69825498701911) (lf 69825498701911)) (node (lf 70927023743041) (lf 8707745989688981749780) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 3154452519) (lf 954870335466537012) (lf 3154452519) (lf 3154452519)) (node (lf 1613893) (lf 6862963500321660567580) (lf 1613893) (lf 1613893)) (node (lf 135255434215590) (lf 12013699092) (lf 135255434215590) (lf 135255434215590)) (node (lf 3227925) (lf 8117450201319434911804) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1335431) (lf 3195179) (lf 9445723865418042146884) (lf 1335431)) (node (lf 11342766217) (lf 954870335869190202) (lf 11342766217) (lf 11342766217)) (node (lf 5436416009) (lf 8855401011470265925660) (lf 5436416009) (lf 5436416009)) (node (lf 8120770601) (lf 16577151002) (lf 8120770601) (lf 8120770601))) (node (node (lf 927828394254614662) (lf 3178861) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 106114751766697) (lf 1035945575126450262) (lf 106114751766697) (lf 106114751766697)) (node (lf 5839167571) (lf 8265006130714777223212) (lf 5839167571) (lf 5839167571)) (node (lf 2023635) (lf 78074452492296) (lf 2023635) (lf 2023635))) (node (node (lf 10268893321) (lf 17047249022) (lf 10268893321) (lf 10268893321)) (node (lf 12953526441) (lf 125354929586206) (lf 12953526441) (lf 12953526441)) (node (lf 6376104027) (lf 8855301948771138011194) (lf 6376104027) (lf 6376104027)) (node (lf 114852675792889672658419772) (lf 8707655914397899292686) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14966841503) (lf 837761898996252712) (lf 14966841503) (lf 14966841503)) (node (lf 4362592287) (lf 136352864600136) (lf 4362592287) (lf 4362592287)) (node (lf 1585337444088922204) (lf 98418102820912) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 141304358772929) (lf 8707655920994969059354) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 10000343173) (lf 3440955) (lf 140751448047696) (lf 10000343173)) (node (lf 1417261) (lf 1008913531800387648) (lf 1417261) (lf 1417261)) (node (lf 1679555) (lf 6862963506918730334248) (lf 1679555) (lf 1679555)) (node (lf 139104396091627) (lf 882808889044140092) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 15944596496403) (lf 3506553) (lf 15944596496403) (lf 15944596496403)) (node (lf 1532083) (lf 1135030264486920288) (lf 1532083) (lf 1532083)) (node (lf 14832804051) (lf 9372026947921477763116) (lf 14832804051) (lf 14832804051)) (node (lf 8389566517) (lf 8191047997842755108872) (lf 8389566517) (lf 8389566517))) (node (node (lf 10404224882845128286226) (lf 1035911486507892760) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1126003273486450842) (lf 138549740404776) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1810525) (lf 9298167925027583557696) (lf 1810525) (lf 1810525)) (node (lf 139104664395965) (lf 8707854072781503954958) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 123155906789528) (lf 864785695783780396) (lf 123155906789528) (lf 123155906789528)) (node (lf 17114325151) (lf 126459138850916) (lf 17114325151) (lf 17114325151)) (node (lf 17248821469) (lf 1062947927477813256) (lf 17248821469) (lf 17248821469)) (node (lf 3162371) (lf 114359544709146) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1122313) (lf 3342661) (lf 1122313) (lf 1122313)) (node (lf 1433647) (lf 963880284506996808) (lf 1433647) (lf 1433647)) (node (lf 15906513101) (lf 7822320299542938452008) (lf 15906513101) (lf 15906513101)) (node (lf 9298240007367613317292) (lf 990906273405468723) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 99516071190661) (lf 10470121500) (lf 99516071190661) (lf 99516071190661)) (node (lf 466967) (lf 1117024658312331376) (lf 466967) (lf 466967)) (node (lf 9003002017000365523092) (lf 9371846805035894243374) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 974935) (lf 8117450172732132589576) (lf 974935) (lf 974935))) (node (node (lf 4093878299) (lf 900805696709787676) (lf 4093878299) (lf 4093878299)) (node (lf 35738221912093) (lf 109962840309806) (lf 35738221912093) (lf 35738221912093)) (node (lf 139103322218709) (lf 8486511190180933402696) (lf 139103322218709) (lf 139103322218709)) (node (lf 9445881521099733975230) (lf 7231916391796985692180) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 15369412777) (lf 1008901983371526190) (lf 15369412777) (lf 15369412777)) (node (lf 12953559225) (lf 8265042148516679974936) (lf 12953559225) (lf 12953559225)) (node (lf 15369789637) (lf 806241100255068180) (lf 15369789637) (lf 15369789637)) (node (lf 3195149) (lf 9445615768031868780592) (lf 3195149) (lf 3195149)))) (node (node (node (lf 900812294652502150) (lf 3490133) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 62125695688749) (lf 1008922877850550356) (lf 62125695688749) (lf 62125695688749)) (node (lf 1712209) (lf 8855473075661373751336) (lf 1712209) (lf 1712209)) (node (lf 140753663525072) (lf 1153057309192093790) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 10671546515) (lf 14228217940) (lf 10671546515) (lf 10671546515)) (node (lf 9076653869361316282518) (lf 105563585773596) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 16711950549) (lf 7379562419573154644020) (lf 16711950549) (lf 16711950549)) (node (lf 17114833147) (lf 129751499767816) (lf 17114833147) (lf 17114833147))) (node (node (lf 14832607389) (lf 878300893987373086) (lf 14832607389) (lf 14832607389)) (node (lf 139101174472885) (lf 125356808634426) (lf 139101174472885) (lf 139101174472885)) (node (lf 69825364418591) (lf 9150666047623862812768) (lf 69825364418591) (lf 69825364418591)) (node (lf 70926889590849) (lf 8191291198819703324692) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 11745435815) (lf 1008913530995081268) (lf 11745435815) (lf 11745435815)) (node (lf 1459221259681832964) (lf 8855211860285916020764) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 6913040425) (lf 806241100657721370) (lf 6913040425) (lf 6913040425)) (node (lf 3424537) (lf 9445615774628938547260) (lf 3424537) (lf 3424537)))))) (node (node (node (node (node (lf 155655) (lf 3244315) (lf 122058407919676) (lf 155655)) (node (lf 11745419399) (lf 1116991672963498036) (lf 11745419399) (lf 11745419399)) (node (lf 8412670170696942895236) (lf 7084387479601361141788) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8121016361) (lf 1112496870435356698) (lf 8121016361) (lf 8121016361))) (node (node (lf 17985404932) (lf 3539287) (lf 17985404932) (lf 17985404932)) (node (lf 62125695672361) (lf 1080980471888609364) (lf 62125695672361) (lf 62125695672361)) (node (lf 1513271053890756680) (lf 7379481350381815316524) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 1007733) (lf 17181335680) (lf 1007733) (lf 1007733))) (node (node (lf 7895918115861830975622) (lf 15301959780) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8120639541) (lf 125354795368476) (lf 8120639541) (lf 8120639541)) (node (lf 16711950537) (lf 9298023803242437673012) (lf 16711950537) (lf 16711950537)) (node (lf 17114816731) (lf 8117234003248553295886) (lf 17114816731) (lf 17114816731))) (node (node (lf 52228882915343) (lf 954870333990141982) (lf 52228882915343) (lf 52228882915343)) (node (lf 139100905971869) (lf 109964048269376) (lf 139100905971869) (lf 139100905971869)) (node (lf 9371954918371161194702) (lf 9372081019704308629600) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 70926621089857) (lf 8707854076080038838292) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 1335443) (lf 3375413) (lf 9445795923012080205892) (lf 1335443)) (node (lf 101716705222793) (lf 1116999922454822970) (lf 101716705222793) (lf 101716705222793)) (node (lf 5436416009) (lf 8855464061865049227292) (lf 5436416009) (lf 5436416009)) (node (lf 137454793089250) (lf 1112503468981616688) (lf 137454793089250) (lf 137454793089250))) (node (node (lf 1812111379) (lf 3285391) (lf 1812111379) (lf 1812111379)) (node (lf 8855301943827497320616) (lf 1144031962425442390) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14295916691) (lf 8265042159511796252716) (lf 14295916691) (lf 14295916691)) (node (lf 1859795) (lf 7231790284410349322248) (lf 1859795) (lf 1859795))) (node (node (lf 101715094446217) (lf 810731505138958360) (lf 101715094446217) (lf 101715094446217)) (node (lf 16711622809) (lf 94569274638376) (lf 16711622809) (lf 16711622809)) (node (lf 8255135771) (lf 8486457139288823463994) (lf 8255135771) (lf 8255135771)) (node (lf 139105067180253) (lf 103363622961166) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 8191210140077751713934) (lf 954870334661230632) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8523341871) (lf 138552693194836) (lf 8523341871) (lf 8523341871)) (node (lf 15101321437) (lf 1112470480947937288) (lf 15101321437) (lf 15101321437)) (node (lf 141304224686273) (lf 8707709964190497603610) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 1613957) (lf 3350935) (lf 140752253354076) (lf 1613957)) (node (lf 7315365933) (lf 1080969473014235200) (lf 7315365933) (lf 7315365933)) (node (lf 1794255) (lf 8264925063722461151272) (lf 1794255) (lf 1794255)) (node (lf 132507057823917) (lf 12617932860) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 46730922074117) (lf 3391869) (lf 46730922074117) (lf 46730922074117)) (node (lf 11363716799950966136882) (lf 1117018065000661092) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 117112149942421) (lf 8412526041208705155118) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712114389) (lf 7674638242969750470664) (lf 16712114389) (lf 16712114389))) (node (node (lf 102815008792731) (lf 1134990678310223896) (lf 102815008792731) (lf 102815008792731)) (node (lf 35738222026781) (lf 105564659515436) (lf 35738222026781) (lf 35738222026781)) (node (lf 53332555767837) (lf 9150666030031676768320) (lf 53332555767837) (lf 53332555767837)) (node (lf 9445872513899808129212) (lf 129751902421006) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1335331) (lf 1026927928967725100) (lf 1335331) (lf 1335331)) (node (lf 11806208975238779568176) (lf 131956831289446) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 6913040483) (lf 1153019920025387016) (lf 6913040483) (lf 6913040483)) (node (lf 3326211) (lf 9445723842328297963546) (lf 3326211) (lf 3326211)))) (node (node (node (lf 79791760605869319544422404) (lf 3162443) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 97318524477583) (lf 1035937878545055816) (lf 97318524477583) (lf 97318524477583)) (node (lf 1695823) (lf 9150485872852442087464) (lf 1695823) (lf 1695823)) (node (lf 70926084186193) (lf 13959299123) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 7822230220957885309074) (lf 13087604776) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1515687) (lf 1144046259834699888) (lf 1515687) (lf 1515687)) (node (lf 14967038103) (lf 9298185929530488422446) (lf 14967038103) (lf 14967038103)) (node (lf 2039929) (lf 8117504215927661133832) (lf 2039929) (lf 2039929))) (node (node (lf 51131384569877) (lf 1026927927893983260) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723570810909) (lf 139649654702126) (lf 68723570810909) (lf 68723570810909)) (node (lf 9298167940976811344076) (lf 8486529204579442917448) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 70927023841393) (lf 7231970434992514236436) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 810742502202294404) (lf 1135014320159031342) (lf 810742502202294404) (lf 810742502202294404)) (node (lf 141300197695665) (lf 9371657643955939688476) (lf 141300197695665) (lf 141300197695665)) (node (lf 1099008066820260036) (lf 1112503467102568468) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3162383) (lf 8191345257408394657840) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1106053) (lf 3490077) (lf 8191291225207982391364) (lf 1106053)) (node (lf 1384489) (lf 1144013270727770164) (lf 1384489) (lf 1384489)) (node (lf 1468220762757857286) (lf 8265042150715703230492) (lf 1468220762757857286) (lf 1468220762757857286)) (node (lf 7584129065) (lf 1112510064575086618) (lf 7584129065) (lf 7584129065))) (node (node (lf 1171471) (lf 3342685) (lf 1171471) (lf 1171471)) (node (lf 11216124835161333678124) (lf 1135023667417153620) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 132506252353737) (lf 7084360466799689891884) (lf 132506252353737) (lf 132506252353737)) (node (lf 2023669) (lf 6493893499862860808200) (lf 2023669) (lf 2023669))) (node (node (lf 1261021641035644936) (lf 16107266160) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 3825541145) (lf 139648446742556) (lf 3825541145) (lf 3825541145)) (node (lf 1117015867253227720) (lf 8855446060660679245876) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 9372081034554964132026) (lf 7231817309306648477710) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 10671579279) (lf 1116979578335592478) (lf 10671579279) (lf 10671579279)) (node (lf 9298023808194401697948) (lf 138551351017536) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 9371954918370892693662) (lf 9298276031209849946212) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 141304359002361) (lf 122055723565076) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 1089541) (lf 3522869) (lf 120960238452816) (lf 1089541)) (node (lf 7181033517) (lf 900825487919087680) (lf 7181033517) (lf 7181033517)) (node (lf 14027399305) (lf 9150666010240467468316) (lf 14027399305) (lf 14027399305)) (node (lf 62129722662957) (lf 11811577904) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 10403094675) (lf 3506547) (lf 10403094675) (lf 10403094675)) (node (lf 1080969475564863656) (lf 1035951068926492768) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1744981) (lf 9298167914032467279916) (lf 1744981) (lf 1744981)) (node (lf 2007157) (lf 8707529810309797806088) (lf 2007157) (lf 2007157))) (node (node (lf 1253513) (lf 878307490654584856) (lf 1253513) (lf 1253513)) (node (lf 67624193450011) (lf 109962437656616) (lf 67624193450011) (lf 67624193450011)) (node (lf 14832853147) (lf 9298194943326812946490) (lf 14832853147) (lf 14832853147)) (node (lf 141304224719069) (lf 107761669537806) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 12953313433) (lf 1035935127954047016) (lf 12953313433) (lf 12953313433)) (node (lf 12953575583) (lf 138552827412566) (lf 12953575583) (lf 12953575583)) (node (lf 15101321425) (lf 846775145363636232) (lf 15101321425) (lf 15101321425)) (node (lf 141303419248833) (lf 8191237158922709663770) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 122887) (lf 3522881) (lf 122887) (lf 122887)) (node (lf 7315267629) (lf 1135012668542779456) (lf 7315267629) (lf 7315267629)) (node (lf 1925315) (lf 7822257249148155150376) (lf 1925315) (lf 1925315)) (node (lf 130307497500845) (lf 1112511166905303108) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 83418980732527781374738436) (lf 3359103) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12416622741) (lf 1144039662764933220) (lf 12416622741) (lf 12416622741)) (node (lf 16443416773) (lf 8412580084404233699374) (lf 16443416773) (lf 16443416773)) (node (lf 16980549813) (lf 96766150443016) (lf 16980549813) (lf 16980549813))) (node (node (lf 8043618172539944263818) (lf 878288799225069596) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 68723570860085) (lf 123156845821996) (lf 68723570860085) (lf 68723570860085)) (node (lf 12839366271999406669852) (lf 9372062987713613070400) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 14093889002893577470014) (lf 7231817312605183361044) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 12148088995) (lf 1116999921515298860) (lf 12148088995) (lf 12148088995)) (node (lf 11806492703664705568816) (lf 139654083887216) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 8634112179769926238370) (lf 806241099852414990) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3383707) (lf 140747824168986) (lf 3383707) (lf 3383707)))) (node (node (node (lf 110512261111943) (lf 3342667) (lf 110512261111943) (lf 110512261111943)) (node (lf 96768768655502) (lf 1135017066589290568) (lf 96768768655502) (lf 96768768655502)) (node (lf 778319) (lf 8486511172588747358248) (lf 778319) (lf 778319)) (node (lf 8657969201) (lf 1153057308252569680) (lf 8657969201) (lf 8657969201))) (node (node (lf 1677910035) (lf 12080734260) (lf 1677910035) (lf 1677910035)) (node (lf 1466535) (lf 1144052853146370172) (lf 1466535) (lf 1466535)) (node (lf 16711868629) (lf 9371981913024715604014) (lf 16711868629) (lf 16711868629)) (node (lf 17249018041) (lf 8191345235418162102280) (lf 17249018041) (lf 17249018041))) (node (node (lf 12684861595) (lf 1116999920441557020) (lf 12684861595) (lf 12684861595)) (node (lf 106115557187757) (lf 123157382692916) (lf 106115557187757) (lf 106115557187757)) (node (lf 9298154428528259072156) (lf 9150620998433449492552) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 70927023808609) (lf 7674728321559367811092) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 1026919682631024772) (lf 878307492533633076) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 1614019) (lf 8855193845887406506012) (lf 1614019) (lf 1614019)) (node (lf 135255434215590) (lf 1062930883906732052) (lf 135255434215590) (lf 135255434215590)) (node (lf 3326223) (lf 122057602613296) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1597573) (lf 3457321) (lf 8191345268403510935620) (lf 1597573)) (node (lf 3825541129) (lf 900822189384204346) (lf 3825541129) (lf 3825541129)) (node (lf 598085) (lf 9298059818845317169180) (lf 598085) (lf 598085)) (node (lf 8121098313) (lf 10335182874) (lf 8121098313) (lf 8121098313))) (node (node (lf 1216014783430770703) (lf 3490145) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 106114751783081) (lf 1008923977362178134) (lf 106114751783081) (lf 106114751783081)) (node (lf 1080987069898670284) (lf 7084387488397454164012) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 2007219) (lf 8117206978352254140424) (lf 2007219) (lf 2007219))) (node (node (lf 1261038683667202056) (lf 16912572540) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 12416622761) (lf 109961766567966) (lf 12416622761) (lf 12416622761)) (node (lf 1117015867253129368) (lf 9298239976024551850036) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 70926889492541) (lf 7231916388498450808846) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 14966579351) (lf 1144021518340046878) (lf 14966579351) (lf 14966579351)) (node (lf 1564735) (lf 125357748158536) (lf 1564735) (lf 1564735)) (node (lf 70925010329693) (lf 9372063014101892137072) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304358969585) (lf 7231916395095520575514) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 172037) (lf 3522871) (lf 9445732879214366670928) (lf 172037)) (node (lf 1342130966160048162) (lf 963875882702389312) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 876635) (lf 7822176178857304195102) (lf 876635) (lf 876635)) (node (lf 13429788191944845590572) (lf 1153019922709741616) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 14161240211) (lf 3408249) (lf 14161240211) (lf 14161240211)) (node (lf 417827) (lf 1117015862219309152) (lf 417827) (lf 417827)) (node (lf 64327135043605) (lf 8855473077860397006892) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121131061) (lf 7231817306008113594376) (lf 8121131061) (lf 8121131061))) (node (node (lf 32437673631771) (lf 1008889888743620632) (lf 32437673631771) (lf 32437673631771)) (node (lf 855787295844221082) (lf 126455112319016) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14698569883) (lf 9298059838636526469184) (lf 14698569883) (lf 14698569883)) (node (lf 141304224522429) (lf 8707800029585975410702) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 15101075613) (lf 1135014319756378152) (lf 15101075613) (lf 15101075613)) (node (lf 17114325179) (lf 136354475212896) (lf 17114325179) (lf 17114325179)) (node (lf 1843421) (lf 936847137911209992) (lf 1843421) (lf 1843421)) (node (lf 9482770506746634698944) (lf 8117504225823265783834) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 10134610055) (lf 3227973) (lf 10134610055) (lf 10134610055)) (node (lf 130304812916909) (lf 954873081494143048) (lf 130304812916909) (lf 130304812916909)) (node (lf 8634058124478226382986) (lf 8855301938875533361192) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 8855504637150434525356) (lf 13154312260) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 99516071190675) (lf 3309953) (lf 99516071190675) (lf 99516071190675)) (node (lf 16443154581) (lf 1135033563021803622) (lf 16443154581) (lf 16443154581)) (node (lf 121510330671253) (lf 8486403089496225153070) (lf 121510330671253) (lf 121510330671253)) (node (lf 991351) (lf 103363220307976) (lf 991351) (lf 991351))) (node (node (lf 1946378261) (lf 878300893853155356) (lf 1946378261) (lf 1946378261)) (node (lf 35738221977645) (lf 138550008840236) (lf 35738221977645) (lf 35738221977645)) (node (lf 139103322218715) (lf 8855392028460266979400) (lf 139103322218715) (lf 139103322218715)) (node (lf 141304358756543) (lf 8707556838504631844884) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 12148121769) (lf 1144021519279570988) (lf 12148121769) (lf 12148121769)) (node (lf 141300197744817) (lf 8855139800492854706200) (lf 141300197744817) (lf 141300197744817)) (node (lf 7852564549) (lf 1112518859862933518) (lf 7852564549) (lf 7852564549)) (node (lf 3293449) (lf 8117450194722365145136) (lf 3293449) (lf 3293449)))) (node (node (node (lf 900803497552822404) (lf 3293521) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1450033) (lf 963886877818667092) (lf 1450033) (lf 1450033)) (node (lf 14027448463) (lf 8486529186987256873000) (lf 14027448463) (lf 14027448463)) (node (lf 141303419347121) (lf 14898937907) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 5838725143) (lf 13087801408) (lf 5838725143) (lf 5838725143)) (node (lf 2023615) (lf 92369446043676) (lf 2023615) (lf 2023615)) (node (lf 16711868617) (lf 8486340042399976734772) (lf 16711868617) (lf 16711868617)) (node (lf 8389615707) (lf 8707863076682223829000) (lf 8389615707) (lf 8389615707))) (node (node (lf 121508719730843) (lf 756691608145297438) (lf 121508719730843) (lf 121508719730843)) (node (lf 139100906021021) (lf 109963645616186) (lf 139100906021021) (lf 139100906021021)) (node (lf 53332690001951) (lf 8855473100950141190230) (lf 53332690001951) (lf 53332690001951)) (node (lf 70927023611969) (lf 107762072190996) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 6912548903) (lf 963869285632622644) (lf 6912548903) (lf 6912548903)) (node (lf 55531042054213) (lf 7084324429206577840156) (lf 55531042054213) (lf 55531042054213)) (node (lf 7584145509) (lf 9933086740) (lf 7584145509) (lf 7584145509)) (node (lf 3277077) (lf 8191237177614407335996) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1597575) (lf 3309867) (lf 8707863109667572662340) (lf 1597575)) (node (lf 97318121824393) (lf 963872584167505978) (lf 97318121824393) (lf 97318121824393)) (node (lf 598025) (lf 9371909845535072895004) (lf 598025) (lf 598025)) (node (lf 1925227) (lf 1153057304628690970) (lf 1925227) (lf 1925227))) (node (node (lf 927837190347636870) (lf 3195245) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 132503030833321) (lf 1080981571400237142) (lf 132503030833321) (lf 132503030833321)) (node (lf 5704933395) (lf 8855301941074556616748) (lf 5704933395) (lf 5704933395)) (node (lf 2023603) (lf 9445372551661757775880) (lf 2023603) (lf 2023603))) (node (node (lf 1253527) (lf 878287699444989976) (lf 1253527) (lf 1253527)) (node (lf 12953526425) (lf 131951999451166) (lf 12953526425) (lf 12953526425)) (node (lf 6241869907) (lf 9298023806540972556346) (lf 6241869907) (lf 6241869907)) (node (lf 114852675792889672658288700) (lf 96766553096206) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 87421577519247) (lf 864783496760524840) (lf 87421577519247) (lf 87421577519247)) (node (lf 8523358271) (lf 138551887888456) (lf 8523358271) (lf 8523358271)) (node (lf 1585337444088922192) (lf 2023475) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 141304224751857) (lf 96767358402586) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 1122437) (lf 3506491) (lf 8707863122861712195676) (lf 1122437)) (node (lf 4094042157) (lf 1026926277485690944) (lf 4094042157) (lf 4094042157)) (node (lf 1794253) (lf 7084324435803647606824) (lf 1794253) (lf 1794253)) (node (lf 139104127639781) (lf 1112496872717058108) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 46730922074131) (lf 3539321) (lf 46730922074131) (lf 46730922074131)) (node (lf 1466531) (lf 1144037459983581280) (lf 1466531) (lf 1466531)) (node (lf 14295916741) (lf 9298276000423524368428) (lf 14295916741) (lf 14295916741)) (node (lf 7852564533) (lf 8707556831907562078216) (lf 7852564533) (lf 7852564533))) (node (node (lf 10404368998033204142098) (lf 1035935126880305176) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1126004372998078618) (lf 139649252048936) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 68725987057755) (lf 9371954901322555981888) (lf 68725987057755) (lf 68725987057755)) (node (lf 139104127525053) (lf 120955809267726) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1008911880251736216) (lf 900827139401121836) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 1581121) (lf 131956697071716) (lf 1581121) (lf 1581121)) (node (lf 17248821457) (lf 1112518859460280328) (lf 17248821457) (lf 17248821457)) (node (lf 3195139) (lf 9445669799132769419290) (lf 3195139) (lf 3195139)))) (node (node (node (lf 40134926082057) (lf 3162439) (lf 40134926082057) (lf 40134926082057)) (node (lf 4228259887) (lf 1008916277022687304) (lf 4228259887) (lf 4228259887)) (node (lf 14832738501) (lf 8265042157312772997160) (lf 14832738501) (lf 14832738501)) (node (lf 1974385) (lf 990906275217506384) (lf 1974385) (lf 1974385))) (node (node (lf 117110136316053) (lf 13087506460) (lf 117110136316053) (lf 117110136316053)) (node (lf 516119) (lf 1117024662070427760) (lf 516119) (lf 516119)) (node (lf 1761367) (lf 8412724199592309817390) (lf 1761367) (lf 1761367)) (node (lf 2040055) (lf 8191237149027105013768) (lf 2040055) (lf 2040055))) (node (node (lf 6241361947) (lf 900827138327379996) (lf 6241361947) (lf 6241361947)) (node (lf 68723839311917) (lf 123156980039726) (lf 68723839311917) (lf 68723839311917)) (node (lf 123709890928797) (lf 8855446071655795523656) (lf 123709890928797) (lf 123709890928797)) (node (lf 1153061708849987774) (lf 7674638249566820237332) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 15369314437) (lf 1008913530592428078) (lf 15369314437) (lf 15369314437)) (node (lf 12953559217) (lf 8855473066865280729112) (lf 12953559217) (lf 12953559217)) (node (lf 134706081079493) (lf 1112492471986126868) (lf 134706081079493) (lf 134706081079493)) (node (lf 3244301) (lf 8117504237917893689392) (lf 3244301) (lf 3244301)))) (node (node (node (lf 900812294652502148) (lf 3359063) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 35737416622121) (lf 1026937276360065108) (lf 35737416622121) (lf 35737416622121)) (node (lf 12396716473473078771784) (lf 9150620980841263448104) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 140753663525040) (lf 15838576691) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 14429642899) (lf 14228676692) (lf 14429642899) (lf 14429642899)) (node (lf 1515577) (lf 109961632350236) (lf 1515577) (lf 1515577)) (node (lf 15101239449) (lf 8265006135112823734324) (lf 15101239449) (lf 15101239449)) (node (lf 16980599019) (lf 140746616209416) (lf 16980599019) (lf 16980599019))) (node (node (lf 121508719730837) (lf 878304192522305566) (lf 121508719730837) (lf 121508719730837)) (node (lf 106115557073053) (lf 131953878499386) (lf 106115557073053) (lf 106115557073053)) (node (lf 140202833862871) (lf 9298240000213807661152) (lf 140202833862871) (lf 140202833862871)) (node (lf 70926889525345) (lf 8707800032884510294036) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 11342766215) (lf 1026919680415924276) (lf 11342766215) (lf 11342766215)) (node (lf 11953940565910847266820) (lf 9150359765465805717532) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 8121098343) (lf 1112485875318915098) (lf 8121098343) (lf 8121098343)) (node (lf 3490073) (lf 114361826410556) (lf 3490073) (lf 3490073)))))))
set_option maxRecDepth 524288 in
private def p32072 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x316c5104a578dba28cc51d892d093a1b0406480f302261fe43fd87cf0f9221fc43d905f0b2e12ea51bc2e705861b7c0118011213607b2517c2e705ca17c43ad493586420b9c17286df11ca24d427e8a2f0c1228dc521909b0c2a28fa51bc2e7146e295c84d8aaf0eee2b6252bc615159a1ddc5554a3785ce0b942f98aaf0f0609c456a4a2f945e297c3c1877714de09c4539493585fe137c00c8011064e01ec19088e505861b7c01080e90a2224d446c49f7909626164648828926b0044221802508060b9c172830305661b74079893514ae28cc02f898b022a1fe43e7883105c20e7c1cc839d1522286c4c2858313271c243ae498b83ee17cc540493581e60ba417283030dba020c04086c10192438c51789350b5a069c4c1839d12f70c0c159821320f20b2a49ec7cf10620b8249ac0f305d20b9436e80830102044c7468ea10ff21f3c43f905f0ae6061c0d3898285ff1b7c4728443004a008400c8011146e1bc4193831b05fe13f427a850701d2100c53b89f7126a296c03d8a6485ff1b7c51b86f106420b9417f84f712790bfe36f8a370de20bfc193832105ca239400c801100f625ec277893c92f71b7c378831b064e110c0128021002203a4201897b13f629ec49b8a6514bd25ee36f86f1064e144418d832105d20b9404180811316264c4f689270eee03c450790c512f5264e0088443004a100c01086df0de20c6c19380e90642264c519892d145e299606490e29327004422180250806008436f86f106360c9c07482e905ca020c040877714ca03c44c98985218a2a424c9c0c904e2438c539498b8042004407484530886020c04090c10ace03c454a8a8d0192262c52789930eee069c2c28aee93171e0c2a2898b145d2a36546878314652a56505878313d928de01186c9002228ae36281ec9317017c75542ff8dbe0b9419082ff09de13f449eca37152a1e0c3bb8aa304e22a9a17fc93d06420b9436f82ff14ee28cc27a8a7b0f061ddc5468271152124f618d832105ca1b7c4f689f709ea27ec3c1877714161f2e1388a0e85ff0084008831b064e03a419088e500321b0449e8a6501920bfc27b807b217e369217fc2b305fe28dc3e5898a93b720a43e487fb022124f619082e705ca2394040893d146e262c86e81f504ea276a49ec8e5127a004418d86ed0642110c012802309ee100c5158a2f0c3618545238a3f0b922a6e2f3864703cd28ae472893d05ce1b7c51585f18d4217c250bc7830eee1ffc3818aee927b285c010801106360c9c07482e905ca020c04090e1034e24f2515c2e505c6020c19f84f511ca299406486c105fe0b9c0408a9b0ffe288486e81f504ea27723ffc2b30eee28ac3e5c11106861ffc16487cb10592a6e17282e300220c6c37686df00461d7427286ad0b9207b2532c32706420b9436f892d126a13d450fc93721821ddc138894a942f07dc86f90dd142e262e17282e30106287c19f87090e062a9c3b58aa2927b0064008893d1536262c06484f700f6299402f90cca1c30084008831b064e03a422180250032438449e8a9b019213dc03d840314ca438e02f84171d4d43860fb90df21ba285c17282e308a6112c0418a1f067e1c242d68586942f0b94171808309ee13d43048a5f142e1ddc19f870914e5437e1908a3709ee182451750dd8d820acc17f839906860b8441887cf104e0b1a86dc11120ef0b8483b87f8a1b308242f947fd8ffa22ec42650d78d861bc286ac3b10dfa433c3ae49e993d227541168a2aa1a723f446c80210022237407280c50b5a06cc86688e0a1a31a9417e50cf88a6112c0d78588a19b020c0408e8d1d5a061c75050cb8dc20eec3af50c994961e2c55b50c78f961ffa862c585034d416e15e905aa1870af437087090d59430649b89470f0624b282dc70920b542fe02f88f8a17b09243108634a177234443f42718dfa1d6a137c26f05e609c285cc5b7024a42de0bd81c4a16742cc06750b583920832859c8590fef229c3fb50b18a5e05323a5c74b0d221d1a857c2bd0e060cf262dc2bd066d173637182050b9a17ba62ccc5b18a61dbc62c50ad9a7e36043c38d84a157351c6ca876b1b2d42a60bd84d70ad11b4636885e68f3b1e741d8875c87cf0c8c11443d787ce0f5c17e50a7a11e424c450c8a110af22cc42b50a5863a08a417983eca14722ec41a50a195d62adc3bb8a4aa13f0c7419181c2840308042f9409f8102027a84ec209213717242f7509981120a34411c7dd1186208a83fc41f20fd425e332908ea12b230440d50938baa00d41fe509181121f0e3ef87c310ae0ff2847c5d50c6542362a8908b8fc2207e453888c8f8b1f1440f50898242038a843c679092d421623b8274903b230c40e5083812a4196832881ca10311dc24a507f809a019283ec8c91159217e460885ea0f71884319507985c2209c83bc8d1106141d61118078a0e7013c04a4793877a1bf43c95071886a08da837c7db20db23043f3506b823a0bf2834c8c11005419e402906591861fa2831c8a311221f8a830c477013d126e22084490925126624c843b0935225e44c8896a0bf127427147938dc2160c3c9875ca0bb1b8c10082fca0b70edc19f5059876e1c2419d505783a2077c01643cf873a0f3a2fac2090be9415682a8d910c1e31fa82ac5f70bfa320a829c5f70bf635ca828c2010bdd413e18083430791) (ReplayFast.packedGroup 6 0x1d1c0898021002206dc07284fb0dda279402f88e491fb290c3a38019002223f425781b700ea434a4c1c2bb06fa0c5436782d891fb23943a38a431152044c47e898315221db4542498389f6260a4f8c76d12352796539876d14d1260e30c89e491fb00640088075036606dc2d680210c3a23f427d86ed13e2260c4ae80e301864332521c8a9022623d4519c7711235287e371909a93ab13ec30e8a7291531d1c45489bd8dfa1b842d68758933f234445a48a993aa245c3a381130efa267c3708a330c0e1a8452185ef05e626f240bc8a9102d279630e8a6893bb0af4384833e93ab1d1c1d886e1137b16b43af48e9862a0fb23a3c90313ba044c3c2876f0e8e26f447489e513aa0e0450f4a578c921d2a4dec1130ef6245c3a38829876229923e5c0cb0a8e04dc7a9474782261e243b7878513ba20a43738a0b137a291c52986490dfa1d1c3a083890d9a144c3e581be93bb044c4ee8a7714ae2a365298789157d295e08989dd14ae2a344d4484d909a22e645d88b894af044c50586fd0f1228fe4cf8a338dc2181c3098a43147e284e2e485ef05e61d6a4eec829022628cc52b8a1306da2772546c6e10c0e184c5578aab0b9217b2514c9e5157e1d9455d49e58ef61dbc57749dd94f627743bd8a29150208b44f24a8181020a6c13749dd810228841ef822d04de277253dca7b15661dec5704a7b8ef21e1455d4a57822620a4519823d004600441be81e6946708f448187850ef61dbc5198a570762245c532c6e104e1295e11e802300222bbc51bca7b0e9528ce22a844315ca2b843a586fd0cae28ae3658744942f2acc3b68abe92d308b44ee482988a6110c4b4856902f620a2474c7850ede2b9415089d49053044c37389690a26110c22985670ad220a450b8a3312061e144748a3704b61ce45018a2a946729dc5198abf0f96070a519c0230022274436786cb03d9285e1c18389142d20a60898969105125ee078897a905320a43b789029053110c22985671052240c11e802300221e143c48a330d221bf45328a52946708f4011801114661ce452b8a4714f719140f54a57847a008c0088a6494671d0c3678a13847a008c00881e692d3044c26684c9099625a40be8a130e5628cc0df8a7714f61e2452b8a5294f7044c53b8abf14af1b8452b4a778ede1dc451d4a33804600441be838103cd25a6011801112d208f45198a659406079a52fc6fd0e8528ce5058565037e28cc51d8771157e296e37086fd14af0ef43ad4a338f0a1dbc3c48a53133e291c37e87430c8a184c51f49699206114c22187850ef61dbc4e88a0312d205542b68a3311d228de150890e9467008c0088a1f0dfa1d0c0f38a2b8046004432681ec943f2b9451789d492d328ac4b44a0385760c5416c49d1943e280a4b4c9d10aca25a44a88a2f8c92096a4e8c02300222744570825b0c8e07b2515ca2b0aca27441508ae0945725a41508950943f1e143b7878914a626f452386fd0c921d0a50bc9bd0f12270a509c453088615b45058a0f06f627b2507c9a90ef626d2505ca0315761df451d4a038ef61e2452749ed8c32181c3098a030ef62aac55989ed155d280e5708ac913da2b524ffc4cd01d527b62e489ec93f71b8486a49ed8046004454d498b8d9619142f386a10e811f2e1de87ca92833d340af8f68926b1b3c3a2484f8f9a213a496c12501c922ae0978074906316cc2b447fd8ffa04523e5c0830102040c86246ed862a1b5415d802300221bb2089c11312251bb61be82d9099a1d2c322864903d5044e08988e50dda0bfc4fd86df10621bc4172832113da2a543bb87ca90631b7c34886c3152a282c3b48a0f0fff0ec43ad46ed85fe141c4f88609140617c430a89fe8be31b7c362909b05ce1bc217fc6df0d920c6c37841138dbe008c00882c3022628ac378411391ca0c0c16182ff0dba1b7c010801105c60b9419086ed064e24d4283850101d2044c2f88a33147624b436080c901e61ffc509883114a622ac37e875d0ae6417c3e7c87f0f9e1fe408848ab94661b0451d84530886020c2b38a4f0a8a3d4c196897a90631b741d1897a8fff020c19f87030e12293c3b48a528be3137c012802108a612b417282e30dba287c07985f114f61b0406488310d421ffc510870321862aec3b58abe8fff1b0436e87fe9063020c19f8a210fff0e644bd47c98f9e22ac34645f181e60b9c17282e306061b7426f80830eee1f242f8833f0ffe28bc54847ff81e61b7436080c902221ffc3fc875d0f9e15cc43f905e8f931ddc012802108a612b418189410d4220c436080c90f92430c50b4831951a1bf454847c98f060c0c15986c1019204443ff87f90dfa1f3c56a8a29106207dc3e44941804a008422984ad08aa020c011833f0d5a173c3c1805d128228a454683990d8203244bd49418896110c4c589410e85262e225844310521d044a0c5d90c8a24de24b84309053114c221882882270bfc26f80250042114c49a8501095a141c19386ed06420b8c47283030dbe11542218023146e295c08990c1126e1e2c3bb894112961bf435685cf0c8a1d043a1882982fa15a2089c2e705ca0b8c18182b30dba020c079811314f6262c5468777022a2a443fc86fd0f9e0cfc4188a1b0f930e64170411381e60acc36e8083093a1b0406481130ff21fec3e787c910fe20a443d905f059212ec1a083430b2e)) (q (ReplayFast.packedGroup 6 0x263e01c898e948f011422f84d70805290e0ca819905f928fe01b808d20c618ca51dc8911145163e02384068b17163c223858a94671124228858893271b841db89928ebb1b843ae4a29808210b42034a258576036418c82d8866f0af419b4a218b8607123d9c7b309fa1eda50bc0630fcf1f9c46087d0942704940e24a0f8b4e15b2505c7e50c42211c437c86f0871281e42a887293f700e44fbc08913e312044f6c7e5108e21e24f4c5b70ad90cde1da8336933f1f7c03287d591661f52467c99f119d279631a87e9113f230c44f46ed8ec61bb24edc5170a221e5c4eac6c712950cc615a81370661274615a8330939b21244e1c8d1119d26f64fb83c89373148c0c3813e936b25cc04449a98fd221564618854934b22841fe499d8e7e15b24cdc0a7010e265609f90690fb5263e043897b87f625ce3f2884710b923e60be856c91eb41bc049487f825201da41cc0c9059120a646888388ddb044c376882911f221fc2d687ff11b223d2496c6cb03dd21fe2e08023002206dc151882f130621fa493c15f1e9d23e637685c1022620a43ff84fb124e244c483861111f123d647a8a331225249e322867c905320a4487482f8042004449648298dda20bc49384fd105225ea493c82f0dda249c37086fd0b5a1e72493c113105e1bb40db802100221ffc493898303720392493c021002206dc07589730b5a06e40d989951512249c4c74995836606e42d68021002206dc075876d1522249c4ca497b93e2244a4b9c96d0eda25ca493c083124e3e3c7ac818712f5249e06280cb124d25ee04085b702be3c1a417c82f0dda044c3ff8a4b0eda26f4529482f8dda26f4417457f8dc215fc3ae82f509d1239606189db059120be3ba878702261ffc57546ed82261bb441787ff11c920be376882f022523760978076905f0c74487882f11531b7c86b482f91ba244a376c6ed0226008c00888a905460e041be882f0cfd25de217849291df04bc0df48a9915223ba4b4c42f0451251e25e86ac91fb1b2c322874091df044c3ff89128de30eec0fe82748ddb1bc417f81130de20aec18b86cf05b2114c22186ed0dfa251c3a246ed92d21bc408982bb062e1b3c0eb82d9010642bc229844b0dda0a8c1f6812505ea0bdc1d783ad0b1a23bc070817b12ee1a8c3a248ef8896114c2c689e912f623bc3b788fc92f728943b78a2091df020c4e68ab7131e25b41a888ee92ef13a4289496982261bc415d83170d9e07740eb82d908aa114c22186570e96251e266891782f615a2378c1130de21ffe36f832521ad1bc648989170de21ffa48bc6f1122d23964728ab315ba1e2452348e5a19223943c28a3a8fff25a447287850dc21bf43ff8a3a922f2acc56e878912d220a452348e58f0e1e24559487b85e60b9411446f18de2044c43d89131153240c3c488f490f70c741d882a307d91bc637881130046004437682a310f606d428c90a5085e21fe43f868490f71bb404190af08a6110c2b4891711ca1d2a376c6ed21411bc601180110d9a21ec2b287450e961a6437e86f11152251a4b4ca170f0a1dbc57246f18de2044a4a3c02300222adc575877310fe2b7243dc6cd010642bc089887b128e244c37086f0928f044c4a390a112971b7c378c3250de1251e089831d122e246e36f86f0922f0c74229844b01062adc5128a0712da2bac1a6877315ba0a8c1f683af131e1634477c579026e3e92470c12501c521ee366887b0e8a1d2c37e88e490f7044c366887b063a020c85788e10dfa1c9c4778a21157e1db455982a307da096c1d688fd92d2270a477c31d0f0a1dbc57282a307da096c1d689e891c31b3443d874311c223960118011115322a43c2876f10fe2b92454c02300222afc3b688a891c31b843ff48dd8f0a240a43dc6ed0dfa1d0c011801110f628ec3c388a9956621fe322864903dd21ee01180110f0a1e244e88a47047a20be32281ee863f037c2b4420d933e21fa089c20d1152044c18f86ed0dfa20bc4d486e10c0e184c5578a13155520be0898789063e22a410686ed0dfa28fa3e5c2e12146204a376ca7715190c7e3768125041a22a40898983036a06bc18f837111ba20bc0928453088613c427c856910f61f2a18fc6ed041a22a4089831f105f27ec481876f12350c7e37681b5041a04944c188a90226114c22184f10ad21d2c18f89030f0a243a3e5c083135226944cd89770f96267218fc023002219140f6420d91521bb40898a0b141e28a418f86e10762238408f882f041a0bf415d89ec841b22a40898a7b1452282c1d88a810dc2008c00c820d0eb61a842f648e187621b8447090cf0ebd23862218025002213c427c8402905f1b84348875a8f9b1f3441742c985660b22454c6ed0a1222a408948d98dc21bf43ac48a991ca21ee30e88f88e8f232443d46ed82261d1c45486ed11c223643b2891691b323644dc8aef0efa294c4ea8a9111de03140db897291df06dc5488aef08a6110c04180810ade25cc2a58f531e0e16b40d98f85030e2652470c11311521bb43a38021002223844dc8aef0efa294c4ea88ee91c3044c37687470ee21d94527802100222384477c1b701c923864da84fb0c3a29ba46cc9470eca252a376c8d90e8e290c0db88a902261b5c47e86ed130606cc47786b711ca237448d88e101860ea44bd46ed8e8e290c0db80210022038c47e8a431152) (ReplayFast.packedGroup 6 0x5b455b4891857a3e92428c4692229211e23c90fa90832144420480190a22002170c8bb05c11f1e42387c69043211c410480d908e20323f7c8470fdd20d64618834801b230c00648859132221243ec89910f9203e44c880e90db232445647bf91921efa435c8c9118d20ee464883a8157234405548699122235a3e0c8b30f81218e45988628fe723043f947bd91821ef2346c8b10d19219e457868c887321ac21c483590d210e2419c86d08711fce433843885c320d417047f190660b82055c7f101551efe3f980aa801b1efc00647c78f8e00323e0c7c100191ef63de800ca14f1094853507388e241ca86cc041080928a61f78a288b1f0fbc2c750b18dc643623cec6e10f39427604190b0a1271b8c84e42018dc608020a7c083029d052e041814a82a3020c0a841538106054a830c4252125026e040809a8147020405147598dc21d6219fc2bd067d0cf615e833c8ec31b843b0475b8dc21d6a0a6c083029912b61f884ac88070fbc201475f8dc21d7a05cc2c101710b6615d82d88beb1b8c2fa45ed8dc617b2828c6e320a117be37185ee8be71b8c2f945cf87e6173a204c3ef0811101e1f78406880b0fbc20240a18102028204ec08101392a46040906089d31b9427444d587de135234fc69f1521291e1f78a46a2c711dc55951618f3e1ffa089c7630225457e2578568932b055c05389950119457617e8123059e038a8adc8550fa54566297915689ab011c22f84d50bca10228abc5b71599445e2969116a2ab048401e9153844601d2566c45f1599454601f8076956f020455b514f8876111c2b4514d8102063c85881c1003602cc1ea83e50136452e13382fca293117c1f784c9081128fe3108249147d292e23c85290b4e292a8a3c12f03894516020845f07de132421684028fbb230c3ee512b882644aa898c1212261450e1f29134a283010c0f5513f883244f612490e08fbb1f7489b513b8fa61fa40318093021244e60c181bca26b014c89a51378492022289ac05505f944c689880e48fcb00e404387e5108e21742ea83fca26709240465131803601d2450c3fd114218ca897c0870fca211c42e912d8baa105c1fe512b825e088c03e5125882a00e48928482a24f00c4893512980c61f6642387d8a24f01fc892c8732247443404351218836120a03fc41d090501f603e800f00fd447e1f7845f0992011c201511d88b616e424b511b8e36154283ec04d101107c6170868d20fa20ca0f4c1f1002a07a288cc6cb0e91445e29586aca22b11bc81a483785c2214441b480591862012889c02701d144461f78459080543ee0408535034643ea887c7d3221b230c3ee510b87e2115a884c7dd11861f4c88151078b521242882c3ef008e10127fecff50e2a3ff2881c03121dd416615e9058914f28f452a876f1499223644688a710b144062948568a1ff0f1441150fd863a071287dc14d0036027287cc15d02d23f0255bc18f156d43de383875ca1931c6c31a482380620854044882305252a9e1dd826c84e302040cd80a10b5e116c29490c9092e163455383bb04e143d602890f3807a01d219dc2bd076a0cea878cb9117121dbc5c650e7857a0cea451c4cd0acd209601a907e84e31e4413840cd819a11a47ff4803895e4392066c47108d2033479c47f5825e070a1e1c12503790f0609881c2851f05a48164211801e43a207ac03101161f7446187d321dd0336040846f08d210d481c9035033629ec81780cd02aa05740b190e6819b10d42349039049a119c237903503362acc775803101121f8c44888a30c6617443ef88b30fea1f7446187d30fb623044018825155629ec817808104ee0a3c2378469206a169c0268e671cd611c421983bf07860d241e0835b019a03d40a18211014e01847c0810902f606fa066cfbd02e242c40df90e7014a042406650ef842a41fa456c8ad0d1943b61958eb8a1d700740f550e9803a079a40ac8991029439e7de8ab71f01439620c83faa1c300e42ea90909117153c035c88b10e501a6035800100d1269684785d51349437e01c856d0ace0554257897b92f6023286ec0d321af22cc3fa50d5814e050a869c8b91129433e40188c110a5220e45d8882a19b07f413650c98b4a116c29485670a5216940cd858909da42a219cc2bd0671283e2948a0ea18b16d42b6428f851e0a4c12e820f0146003c00e825b03d543061f78041085a101285fc2430c6942a622d85bb0925428e0148456a143042407249778b7625da84dc25b17f9426622f90a89f4b1c0c19c4f4d87e61ab2421c261051d206e40d88c1108536962cb855095df135c0724aeb94ee070a572d09511392b861f7842b148d2b762098492908b229c4224ad9908e1f9256ac15d01152b3626485689117230c4454ac9842a019255fc5290b192aee0418ab7815e42c2559c08115652aae0188aaa9567014404e4aaf80620222555c43514d12a9e37286e10b212a8e257898e953710fc21d8a958dca1b842c34a9185de1aa42f74a8d82fa07124cdc1571335202601880648f970924045418b914e202207ac141028603d43e5818a9513010403d47258e4a1cc43564a6994d20222542c4d101c92a0612982a494f71c6c12881690c6a418c0454a7787b20fa417e4a7385820afc0164a6f810e29a6831863494a700c410a90988dd71bac3564a4f91222092525c19b0b11))) (q (q (ReplayFast.packedGroup 6 0x1efe3df87f0959b49cc208406b8862011c035423188d24a1c460406b886201ac93b84131ffe134420482310bc63b52118c46900621344204804d1db24a247618db10fbe21d4043848102aa2b34092883501ca08c4052800ca5133b64026803109a202ec46088bb02aa21cc438887510be1f54207907d00c6085c08480f3022203943fc80a52176003411887f30a3612848ab84e30a3a4a2a942c7330acd48f62f1923c9d8711a476152218bc6095420491b90cad01ae209806b1ffe3b5c76cc469006249fc9108db09c03178c32b486390c621d2035d2770862104c0358ed71ffe197c23480311b6244340438ec31c0221d441a8acd090138068868087047a187c70091490cae3dac0b290009c034a247b6815702ca4a2c297852d0a56380c70085e49d8701343ea886325092b362c981550a36150456690029b6301343e98861250901ae7ff8469047a10c4209928d1b623a947618ed51b5e178c8a484091da612bc8dc81650cae196c33b87111db2166c23f806b0aa94a367ff8469082600c402688c1117621cc43a87d500c64a3441a8231001a02f47b6528d8862146c944528b8bc64002944c15522ae400c0b28f6ca50f013404387db0fbe217c3ea9285882249ee301907ca4ef10c42098fff24ee134420485d1049249ea941c0310c664a068318088a4ff00c445d927d93da022293dc663117621cc44f907aa4f3148441a52779ffe198c124846924ed46ee0cd91baa4ef120c439910d155e3a9493ac0370111474e24191d310e549ce2fe907e80130024930527190a641b4933526f848611c4841526d8fd221541fd525d8e06439a87ac12921e92086310886f101a208492e525184864942935c7d900c906960d2809ca4d321541fe525da4ba04fa8c9d1930c65499e02784710125428601a83fb00c612bc850526585fe144a931c261046949863108243046d497e3108236a4630544918814ca4bb002c11b525b85f209b292cc709076e1d6a92bc3b502a1475601d91d48bbf180c20845d98bb2177c35652558b46159a929c6210c6d49463109096a29702748a5809ea49f0c6416c524d8f860232925c4c5243d49262d18568a2970ee48a5524782ea02bc0a8524588ae05443858338a4871f4c8869172a4830754016523f8b6a159a433c05700b20bf2293c047087e14e429b85e5081114962928527097621f4433523d84aa07a28cec461233948ee022846109a2100a443c01d03d920de41b8886a24305d48905239815e48de01e84cd0252039291ac4e5095948ce049906f010d1366231873909b215ba918c3b5112148be0258062a45b1f0c043522b92e645ea914c7f70fc1488e9119072a44f038c36a80e49567066c23c8ab2a44b04bc8a952238fd248868868088a43f189490ec6230d59486e01c920584c248148395219814e055c4dc521783ce07ac2f082d8a42b04bc2db81c524270f541f2913522a5484600e8074a41f17441fe51f5a3ea440a906c473224d2a160228a84a20b1184882520b8a0a07128f1c47323c5482601381eaa20b178c8825141a2820b62903d103132a1f42076c44722ad039e076801301cd48163f49203a21a48061208088a3ff04c40e251fd847a02228f7c4630bc2176c8f751fb8e4e1ab28fcc18f014547de29b86aca3eb1f4c88691e8a2171ce4393911722161ab28f9c18f231147c602181eb004e03928f7d1170ada15a43938946a3db0ecc44851e7a3ce440a8f5c15f028147a61208aaea3cf443c55751e582ca12d44c751e3830e024a8f0c0470bc645228efd06f20e54776430910d0119476e2168076a3b3118c3998652a3af002404a51d5896a0fea8e9d10d011547463ed808ca39f011c2f18408a39b063c05051cb8f761ee437e8760a3930edc3848760a38f10ec2248656a38b027402b82fca387134420451c1842a1094032915b07f546fe01f8051237b088c45551bb88f216328dcc6250c4646de25f84cf0d5946d6208907d0bfa0ff2835c12d20d546ce56c8086a363104c46e519d808213448ce5123a24621828d7c6cd0e8946b6053815b027d46ae386833aa35303f4080802ca34f41b404951a5832205448d1c89113d1468638a86690c7118ae3158552a33f006c03b519d885a100a8cdc7150cd218d28ccc261232e1fa404a51978c4220d288ad15b07f9420e130908322294656097807ca3271fcc44e51918b8607028c7d13500e94636410886ea31718343078064a31305b48ba51878b5a16228c2c2690671460e26386aca303059401b808ca2ff0114204517d82da44822f2c5dd0bca1ab28bdc4b5080145e608e8fa4a2bb010c8ae50d58a4243528a9c03f22a545de194823aa2eb02bc0a6514387aa450a8b9c031010d43ce09090f2a2e3117c02284d7081145be31087f2a2db148c461516b8096024a8b4c24f155d459e08c812305f945961f581c0a24f012c04a5121815e039288ac62104c208e287dc709076e0ce2003c1871372001c049505f804e038a829c08b209f26543ed4fa5843e089c17e43c187ca0f0255bc04b0fb641b404a4995a0da235e130907291a341b402588c984c20252463c0392121230e01b8994918311a489348bb88d24482459c46900fd138e36e84e291631b7482f46e98dae1ba23a8c6d90ea11d3e36c874e915f17e482942c785660b1a165c2b3059522b61cc904e9133) (ReplayFast.packedGroup 6 0x22cc6d8907ca78f014454853c5a21a4b62546c3df15194f0e0c881baa78313ec03e53bf816606340a653bd85a2079a9ddc17907c60e529dcc21d0392079a9dbd08b01154ed611182aea76717842ed86ac890b16542358484a7630f8c1ef8682a53310fc94c44078082101a9d7c04305a207b401382bf039245729d6c3810e9546d601a887310e221d442a885f0faa46d2851c0830a720cd4851530188e24c029bac45d0e7e16ec0be865b0ada17842ed9116a65b17043fa530d88424c3499644398c42091c19584391066062c3e2814300164b6a5b0c5a926e92d765ae8b630c022d829d5c03508460fea9d4c03907f54c0642f906d009e4bbc04984df26014e9e22d85b309214e9652181c2a747118c228863d0add4e860268410a73f09041308a52a73b119c854539b8b4a124a9ccc24f0111457e0aa915e8a9b0fec446854c8faf02740e1805700b229da148d39908de3e3c2388f0908d23e042338df51bf216a42498497082610bc214865f1eee066c04e80a1001e007402c825d052209a414d811f03850a4675880351eca085483f87d30fae215452783fd051a0a442e8823d077e07ac1f381c2a73311bc7c784711e1211a47c084671bea37e421f85a90336162404e80a10b1a139c02c83bb023e0bf40e183e504d94e5e2df8498a72b41e495f53938b82124a8d9c5512366223a9c8c43f09254bf697e808ca71f1cd432a43db87b60884157538d8a520b762319284822f03dc458410f822e0b74087538b860e1ba28fec03123f94e2601b808713da4c5a9c3c2f904514e1600387daa70711d427453818656325a9bfc30f21b54a560ae8006a3fb012c236929500c5444e021911303dd27c688691fc8b8f27c404341f18b8e07c27a0c4711e814df6585937b960e184c57b50a3a14605429bcc42309014dde0078886a6eb11d4249537388be10229b8c04301d24dbe01381eca6db0d145b5536b88e24bba8b1c6970d1e290c8b153698842120a9b3c46d09014d962979188a6c7061c8b5536182c6021a9afcaff16020fdc583535d972a2e8c1fb8bb2a6b711dc04e535982fe039a9abc6b50dd14d562ae86cd0e814d4e2c183bd0ebd4d462f2934aa69f2dc45c5834316fd4d2e023840897ef0d741b1835119e12fce9a5931d17e60d0c5fb531da6960d1c1a68c8e98cf4c7463385ff18c54d36025929300c927fe15d82c113fd1f3605380370f9a050a9a5cbf5191a0d6464b532f857a0aec99753499daa057475f534782fa0e4264dd347194632541a18c9aa68f4d1c64b834f191d4d1e1a4835b19194d1607c81a6a68705ec26b804501d54d061fe8a0709014cfe211803500c54cf601c8088a67711b450bc04b142e025299cc421084e36ca99bcb350c322efa99ac41b083e3b6a999c17d26631cdc2b5532f82fa0f8c39b838e800f41a48368473000d4cb62ea932b88420ff2916c03924594ca607f802c8f9b062c3f0808c8d1b1f3434653278aea22c2992c9c311250266027847101314c8e2368482a61b281c2415309a61a4c22990c7cd119930ae3038c2aa63f20a4462531d8c32180c6b7531b8c02185c30d8c7ea63300e44da83faa62f11a4241531580960192989c04301c54c463328a52a38300e48e0530fa1c23e5a958c423256126e683389b8a61b4c34987861b0c1a31ea987d30d190618546c6530d8c2e18743088c78a61744d403d5309a6124c2c6b486131ae54c2e30786191ad54c266328c670c163182983c67111754c16009800f020d3d062378f40a60719ac24248f5809623d2980c1830b114bfe0b292d925fb422c2a752fb8a3a11ac41a52f987d6451a97bc7df221a215c43983fb090212bc2c9856a8ae3013c208456b8ad610fc2b84101820203e403b52f588ee124a979c3df05554bc60b8909ca5df013c20752ed8a6a064c2c450d5a1aa034c1a78552a35b14848d652eb911a154a974c5c307c60712406c80d111d4b9e0ce81c2a5cb048c1f281c4a5c70fec970c88d0a9d4b7e0c7809ca34b46940a652dd8fc61fb4044800101254b6e310823aa5b300dc0b28086a5af013420752d5940e0fea969c15f25a300e4043465d85fe079a32ac6550882197244dc1150b3e200444d52cf8a6a053a101c02d14e6080c17e52cd8dfe1c0422b43a7874e1d3a965c00f003a07ba964c19901414b1e20a8480a58b116c2dd8496a5871bec4e852c18d76152c38f52bf8d760c2c1ad8838a57b0e741e552bb88b2436295cc38714490cee0a3833aa56f4adc6338c630bf2318295bd2b70c26181c6b352b79ade17f46b552b5873a4ace3be830d0dd2213642683caa56341848538857086a21d424152af88da120c43c8094a55b1bf43ae52ab88ba12426d2c51d1b494aa643c9072a54f218c45952a5877a1d82942c5b525094a8e0278092a5431c4432c529f8fe6227431a529d8faa428292bd25722e94a6e0cd81c2a29b05c48a6529988a2195a94bc1710a5e15a28c1c4bd0996487a26dc4db23054a566d88480823f04c408f82fca527469c3e85177903a44343108249106a022428d800522ee054209dc81d221a188412488350116022409d800504754a460b6819322e94a3e0c781bca43b197432b86ff24394a363e087dea51711e40cd809ca513066c0e0528787d6071293bc3eb055d49ce8d3887090f31fbc43c4ec3845e02526d8c7d910f1)) (q (ReplayFast.packedGroup 6 0x12bc2c9926286d71fb471790831be600dc0698e710c3e11b41b582b9056e41a43de804b1b8218bc439910d26c2391455dc5b7025e2a32317c421006e367c15884810906164c32f862f10ba2b649b080871c8a05540ab83df151a385c0e082af01f206447d2462f884200dc9d483fd095e18bc73f8abb0cda3a12841c0d31ce2187c23690830fb6214c43892371c2e367c158817b0b6e4a44729930d88be135c84c92a38a5614b49a8529180724b440ae8e4508424ea424183fd095e498e317856b0e7e39fa91bc175015e14bc9488e770b6e4264729926326f248dc6e052638b323a1426693330ad2391423182511cfd420e0698e7108da41b48418e1702ea14bc8ba81832545420e8418dc1009600c4a3450838c3e0ae415b9083010a428602787bca10741a40698e7105720ad4003813d1cee060c0bd81210b4e06f2069c0d31ca6420c6f9803905720adc021804f001a1ef43e987db10a64b4496981551c2e498c0578dc108464282841c03905720acc96c84b521054b7602193bca45700e491592d8a577198c98640d38c3e0ae415992bb1be600dc96c81650fbe435c06984af239e4a1295dc61f2576091472252bb88da4b743f4836b0fda38bc30f92bb1b82012c0498183006205e415c82b726564a34043532b85a2367c158815f1c2e02bc8ba942528c24c4c38685370232459c2f2821b275d4b7630f87ed1c5e0dac15c82b7221a4b746e0804b0062003296ed2d91be64aee11182451c8a0b440f485e3250b092473f526382be05a470b8e45015e0b448afc1212625187e1b582b30c3e443444f92750112022c6f9803902aa394c8af8e7102d239141688b42a2bf367c158845f22e2135c26a85d10bc6177473f91170cc615bc38886388c3f21cc30f94271cfd20ce23694528c3f11b415a82b722be187c228823b0f8a1f8c96e92750116060c6f9815522ea20cc09c8e16a2bf4aec1b5915f250a498a95dc65f08364c8a942c4611ca600e4a3552638fbe215c32b85d10bc6394c01c932aa1bb45140208e7121ba100a3f6c7ed0fc61f1412092628fdb1fb473f824122bf49d46f98089155e00e46e0919d1ca5437615c82b3095e13446f992d9006e420e0b290dd0fbd2b869d4915f25a12aee399846305720ad4942856b0a3614bc0aa81431c2d1fb6127846d056a498c84187c5000250521b5c36b1b82012c11e82b9056e00c4a03436b8fda38bc11e82b5056e0dac73892bb1c8a095473f92db0f8a1f8c55d8e67011249d401c8df315c2394a55dc7e308da022c96e927515aa05540c18df31576385a95dc7ed04a638ba40dc42b25750dae3f68e2f047a0ad415b825304aa391473f92db10360ad415981690e360daaa35c04f05720adca0347ed847a498c3e287ed11ad498e15a82b724c551a615c82b70f794cfe026933ea8cf11a420e93a0a8cb116c2d992f4a4ab14a492a54638a5e05dc2b7546182de0ccc0c8814aa2f3518403b917900f1518602a805320d63e9403e545f832614d40b7814ca8bb147497f488f911e2b6496c5075807e41d2a2dc9732301516633892a8a8af00e49005455807a44c246ec05111b9514e3318482a8a3014c9c18516932b2654438400990e241b4439881d04c20024464544f888e0272843c45d210d4c062949300a89b012c89d544b81ae00b22abc55708ad2b263ef87d51591512623585950901294e1208a52a88f1094a22c24f21c13d361f88f4ca88717f49d04bdb81962f6a3eec4830fba21caa20c41d04923b62a1fc031220650f68879398a877147423787f2a30b14e405091852849470e02291c2a87314d494854378a5e05c48ab5435a0da2322a19c429220950c628e8552a39f11848e751ab90a6217442b906d0fb221d404a80650502120a0a4c149235550be8ea8110a5df1064977542d88e6024a838c26120e22322935d26b10b950ae23a8496a853170424c54278cc622eaa12c0af0295508e37c871ea8431afc164541f8aee045aa0ec6d501be493aa0dc8b90dd1506685d88c4939b27343a852bd8206069a3fec0f106161ff495e54178b82125aa0ac7e30111504e28280e2a82303cc088540f8d7a0b229c5c6b72715503611181eaa8171be44e848f58dea1d423a7c8f522e50f2e4e1874e84730e7c4c2884b079508d684a9069047208d421b800b0285502643588b685c307cc17052b38d624acaa03d28d0111501639b856c95df00440108aee8df71bec3a852438062012c9218064a80717449165077a0ee0452a00c67109054ffe18d82d8908b0574195808d06d621143f053fd8866024a070c6d501c2280a9fdc6770e6a1962030c7d500c14fe639f8658933b05f44ce50538482414a9fbc165147d4fd63108a6e92072414481802c90ff00f443f53f38eae06742c653f18d8a252a9f7c611176d4fb6886887311754fae13092a8a7d309047ec53e7807e0b3411281e6a5534aa445d53e5a40621ca9e5c46d009608549e553e384820a329f0c73d0d5902a605480f1027d4d8e2399362a7bf016413653cd809a10749e688b2a7bb1e9c0e2537fa24e07d402580930062018c07883a526fd4f6e0e0804b0212060c949d29300c53fe61228ff8a7b30c9c45453d7952243ae00790eaa7ab2edc30e8b32a7a717242f653d18212164c0e153cf88da012c24193cd9b6201929e5c427090636c440453c9883a) (q (ReplayFast.packedGroup 6 0x228403a54fba9d640e2463c5d5082e231aa7cc3f3039600b2a7bc2bb01d153d601c9495a7324c16a4a87e2984f184c61344e789ce4c12a75c42129d54c962db81bc8ea31d44992859ca9e704a49ac52b184924ac293ed27d262d49ee1fe885310ba217c3ec927b28cd53c60be856aa7cb4f9424154e38072538aa77c31505f953aea7780390c420924a7554efa9ca3fc2a76c13b10e553ae33189a4a9d300e495d54b7807252daa73c4df0bee10324f8c0391c2e4c5c2e8887313e207aaa72c46913db00e490089ed2795538e9f29316a9c300fc46e54dfa9b620348d654dd87c6140c0e254db8a4212d40ad854e95d7170c57554d98dca1b842c554d7849a1c6c31c54d583ae039aa69c4fb038953460bd80e4a99f0494317c1790c5d2b360268035159953363ca8a64a997063c97853afa83a0b64367856a825b00fc09693ae9143087452188a1013553261d683eca98f1b7c28b54c5875a09b2a61c199032a311aa60c7110ad552fe0139312a97b0ec43af5359899a4d62958c66325611c2e385833ca977072c2e750bf8c4242fa1fcc5d107f152e6075802703dd02fe05f87bca96f11a495d54b5859e4dc2572c215164d049e0938ae4a9670e140f648a18cca228292dc2f524b552c651d8638a4c32274002909524c152be059802ca95b0aec15f81eca95714242818566a9531884a1d508f8c42423aa53c5d50c7152963098bcaa9472f2ca50c607178d527e15d82bf0d2e1aa42f381ec823700f408d80ad01c9311e112821d05f905ce0b9815084f70a1413d8c46a93b03e417e4ae5859e4c4a450c25d0baa18841218ae5000a22820b0c52102c210e2572d25115ca4982a4dc3b304d952662c287b4a92f009c0f3535985a24d629dcc47903464ee40a9507b848641eaa4aca3b24a14cc60bb85b52661524e057817326255246297814ea91f52342b4873d222d52362b6856b0996445a923c52f248d522e0408051007e29ca920c1e5248148260099208977b2ef45df85ff17815226845808c834b015c0d2548585a25212a43c2451dad52160bc9480a90710c447d548187be0e52a3fc43f08a219628a5c059229551f613480a0a8f7063c0a75479a8f205740b48fc4a8f33ea40af9002a747118c32a93a30cb54b8625a92e123a93a860ae81631d41468e0c7852f02e242740a7801b28ea468aa3bcfcb0b323f3aa3ac2690332026a867d1d5219e46b2a39c46b208151c62ca859b1df5516ea2d91d4a8df49f4241546d84ae399aa35c4630ca611442b34e77887639daa29c04d2369510e29187f2a82b04241078068a81b1f7c3ea87db10be11bca21907ca523088494854078a4214747dc54018aa2155421983f709014ff615d82bd07254fe616082bd02a14fce211804303d207bc1078027262603ac08484af00d2456c9d553cb884250029e1c415262d4ef60b8818f213a4ee600d809ca75f089403a536188264cce2e092f4a6570cfc1d9809ea63b02bc0b9804305a203aa98dc6d3024a493a8fbc53923ed281e29b93b2890f281c24352ef887e4b4e228865a890b21cc24252c3903e369295cc4790336028295ac0170056079a948c2cd03d14a3621d84490cb54a161c6816f067d471652191c4a4df1b9408182fca4c7118c39f817d141d385e01c88bb082a385a91cd43b10e148de1fe8a07289148d616881e884731da411c4845848a21125fbcbf726391f360ab87cc846300c4118517b8d624ad28bcc04f24dd456623892eea28319c49e550dd8b624fca76cc03b26c12b561288ad498cf4c6c63342b9883e3b62055c2b90155428601d917a8df700fc9dc457188e215c21d1c3a30df5420e2de93329d870e8c9614e858a6248d2070c37b01c139fe36792b89bb303446ec4e7788921962738ce170905399e23193f89ca70f7c1574e45a28207a2717d1430389385e50383fc9be705d491c4dc18b6612626cfc4750b5e421a56ec52f02e215b2437c183078717041e1480782da0644a1283ab037d1fb61ee81c48f8f1b4c2f347c1807a21fc090816d22f2450c9e1462f85a2039a30fc03d024245f215bc2b9056e00e494692d0828b00fca0640d383220f540e040d185720adc30f8e530072034496890a10fb5034630f8e5300720ae415b804f0f821fac0698e1701a2060c0498473032639da068c0d11be6034c70b861f1ca600e415c82b7009e1ef43ed80890f821fac3e3815522ea146c29a8e7708e63b0c43740d38c3e394c01c82b9056e034c733804f0f82201c3f587bd10a61f6c9698e7108b616ec0a281871cee11d42948add15c1051615c82b527fa0512068c1550c3e394c01c80d31cce0ae415b82b302ca058c0ab8e711c8a385c22d85bb0a5e15a4257862f01124c643ed87df08261ef486b8049009603446e0810922a118be297856d0e7e4a122e4c5c920a1187e30f8dc101a6399c215845921b9187e15c82b7009600c430f8e710c5e37cc94692d88c5f11c4018804b05720adc946861f1ce200c40438aaf02be05a470b8e45015e517c73b851d0062012c15c82b7001a1f1c43787e9045e449a30fc0d31cce0dae214911e81a7034c738836b1ca6420c6f9861f1be600dc15c82b7228a370402587bc8c3f00dc3ed808702aa055c8ac8e1686d7420c6f9803701a639c430f846d08420dac3ed885310e24d8404393a907fa12042418e4502aa) (ReplayFast.packedGroup 6 0x4004055942e851f44f41478a131de205a476a4a1382aa010c89e803900960914800815f024a17047d3917d287212bc80283fb08e6215489d428f851e3ffa1e1cdd51e4a08f4551804302f6569c22d8125099a0f0c50994d122fa484c1ea80ad034d3c9611e8aa3008644f401c8f4902aa3c948f8815f02d23e9c09280af2872039480284af25aa51228f8d13d048a40027a4c46d227a00e491680870fbe44343ea88730906183c98a95a49e4b08f45518043227a00e409284cd22424d24266817b024a039ca8086cf0b6e11b41fa8f252a8e47c42f395130d420fac3a14f25841e44e49a64aa3a27a0fd40bc83df2af21b44107821b15463c945098ee9205a490c0af812529263eea792c17907be0b441c59543227a00e4abe885d0fb254c46df8ee90b76070454683b522cd2a8e1fa81792af20b441ef913d00723c947a48ef1024a524c0738aa31d7d3d26a89920f27e53c9609293589063116c29784cd1061375e0bc958e9bab44f47a48f3d047a375474d955121d21744168922d02d23c926ead13d1e923cf411e92492b3e010c89e8dd71baa0fd40bc83df05a21b441c5820f043652142e881ef004e4c4c15583b322cd521601c83fd245a21740af87d91e2655d40345249a27a3d2411e959f02f20f7ca4282d12492284c79b524987ea4fcc4c581252a413d2689e8dd71baa05ec7a482231c5d3d2689e959f02f644f474d94db24923cdc11e948505a21cdc9f98f490ba219b470b557984461b42a6dd13d29b63cdcacf817b2b1d536e32f84cd227a567c70b85d12af14f468ea8859103e1fdc25a90cf014e536c0c193d1019d4e8e2e884af27455676097959d085e01f414f8b48a58f11a496342038406081c17e55ad8b82421aad5c245201556a6153959785ce565aa01c4630caa51fca01856cab4f09147ff55a5848a3b52ad1c22b00193dae89e82451ed5544e025885310ba215c83687d910ea544aad0c0c507f5567e1228f24ab3b1704acdc42f093156664a58518a60311d42d29300ab2f0b9413a50db861e012c893809303ea436aa9dc6c30e8954de057816d02a151c6a388eef0b323bd29c7c2fb04e949262669536a42714a40bd9248a3d700e40b494890f912b360bc87fb87be07123e4c7191b491d1e2348acc8a4b1ccc2de87b68977095c9c7449f88a215ba197c1212425061601e953a8157127c3fc87fb127a02ac3e48747030a149419791eb0975436e07883a521b556566af87811a61500e0aa9402a20316948805593815e56460b680e2ab1f0f7c50953c186e603aa898c129292538be090803d00ea38bc090803d278244c2844c2d125ba009c844558d8fd241b442a887107f6151c9b34487890e0ff22a0c5410fe52a8e0af8aa2aa6300e4a98820f2629544e917846d26ce024c08485932a25562e39f84630cb556266388c750eea314aac3c73f274547c61fe83fb0ba212bc8f854f7858253daac2c2bb057e079aac1c18324cd56062178b60aaff21cc991557d87fa0fec2e884af2af155ee33d911caaf3010c12982d102fe52e2a77c2bb29dd54c601c953105a24b742e8802707fa4c4c42e81090fb248ba368c04305a254c496e802703961b44075509d84a605dc904909caaef174487555758212524aab9c74d21e21dc43bb8bb6aae31054aaf556f831e054aab6c16f037555ae42f92d6aad305a40ae8fb6a3474ef421d91a2a323063c0b79190aa7f05b4a9f55678a46057421c529184a64a4294dd2b904d216b40cd94d92516016423c811f238a0f9494d488991123692540c3df150125ce8c089732141559638a92809af335e46c787891a81529e3889281a502529aab1ce191c3a0bf2961caaf02d24b0c3f0556188e61fcaaafc4251dd9557617f81ecaab7094c153508f9476423aa58d4b10fc5556600e801500ed555e40f8552aaab1a8c3a05225844643ac9125553895e1c44aa45551844643ac8aa4a138b82284a874c0430242088c8749152aa9f16ec22d856caa9b5504805529380964a4aaa5cf1102ae3c12a9ec2d12a7955262db94f0aa8f05ec8f855458e2a2f32aa1c2bb057a0e2aaa0c16302d23e2aa9fc0af22b954f6a5f92dcaa7705ec89855398e2e058c53755378b764b140bd914eaa6b058c046553387be094c893825d054954c61299234aa2f0f7ca8b50918ba24242a97c6df0dc21ee2a96c46d28dd54ae1248aaeaa53105c89e528180724a0207cc1c501f20702a93c50315194e5e33d9396aa4b094ca42552388da4aeaa90c7a50389547e74b81691d2154768fb8152a3af02243f187db0f8a41b48eb925eaa374b54241551985ce09d285bc121216d545e12982aeaa2b4a940df51a78306469aa89c183037d08d6195815d046a4742a88d10d10aa2b82a87c445087a125aa86c567128f132c4a3550b8a5e05dc2b655099d6212d4779549385a2524a451c45b0b66228aa75c157010d44b60bf856a8a4b148429248c7807244b2450d4eb11423f8c12494eb1142231c7f155078b861edaa82d16d1f7952460b89490aa070f8c0b781beaa0316dc266856aa9ff07041b8c3ab06e22242a7ec17b0ad551ee0b8852f28f5534609284cd29a153ee0b2871514dd40ae7db916d205502fe05f8062914353d4450544388de510a450c8a129d63ba4884c03922124802450d4fb29d639b4734812f00a2538401f812d0826))))) (q (q (q (ReplayFast.packedGroup 6 0x1384723891329720ac46e782451b8639cc21084e1007202243ef832d0faa4c64257869705c60afc15e82bb04aa39146ce820f1bea3864034832b01923232489d4b9200a0ac2270c4211b5a05540bc8257057a0aec1ef838d0e2213844898e730072021c3ef885707fa443443987e1103e4794a00859b1bf5373e03794b9056217446e78155245a401499c4dcfa9720ac46d6806f0ba200e4802933907fa217456c8089048a391a6d6c2bd05760f7c12b838a89c3095cac642b189c219c41584d9d80863674a0a94f685630af4a5c82b109c2197c15d8dad084600d4710866d1c6e170c6e78d9d1bfa377498c91e5095e4d9c7144e2185de0b8c1144dfd857e0aec11e824503de3884021958d28b1373e2e883fd10ba2b64044823d048a388439a83e307192a8e39f94f089c30ac455184e09b3b0afc15d804303d92a8e17782e30452108415f804313e1138615894b909c210846ce8ddd154647946e78e292a5a08f4122958d1c41367621094e29547108415e8ddd23ca38a4a3d8dfd02ae43422f5c2592b19138601a803b1b450ac601f82b0865b05c49f942b19546017435482ef05621aac17882bd057653946ce8dcf00a2522c5598421227623cc2748e2b11e222ac47d85ef1bfa0cb44808073121a138446d85eb060a41da551c2bb05822a8c09080e329ee05542578421131d2a8ea5c8aa308da0afc15d82592b1a07bc2e8842100720ff442b8875279651666ee91e51c512a8e21080391546377412095a295472a8ca2c91df1db15166a2c8e20954700ec551816304c23882551d22d010e1f6c886885f10e62a8c99154dba37e2282a5cc2ef05da0b8c1788f6a80df3a04023806f23e30bbc17194b92b3e0954114406f808e01ba489c2bd0576095ca6d490b8bfe186459b406f8d520bbc2f191cf220a567c03785010bde47c4489890b0bf2241aad1c67124f9567e15f82bb0bc607b2acec23d0571563e15e82c1031e05bc0a5558d857a0aec39f817d072544ee15e82c1227552160409484aaf31af411cc239058d4bde01c922d0112055497b557584c2376aab6c46911ae41b443893caaaa319c410a93cc96d72dac5ba834f171d4fae33893eaaa8f10dc2a955438bce07baa98c873284d548620a8090aa270f843a453fd82fe4ff2a6dc7350719401612a9004a9730afc15d85e303dd40161119004a7fb1cfc9fe45c7806e171aa17c4cd285d4ee629a93b8a90b01448f8542f807a04a4a7b4b6f96f62dbc1a18b88a7e714bc9fc53e188c6487439c8654a75f108476f4173815e0cd40b953a384024f4c2e681eaa73b178c23091c2a0fb00c41688043009a41f4031820f0212417e82f92dca25344a442e459186324eba275c58d09d616428a4c0472291400680087dea67f21cc43a910d10aa1f548b993ab018a4cfa9c4c8b910254d9e399946aa69316d4399846328d6460c3294ea188c63a8296ac5d128d549b643993788b97172c3135249a43e562a907c0af22ed2376020842d11b947c61f7804114e544ee0c7809d088e054a874c18322d9434620d9388a13b1a8c3a141a588f20692802c03f2b09400642b84009f4f055c7d14f8d885e51927b5ce811d060bf27a4c18f2ad93c963728512928325040ae81691ea53b5601c910d10aa021c1fe83fb02aa4e8a75ac153029a05bc19c4ea18e7e542a721c7372a151cae39593e09c5f1a648684def8e861a4c3134ded82f20b441c54dd5898a02c407240ef85a203ba6b9cc671ae635b43038c64922f2c2457e8775161d0f0e231891685af3a8475a81571d4903be02180ee827b1734722409181220f0cace82d6801704f40a0800b086e08ea16bc2d7012244f401c80890fbe215c1fe87db10be15c42fb952d20710f0e16b8091227a3bf401c80890fbe215c1fe87d50fb6217c1e19314954717dc2b845d7856e48222d2c1930b5e0702055c45b260216943ed885315c1024604880ab245a174411e9224815702ac89e85d702c6402404880ab0bae479489e8abb2089175e89e8f90812302ac16b913d1dfa00e404885d6942700e42ebc0870fb6217c9169243078717f42b84091a27a024477e40c1a27a3bf2048c091227a3dac0b19008812344f41ef80c101220f0c8f290448787055489e80391efe17040e281c10212060c23892928123055411e83df009644f401c8f9102ae3f341e185d107fa214c42e906d0fb248bc08480bd0f7a16dc0df8183045602421e1c52f07be012c1e185bb08b607140e085690212140c0c1939d25250f0e29793bf051e0f7caa18e650b6e0adc0f49209213a517c0a8818320660dcc23994f1012612bc93640c187be055489e803908da544c1fd80c11bda37bc1e18f872b1a151c9b391fd10ea436c3ea93148183012c06043c380720f7ca8983fb095e420c1fe85d108da012c89e8f930cda4f3c991820f10e221d483687d5012648bc0c18109213a06fc7ab85a7030e3e3216bd13d1e8d0ade110821b05f90a3e0c883332921030606080c5267648bcad187d281df0ff41fd85d1095e52e2055c043047a0fd405582232aa243a4ac285d105ae48b42f381550d3638ba055c23d1baa2a8c89e8f2507860a3cad28039010e1f6c91685d70ba6174411e8aa3008602ec89e804b2486083c10b821303d6071c3de82450072021c3ef87d5245e03bc02582b710ae1f6c834898f1c86) (ReplayFast.packedGroup 6 0x35b2611cc1f18f235a43048d88983f307c61186030c36359a611cc1f18c2180463b4c1f8bee183c3068c62983719642f34be7835e06d4af583ab17ce45d462d4be7888e1134aea4be587560ce25f1cbe317ca306c2be8c2297cb15e42bb8c1e97c72f945f1857517cd4d6e02c935aabdb0164133809aabd70c641d582d90d220ce2af4d5e7160a151458055e7961a2e9c2a38bb8a897016404d41ff81ba512a0fdc1ff03f54dfe01a84732486479404387df0faa1f6c836937eabcb059411855e3883622ec431936aabc3276c2c355a382be568aaefc12f085a01f292dd25b15d5190e321874aabab10fcaea522f9c6e1f6c3ef906d0faa10648f2922f262a11c486d55dd88ee4b12a76d2d1281a48b2055c52901551f0e01a87c3155d4c0e23b9086a5ff11b40049302a4df499c9b585770901465683687d521b62022489cfff0cc6106c8ca94411da246fc790932310e64434a769137122600dc0578f66a32b52dc7ff429980e60c8c14c822883f707ec01647058e0a1d62846c4b525fd3e9601c81692499139e0fe8272844f45147ef415b82b6423210fc5bd0e6615aa0cbc12f232a089c10f84e7033a065c93794c71f49139e8ca812f29b2070c8a183d500ee139c7d254eda27a3c84a768fa0abb7180c63d55d9abb2576c63c85f918f9576e30986071b11576630c85ff0c1631daaebc61916fd575662d8339015e14e492255a388d200e4ad18e36a427133490955d3832e57460ce8c46a24700c48918570a9db11b4a769316a53b215494e55cf85fe1462ae6c16d0379572e0bd95caa4cb0ac4266817b0b6e046c6ea84e924c9572e09282b12a0216dc85c81bd06fa0c549c2c3af07d910ae21593851035419e90c906726c557262ca81650b8d42ce22c842916c1301603195110fa52f6e053803b02ae42cc9d44bd597aa03145ed4bd597aa03246025325825e4c92ae3c0872b47568c89255c5882e4ea2ae1c41723c949562659254a8a3175480053858082444425f85c1025e4e4c03e919f27e2514264ace3702be4e12647c5890b1614cca3d4363992a323c1b483631a0d323e64a8ca306ce323a64ac35d06c20d6464a55c1a63e2742a02c1fd28094e2607b818927121ba21e8c2bb062e0bf21e6c3d105b60f32678c36506a633c2adfc477092150563b88775190533ee1a2835f06ae33ea855cd4d215650546a5524788be491a8ffc5c323fd50061228fd09a9b1d346a652578ee25002862c463218947c602391f087b7094c1ed46c1815e495a165c6c10595300e22d8c02897719dc25d550182f65402731c0691cc549160419244a6eb09649ba522188c24882adec70508ad09ae13593c6ab2b56546b155bb88b24bd2adcc425012156de21291e4ab6b12bc8e055b380964702118c41d0461513e028818f289e47ca84cc52f008a135c9b29099036245f2ad8c045024a13448be556b83064bc2939c46d009649cc9bc54eb8aee401a4cdc41d08de148ca75899b0fb615dcab555af84c211cc0c38820a3ff0fa48ff4fd1849209047e850718002001483855a5a8723e82a83c3eb2a0d568e3ed87df10be215c2b885f707f9567e01c841524f956461fe888d0aa156363019466aaf719dca96c73328fe43126d8c4831b6248ba459c031273219ac88688731165538e01895508aab12d42aa53c1808a4f029c9c459272550f610a943d2629294e12e8a52a97350d43ed54b388ee4ef2a29d1610a2d4f4623491db8832514a8cfc04123b5423601d93d0a04f004c8cf4fdd82ca42348c049a99352409c3378fd8935319943308fdc813326a404c548ba96607aaa3dc3bb0eb54d161dc9344802b007400a8078a8c741dc136542da82a42ac6cdd4151b3535366a690ab282a50b26a6c76d0eea1d9c6a65459877209ca6cdc7811b3550563c38771282950b63b687651a9150563be8d98a80b0ee493754018eca1dbc69e53f3852e0c74a644ff79f423d9c8b68ff6a00300e4800808ca19f105c867426b825e10bc03e85c109320a640fe93f329c209aa9f9c3ad07724cb29e0c42927814e4e2149392a35b061c8d6906724cd4f2e03290db245d4f06268911082e714e40b9499b806e266a5fbcbf728c5431639990c4817f00cc05f539ba8fe15b28ebc24f04c2475a9b3c5d10ca9491e26b9212980f0164a4d80a0980711d49cd41a383461632600c03101192fde0bf80af2782491a164c2c902d6203c41642cb860a03241654bf397e62fdc6038c01068a300a603c3570696301a99cd33926ce34ec3ba8d84a6cf1dcc3c58d4ea6731e1c3c2876d1a7d4a9e02182d103dd46d6ab98bbaa31b0fac8055177809a11a421191b5279544ee23b957aa0ef027c1dc809c910f00fc443807a9c8b178c02381ea9c6f057c04340ff895603fc05c4e2b8b6a5012714c477092d3886025942c9bfb10fca0b4b2d96722cb41418b289bf74a9ca334dad883636b26eec62114f5373e257858e9b5b376c6ce806908da0b049918873122604ec70c4d9d8cc601a2646c46d02761fa43108249226e022c0028001012604dc09c918d25b5244e886846d0492022c0aa9176856305ec09282b0827f201409f406f807a01ba11dd18d047501be15d82c102425642034c06900de3952270c2bb05822382158c4cd01cd01a6a5c82b11b9e108403491e5057e0aec12a81ef008637d2034d4b90562)) (q (ReplayFast.packedGroup 6 0xbec15d814f259e149c223843f08a213a432d850f086237f43cd83e715e904d6a0e856b18fe308c0a792cf25de305a038cd6d063204d45f381ff05b62e0c5f38b8100e22f9c4208b2a8ea31bd42bc83a90ea121060dc8be716f62f9c06c831900da0bcc1f681af0a962c543b18b51117a225c2ce85790632036403682f307da2f9c5c2879b2bad0b6e0ff831901b201b4179807107da1d8c0d788410a961aec1aa86f9120e232c46288b910520cc416d81af16410cc61d0833085b72d449ab82db13a204dc5884841967a049418c82d90da62f0c3098bd083ff50745d381b5037250742b58ba300e20c6406c806d05e60fb43b181b5035e2f9ca0e854903fe30e469483a1026e0d5437c89d11f462104a1288cd05b21abc48341ff80e2152418c80d900da0bcc1f68763035e2f9ca0e86b1115e0c44309860703fe241ca0d88ca83ff507418c8a1d1436349469386d303fe0b624aec579075223d2483c355284522be61b8c4f074204dc1aa86f92b82508a2c8d0d30b390f9e5f18573063213a40928c8280e30c6403881358d9222ba038d31b036a4df2036c2bb18f60bdc0368a7705fd01b62c8813501ae06d406c8beb07ce01c4036807303ba073c4ae89070c2225bc4b6802c920f259c483802c92bb25744af802c97d706d42c8931b26f908165f5820518512fae6128beb0bf22fb2612c6070c2630926b6c125130534b658086b5161531e6028809a986b2c3458787651615303e5f58bf10c162fba5ffcc2f0c1e30a25a8c31126ad2c0e3bd876918692bd67778fe7202e511c81f413598f60ebc5f3813508a22bd209acc7b075e2f9c09a843f15eb06d40a748cf96922d543088b50826b06d409a43978a5e159a09ac1b9026a2f9c63d83af0296509405b92cf09d20e5a1d1c8cf07450e5e18c82d90d925074287413597ce31ec1d78319284a0b6436986c90d5e260c09a8591181213e45ff865b03ae0ebc1cb81b917c62c2c5828b0315ea2c3457b877b06224e225ffcbe718f60ebc27c814f0632509416c86c90a5e260c2c88c0901b250741d781b907b22c045828b0d04b62ffa2c8c1b90b2118363068c788b23055463d83af1a5a302406c8be7283a0f6409289830b22308c63f814b029e4b3c00d8447087e47e46078d6d092613e458c900702c63e126b6cd6d1ef63e147838d6f1f1535b66b681632016401c7ff8d6f8b3209845af4c1784b6305c7e98f69200e3c8c804803708e6475a611c1551846579a6b6cf0702c63c8a607cfd302c63d825d8cebb02ba3b4a592c43b087e163258ccc0f17622c942ba8b189ad743e48034d69a016401c2cc8ffe976315dc2bc8bb098f70c6463d4d2d86320eb463dcc7b29dd08d6122823481af0c6406b8d6899071a5416c4bff8b162f8c5ff8545190531fe0aa859103c131de71f81691c99250609281e183c225040b28fa698cf1eb417f4c2d9fea30ae0b28f66893f110424f4c17982e2e0c1a88b56982f0da41aa8b44822f15f408b4c0f97762ea42be8b1a8f631b7c37087b0981b30347fe9008981b1c6438b9018978b303460b8545181d2ef67778419202d036606c83eb05fd28961f785e69217357c3018c5e8b9b2ef46b98c670c0a187463e43d187a217345f685ff17dd173630c8c2a87a32fc461786031859036698d80d883a70fbc06ec6450bcd03665f38c7f054228941e881d31216037406c81eb039230245e28d2d0a12173463b4d2d97662df43b78d2d17d6181c2e68c249a5b0a841f5900b06a22d42604c6e1076253ba485c31905b21a4c3478c7f05420f44875890b05760f54604811e99071dec8214c7f92160f4415481d303c64cdc512490b944a0f4414d8c8312161864a50490b92162ce2512c3d1144a0a6c6418c7f18c5320e1d686e3041253ba63fca2505360f448498b3b17962f263018bc8977b35cc6338d910c12320a512cbe7170228945de8b55045a2d925dec3d103a6078c12a82a1120e2b1c6148c631b1a2ef40ff85f2977b074c5f38d2d1306363c1aa90090cc24632512c1d3144a1b4c5e043d183ba0a8c0e9831905760f5482e8bbc83a70c640e9821b07aa0f4463dc68f115f049416c460d915e18346b7860b1ad9074e63f85d117ce0f540d781b518f610f421f814f03a6362c6c48d6a83c3058c4a041d38632074c0f082a118c61b8ca77820b03fe35a40164d8b98f610ec0d783d50ba243ac04e8d8b18c60aa410482749b1731ec24683d50ba20c64092812f05b21a3ca7781c903d6011c2184c7b87aa174418c8c7b05420a6c875812505b21a3c34994ef181317b485a4bff8b162f8c5ff8c0906a6401a6c4c6150c222cea6b5cb9d0c262cba63bcc77256d31ee0da81af07aa31fc2e88be70632318c37194ef0412072410582a903c231ec222844703fe00b40a78d6985b21a5405c4c7b8ba2318c1ea86e329de082415481e104164c24a0e934b18f5359e0b18f7098ff1744a0e844b00320044011844303d64d2c150930918f706e424b88ab086131de63b85fb0c2a184463f4c7798ee18143048c7a98ef31dc30e8d8a98f331e46b38d890c2e362a6b3c6050c02363263ccd6b1ace17fc6b4460d8c1a18446c84205985a17f45f841ff840a07fa631d5d920aa3634aed8d8a98c3152c2a48a7c83ff082c0ff4c238a9615245d14c1f983e308c6308c7d0bf63192630c5fd0c2a) (ReplayFast.packedGroup 6 0x2092457c03f2959210615d82c122bd20f673480690c521a02408c91d0daf1dc448a442b807e10aca4f46d3a0f62274452906d212a2b6483893988c3b480c3e94585921a24242b5c5f91229115659d8b370bf22cd2188c15527f10b0e11195de83b746fc0ed41fb8c0a2b1a0edd4db290a388a07fcb7306862e0a06fc7e3119e28ec25794c10c7103662c283bd02061d7435184e880e30e94078893c80db01b40d780df0372286c038812501fe1b9427881dd07c60f4c1ef837906f60db41be834103b607ec06c837d06f20db41bd83df07a60f8c0ee834103b607ec16182bb119a09047cd814b029e02dc124853927663fa2161cb5712da2d520fdc8cd1fe6232c7e392cf029e43dc12081fa81ff01c40ee806d07c606bc1ef81b914360de41bd836d06fa0d0407f895f03b60b0c170c2411fe50b0e1618bb917a22ebc5c18b23115e2bea161c2c3176e2ccc5bd8b1b17521b5c1888765115e0ad41d086f901ee2eec4e88c0905c220f2161c77b17022eb44208afb1641076e5198455161903fe038812503ba01b41f181af01be06e450d837b06da0df41a0850301fd075676481651d4503fe40880ff1616187457b40ff81fe2dec5c08b8316f22c5446285490aee232c7e392cf208503fe07f8b110c3a2c8207fc137074203fc16193d481ff2cc430e8bac81bf04bc0dc8a1b00e21b4c036837b06da0df41a0856b01be07540f2850309e20f7c0d783d307c6524407f895103b620ec57a49518ad613244a8954f120e20465bb8b93172a2c5c4088afe95f70e841614951a922111c29490a921ee25440ee82bb29de47bc10586850b992bd62b68443248128ce4668b0115ee2c346968b0b15f6508ca048b50936b26d45f88c150c3630ba4dac9b517d2185c5f749b58c3a186460948cf807226d4200483b87e20fbc21e856d09b918c63878f4c87cf1d9459f41c9893e399a06ac70f0bc902e623c81fe80e30724282806d07be072406f84af00e201b41bc837b06da0df41a08109017213fc28184f1035e0f8c06a42c381ee15dc31840d5858603541f38bb917062c8c5d788118aee04dc1d080f70c6306244098811110620ec271868b06610f9e2a48bb327de2e5206acb0715f22c345858b050c621dec06a8f92817302e403888cf04820f9a467c06d06f2072428188ce92db1dec5a7458f8b1e2f12483c4172669121e21184868b1f163c2a585471ac5163e6ac85491aa5035601b80d4839306e40e44453875e0eb463c41c99436114c0368379119e01b41bd837d119a114c05c8071039209242c790188393286c22980b900e201b41bd837d26ba4d7c0e481af06f60db41a089070c6225b40a792cf088e10fc81f8493205a0f7c1f1859904823fb24b6c2d112d9241e5e08b7d163a1dec35886f906624c7c4834a1b80da0f8c17f496d9f0e055c7e144538a1a01b41ef806d06fa0dec284845309f20de41b68341035e09044afcb4d16ae2d145aa8af916962d3c58986f90ef64b04a0c941e88a7142405c807100da0dec1be810907c604bc0928453119a3b247b0803312bd259e2368db092bf3fa47ef8ff30cce1a149e68dfb0bfa2efa3a8c8a11fb1114e209837b06fa10a44668fe91d923d847eb803320c2013489443e784923fa20fdcb5716aa2d645898b4f0eca1d420edc453089a00b20e4cba717860fdc5cf40b9837201c4036837b06da0df418c82bb0ad6037c25e85050a0613c40d783d307c6524405c895f039e076c82e81c905f60f9c0fd85cf2919072660494ef0b1607224afc3e307be0dec1be89672a9e257a4b3c4472152257e342930892a353640e440ff81fe02e4253850e826b00fc875807880e301c4604806d06fa0de4977837b06da06e40d783d307c6053c09a94ef03931b7c3728b191c2239f406cc8af108101c603683df00e1035e17d914a80e301c4036837d06f219541bd836d18ce04bc06b82d12b0e06e497781af07c6053c06c81c9119b308caf441c99d763f1c7cd8215167a2cec3bd8b3281b3210445788cb26f5035e097806d06fa0de432a8c6706f60bcc0dc8071251a0db408484af0daa037c0e48e452412140c27881af07c6035c0ff814b087e1174231858909ba1a8c3ae8b1901b2233442088af1fe63bec81b91411e89233675e8f552bca3ee2465c15f02ae3e2a457c8af118a04dc582877b161923165c1877b16f522be58d877b164521065858b81026e2c8222acb050ef62c2a16dc43d089e196a0ffc059013904d69468b2525a6163206ac16525b248a406a40d99f82405c7c28bbd17b501c60ed806d06fa0de40dc80710daa037c281910501ae118c0fd84a709b901c610e807081af4a3406c865480e301b41be837905e601c41bd9587037206bc1f180d7239e13e4218845d0cb61894519875b1632410206bc06d06fa0de432a83e305fe06bc946837b03720db4168850f01ae036624993b081af10fc0fd814f01fd01c6036837d0372308c1be837b037257a2036d41d17ce036403681b9035e06d403881fd289635b409281dd03ae04d4af48be701b201b40dc81af036a01c40fe944b1ada04940ee81d703b604d40ff80d705b60f9c0fd865b280107ee221843d03f50f9e22a844f03f50b6e4a8895303f507fe5f380d9063201b417981b9035e06d403881fd289635b409281dd043a075c09a82d90d921a54a0e856b07da))) (q (q (ReplayFast.packedGroup 6 0x420c8ab852d0a56117c11e83191b9a4d4218cc3df0b6e0e2c54682ab01f20c6243cc4271746055c01b815510f218a439f926300d2259c7cb8faf0b6e11ac4e8867128dd2746231856d1c0e08f48f792ee92cf18a403492630e7e118c2db94f10ada12bc228931913a208f432f92ef2a3611ac70891ee90f316dc5d18157006e2eb40aa8b2310f23e5c7ce95231e1521e601b8157049e3ec47898879275603144b3827d26752c8e5d68089221a2c8c78790e11e252eb623e88a11f2e3ec4335824f24f92e8e0ab815517452ea6236804b12ce4c8c0848871234e06fa1c5c47d0cf90c661ef826904ce0cfc1c583192ac52e8e5d184271f6644f47e64ba388c6095c39f92632af6109c5d14ba79b0a361c3be8d3e97473ecc7e594771daa11ac9364ae190aa443423185a70a522b825cbc323064a145a5c9c63f0c96115a5c2c38d19363f4a5c1cb8319461d946504b838ee21dac65f4b81998632943be8cc096fb53dc88b84631baa47ec2b74b7b8e7e0722022c04508be135c5fb4b79862a0c740f64b778e7619625b3c6910bcd2d9601a8e7096bf48c48574b5184b24a9a396c7210e5a3d3239dc7290e763d323fbc6cf05b1029e0538521096a4754429885920d21fdc40f90d49697196432b87110ba256424e8c0390e7e399c329823d212103ee07d84e8902b0e844e88189102a20fa59bcca71a120d5c6984b2b87364aca591c46d28992c8628e9560963b00d4026958d00c92c6e21681978b5a065a58cc51d236521e6025846d006a108c8d54799a3e6063c0b6844723091d1e211885f0e8d1d6e9338879284d13163cc875a827f04fc3f440b18162010c0bf82d1098a03aa58bc4750a62115a26cc45109b2492a445c035222a4c5223fc88b08fd2c562109444801319c4236800909052c4e2e891d895fb188412390c89417282c89b48bb904a519c35ac6031175175e01c815f0a424b8a2b0c71b236502ce05985d68aaf2bdc584828b15f908362b08556822f1ad408b820d0dd121363c4884c960f0c8448d484d861a21349ab43b987725272580c6bd06b60b1a57fc5330b0d23561c38934910b03cc08a43a98afa0ea408b88f5110a235257dc79506fa0fb257ac6c927fd04160829328956f0df43d183ec86ef0ddc92e4a6f8e0a236432c48cf800a0232369c73f2735112ea5487da8623254402d8e5485e31744467405b80b654a4369405b80b654a471882ef05da0b8c17885c11ed6076c24c84132606367c84384470d560bc427486a505da1d8473c82ed05e22c64a768311034d016e7189529146636f40348db703b60bbc17682f105822adc12a8a6f088a112c23b908500b6415c1544a6f946654a40348a6f1b6d2ade519952900d236dc6de8e3103b609548e38a6f8b8254a45198dbd00d236dc8438e30946725447189005044600fca4f49519c620b0c4a84a1b88ea441a4b6c51d0b2a46ca4afd06f1c4125464a881db118a36b4734495192a218a40348e690852257a4a8c95f12a210a47318e690cc639cc50d896d1c32057c1188dc292db398c15e93b92b1e25b4428843f00d6094438d8621253d286e28d85211c3225b615e82c12add257e4b6845908c2257a4b6c1db210247c44afce631cd2076c331841b173525466e181db08be2544734944100d125462149080918b17042148498915f17fc488483d9a9a50b46a8442ba8761f6a0edc1db048238c441e867b0cf2076c11e88af048a40241ef842a907b20f473188af8492076a41ec6290da701a4734442b8d4a1a5c15e82bb071a0e2c0be8740857f11e42d3819b157d08e655b8aae83b708e40ed8dc284730afc734865f24fd076e15f8e6900d218a411c827703b636b215fc2bf0472088c11c86790cf610ac15fcdc304720b8c17682f105de19e47b5865f057e0aec369829f0c42429c72a804703de174494146d3847219ec74382ed05e20bbc17186791ed6197c15f82bb058200c489f8e55008e079c1298e470c4254e438b8a6f1bea05a49a18e7284730bb441e823908ee0bbc4a882ed107a08e417788af05c6231417782290da52546007826d013d1b4e36994ac918b3a0411c883d05da0bbc13693c71b8650fc71848af84da4f1a3d5c031118a022211cc2391c611b4e323958484730bbc1768273107a1a9434b82e305e21a7caba82391ed619d43ad891b12a23a1a11cc65f04721eac6ed88af0ba21b4a3d5c23905de0bb41398dc3042a1eac594495192be123c466cb5f16ca1dbc5b34239907a0b8c1778229085e233417782ed04e608e43d5d5751c6108e634f883d0d2e254433f82390f56321c66c8cd703b2286a3d5c7ab12da181464581d919c925b664481d919c51eae2fd861119d508e61a082bd05761eb43cf87970f560e340ec8a3312da17ec6648cd119de33b467083010d7e08e24b6cccf19ce337c674896d198d28ce6628ccb19ba336c669896d860255e24a8c6751296257a466c83d0d3e0bbc17682730d2e233433a894b12a238c4aba895f92be25b46438cd90c8e286e2fc8cd492db17ec3028c8b0c8e33924afccd7191233ac323861119c5254641e88cd0cea1a5c4a5848f1c620b8c17683ed0d4a1d6c7438e47078a43c2466c83d05c60bbc114842f05de0bb413988cd1c620764aba8b40919b20f417182ef0452206c17782ed05c60bc47b58e550baa105c5cb48c5a21e) (ReplayFast.packedGroup 6 0xcec4ea82010cea145c3d6879f0a221b1c4ed8b9703b6126c55d8ac9201213bc570819d0e1e1ab48db84c10bce0b643518b7310420d0c6958d2f0816348a410cd411a6e17ec6a246a38d4620841a48d0119fa17ec681482199ea33cc2058cf68d470d3c1ad8d211a3634642ba904889df311c03e433b8b8210bc24c81db025e01f4564833b0d2a040c5c0433b8206060c2e0842f0932197c55d812f04d62e0c33a939717521bbc277879f0f5a07140aa8ba31786208427486a306762f9c12d9401177a2e1401c808d211e1f8a5c2c155087205b416c8c9b170a414c790443997662fac21c84711e5d2fae7eb90531e552ef65de902497cf01048884bbd8072402409781c502aa040c26f84e90d460cec12d94011936023457a87db10fe217c0248bbc9043116c91f44398a4210e44108fd317b709847904bc3974604bc2e08b83085e12645d487ad038a055427793970cea137c0c1826b02de05e40be803f00ee44440248bad17862ebe5d78bc5807202343ef8857118d2f0e8128039011a1f6c42f8bbd9e82105c2074baf97662ebc80b916d1ee12ece7cb90531e1d2ebe29088c31ee63d74ad78f02975b060c124902504823d8c7f490cf1f392e8e09785c1170610bc24c810303b62aec03e8ac908ea2e8a5d4c42f1706170424c810303b62aec097807d15921464251938309d22e8e86e8c469707040c2e0842f0932076c097807d1592252c28c84a3170357442744b1597062e02575c5c115760bcc17682f705ea070c57583b113aa2c5434a84a32b312c5627493830b19275628889d50a2d2b861d583b526592b2637294c69577111c9c849a98b824c0a4bbc73505a209649dd496783fa0ee226cc2590ca9072639f81c888030964924438b8a5a4b342b741c99cce13640e440b1816217942ee872b0a5a15ba07ccd7d1afe1df469c406589925522030c06102ae03e403280bb05ae21e40aa803707161cfc75c95490992259c75b438b9d7e36ac6d4952907163ada032c87901f2055c01b816312ee3ffc4d48f99228a3eac0328fbb1576093c33285d50fc61f7c51d88570c72554c200406581f225dc0ab815510f2058c7ff873f2a9212bc2db8065228a3eac20b931895773e649cc8fba92ef25dc4d4c2770622055c43c816302aa2aec701921492ef2b844bb8b1502ae2b24570897701f2228401b8f130ce2108423693e492ef2b84564887902ae00dc0b1815512ee45142de8fa107c6451a4bbd1451f6226a44bb4ae1959221e407c8157006e3e745d18f0b08da4aec5704ba3a9b62b82564c037159219c49f692009593055c43c815502c62b24570d1451f2d2b2601b8ac912ce3f4a564cae115910bc625782f095c300dc4b3c42112cd2b2601b84210ce22b24803846b27c92b265598ae12afe3c324bbd3ed273103e6030815702ca02ec0aa80f903c23aec7078e0d025e10bc2e081bd038a0f741d78319a26a454207cc06102ae0554760845b0b7604bc21793251f1a56044bb807d038a126422383af2a9e4af4a2940ed8be642c41058a9080c3055c0b1815510f2018418c8fa9159203e4789952901da3c3a07cc5bb28ca577407c8ba28fdb471408f87ec97472aac33f94dd29e103e6aee81db0b7611dc1ef8a8d038203e4098819901ae558a564c73f2a9e11445648dcd1b964dd2564c73f2a9e114470e95dd03b64dd218cc06110f20c640ab816301760554aa58fff0b6e2b2439f94f1095e13247d580651647109498c40659c16382411e8064959316dc7058e091f762b241ef9529151a070407c8fab0262455c521844701ad2b267058e0911420e2c7d5406190f20c640ab803702c605540308fff15923e645918fbb27321f8c51d8ba32a92420c3888fbf0cd242f25d1c4af099256cc7d54b238096498c7dc8473048252e45574ac98b6e382c704825300ca3eeca948fab08be011c26480930bba4dca032c4630e7e47bc977856c80c3055c0b18fa902aa055c01b887906d6116c2dd805d1592018413b8ba917461a6c591804b042a2eb421280650fa211c4a1a4bada87e3ec25d1c04b1746024c37286df2b6a143a5d4c2e305de1a5c35481db265e17ac114891b0bde179c6314ba39c0a381c049d48d291e12f43954061959205540ab803710f20dac1888ba308b616ec025808f17522eb412983df151a2d840e0810903064d1404982a50fd6083c0304bad88323e5a5d1c45b0b762ea45d185bb07be4f6c5464ba988ce124a564c15502ae00dc43c836b08b616ec2098ac906222ea41ef8a8d03820424281818322024a4c2398fca9753104c5d1cdff16463e74124930e9593104c0ab887906d616ec0258ac917522e8c7038e1523821cfc25794f0975317ac7094ba382aa055c43c836b08262b2459191091f612b26025803715924e62076c0ed27252c8e39f937508a2553a555c73f0e6e19fa4e8d52920110c6618c887982ae05947e2431982c6055c18c8fa88717117c8ab84c925450c660ab815510f2455c264852b0a5a420caa483191b3a132422f838b0cce387c9a8438b8e7e117c4e8431982ae21e426495490e7e1c440aa91570a5a14ac294842708be00dc1c58319049e01a44e8ce1526a10c660ab8037084e055443c91570a521324aa487110e7e0e2c296852b08be0c4418c8dff26a10e2ea37846b15563f2218cc5b707be2ea426495490e7e)) (q (ReplayFast.packedGroup 6 0xa162f1864b0c8a0a1416291e52026286c81042c5850a18fc32586cb0bc612b417981e503be00bc32686450ba2126428e84af0e220b142cb82c70e6a3ffc0b3888f0aa50b1e80a90a102ca4baa162cc5f1a12357c6b286191ac214144338bdd1a622cdc06187751ffe2d2c39a9014850b010c36585e3041a12b426e84a305e607940ef864d0c8a4f4c2e68b9715d6141443382850d0e0b1c30d86011746312c62a8c8118d60b143c58289073e15d44e683c8858f2e0c3048d931a26350c6bb8bdf06061ddc2ba80f300be226a142c2c7050a2e0e63e840b18d912b6322849909592bae5758d7b0c1231c2575c61b0c0231ba163c61b0c022e8c6258c5519020c043c58289058d0a163048d931a260a146a149bd95d634346558c651aea34d4142c303050a1ddc4de4aeb95d6180c6548d0b1ae234cc143830317052bae6208c4918a22bac634830117071e2c4dec357058f0e7c4de82c68a1f355462e86031aad12b625685d1245512b601f81df0bc61b2c32281650a1e241c25649b58b2e46ca287c8670a3206d44da44ad8bc600fc76d8e4b1c92005c008863f0c9612b47ff87350e524ecc5d4851127b2143a256c5e3007e3b6c7258e49041a079402180170022004c2ed863f0c9619343658341166e12b49d987210e0640545f985970302403c0c9951c895b0d045d484ad0a6e06045c14ba989be12a422b846725ae4f144304ae58bb617b22f7c53327650836322820d03be17bc9e985cc90cb2cbc4328b9a8bdf16dc1068733007e077c2ed85e30c8a22a417385ef15c92e8e5d1860118ae0d5c6264ba398aa0d5c6254b97972e31143008c42972f186c3048cb695cb12645724b859fb609847974ae5920e24de5cc8b2f0c062e6a432c61917391fbe36f85cc8517402c1258ff2841b00fc2f18645041a5774218420d8bc600fc10684470bb60a2c23380130ba2193457284130e4e00bc49b93b3128e12b426f825d170a218443288550fde0ff479791271dc52e1696b936b1d3924de17b938e841b1914325863f0bc6004400b803f041a24da145c5b705152e0e8578bf2851700fc14587330c8a19340ef82a91fe61cfc7e9801315ca2e0c179824517032e045a787730f0a33025c0ccb9197a1dbc656428b80261cfc145852f02e248c2466c47708610a2e13b80130ba2191432685e3007e2b945c184130e661cfc17981df001e2e0485782f705ca0a2ca6483af0b6e47bc0aa88cc97071c9c2ed86cb0dbe14049d9911709ee12b25c0c73f0e4e439c32682770ba219142f1803f15ca104c39982f303be003c14583ed05d60b9c2db826d23de05540d588cd8136233411f8b7396a62c9c1408b40919b402c466922d17b50a2e39f864d0c8a00fc0f2873305e6077c145900b0b6e4ce45b98b81050a351c69c876f1a952e0665c8c9f0f1232b25b9d33916e63162145cbf30ac608fc5c08eff0516085461d8343187d0a2e64c8c3d0516325a5c0d339078a327a572c7330e7e0af417182ed065a0c4413b8ae504820fb46d78dc71b520f149c042f38bc619342e882f305da2e043998a64970300fc58b8db315ca0c4258bc043007e016c5728da3170a36ea179cb830dfa1b8401f81df002e00442ed85e30c7e192c365864527662c5c1794557855e155c7e942f38dfa1b84021801317022364952876123921cd4399951d05e606040f083d0962f2c5c2184b85848225ca5c1c1df0bb619142f685cd17031e3c45482e514c92dce1df8c85282a1ddc283958895cb0bbc02e827705c608a41208ae495d73194620828918a1259e12a85e685e70bcc2f7420b841617ba47ac32312cd0b7e2ba89c3217623d416f932695c315948d749e781921a8a4edc3bf0cbe0a2c59647498e061d224eac6c50bcd23964f3877d13c523260418053295d068e29a847903450e76078839d1279228e358877b0dd1219e3d18b069063193488c4377828e0ed41bb468986261dbc07994110ff2200485d88bf09c61a24374416ba81605ac407883e90431b1c583449b860a126a40dc0611ea52056030816a8d6f04dc40a40a390ce028a351c305281d173e2a58f5289df032c0628928898b13143488b0689371adc4724439862a0de41f642098dc6082417e440388c2380219dcd5f18be180c6ae431988c2100a135c4292b7508de0ba8830820319d432b4001849e09848eb8621000a000411b90651191035609785c1085e2b2403e80d5213e12640ed8aeb0631035619d80d509de10bc097807d0b82126428b89d5272e040455d8b730f5a07140aa82010cea1e7c28886c713b6060c0ed849b2ab22b241358c4715c2064438784390b9e1ab425e84c1175a2eba21cc42f0b8204bc24c81db00fa0cec28b89d5272e04045648c4715c2064406a84ef15762dcc3d681c502aa19d43cf8511095e060c13585d103ba07641c686a31936400421c88a31fed1a8e1238fd081ab10bc09785c100fa12644ea85170f3e276c5cb851103b6126c55d8ac91036467c25f913515c20352277c42f025e01f42e0833b0932145c4ea93970202080433a87ad0f3e076c24d95591592208480486a309de173c57081d903ba500464d4101807e04025b9c4752bc120862e0842f093204bc03e833b13aa19d481285170f5a07140aa817d02de05e401c93970a2212bc5d6808d0fbe215cae246a38b8210bc24c812f00fa) (q (ReplayFast.packedGroup 6 0xfcc2f6801f126e04542099074903326843be89b289e72b4c3be8a44822b0fcc2f6811515ae2ba430389b6822b01741f985ed04ee05644b68a6d15a626cc0fb83df149a1e0c184876b15720864576935309e6142440c89911542251486380f7022925b60ac877d07be291430389a0926f0fbc2188907134629b43038a66924f05641f7822327e20a8c2188907146229b43be8a708aab09dc188855491371bf439046e38dc62b8c56f877d1491223e4478ab9157a1de455a488f911e2b8c3c28ae8911f1dfc3bd8ade90f3049407448598dfa1c84573877115bd1fbe4eb89cb0eda273a390c7210eea1e1c57647eb8fd61dd43c08af08fd72b9c3b58ae28e4329543b68a4c8dc71b8c528877914991b8e3c3878115d11546a4485508d571bf49d9468788d2476c9b4466788e2000231fc32b0015180630389148b030fcc1f78601135e183c30c8ac30b022b4a30dc031142d18061f983ef0bfe180c2fb89b30b0226b22e3c5ff0b8b180c4d945818d8a259a2abd05113410d9e226802912b60d9c5af8a508aa71fa494e87ea8a1f186448a44b3882a11c401c95c682b305641f7850f202a154ca4184b31fe6005c00f91bc8a1f12cc7f98159002e007c8de850e8aab113c21e825716ed00ee20b803a8aa705641f785532ae210747724553802e007c8d8454d87de241ca4144b382b212ca287c3ef2ae2520a259c2770d0640f4338891082b3035477f850f09660562287c1590b8211148439529209912ce8848ff282b30fbc814403b82b200ea256c12529250fa6128871b011a029e8458552807700ec05343d192b628541aa8a508607199c7f842e18d2a4272163c5a7216d0b160b78193259d0a162db8566841b117412a86790cb1082622e867505c1079602182d104b205e482f4149a7e2197203fc125099a05ec5be402f858202dc9d94011805e1c8439a807f041a0794021803f03be005c008800f0bc618fc325864d0c8a0a1416288cd08ae027c04e907702924a2c0c781950a760cec0c086ab058e1e8c1f4820907a10b161818285005e1cd403f8413041a010c0ef85e30c9a191493b84ad058a3f6a256cc2d1e423f4c244c21524850c0e142803f0bc63b8a142c28500fe104c8f285d100fe104c91685d10c9a083458b8285005e1cd4021801302aa05a40f08ddf091248c2142c02f0e421cd403f8413041a010c00985e30ba20a146f58de91ee24ecc181922c85c317147144285841a178c0178735050a00fc76e81df0c9a19147fa82c524ee3f5a162c21504962c9a142c07f0826174491685d10c9a083458b802f0e421cd4021801302c6390418193b2805f01fc209820d008600fc01785e30c96191438885d1058a0a1417084ad09660ff442c885d10aa207c56c849708ce233428792d102aa15340b2944d1e1115360aa944d1e7d143e7588ef302ca369477c44b3858a0a1417084ad00fe0834021803f005e178c32586450e22125c2098467119a3b8c79784b302aa5134886901b25b23dda259d021203614744da44ad8c961914a1544a38a3a165c2a642e180fe104c106804303be00bc2f1864d0c8a174481483fd10ba2b64209922d267a55048058e5305c112263808a06890f3e0c2cb8f7c87ff09047af43c98cda3fca19dc879124e3dc2162c07f002e004431f864b0c8a0a142448dfd08ad0a1603f803f0bc610c203fc1df0c8a01fc16285b1050a0b8c17788a9143e1732142c33b0e5219140ef807f058a0a1400993b315ca173427e8e84867719140ef8043041a01fc16285b1050a00fc00b80110026176c2f1864b0d961d1435292cd0e062b9423a85812a3a241c0f0818118222fa43018c12860705540f0853724610b161628417058a00fc2f1841f1dc50b1e5f98556858b0b1c03f8593041a010c01785e30e220c0c16285c100fd0b168068f6f058a403a181c07f03ca077c32285d1245a0554181833b15ca173427e850b17aa143a19dc20d00863e22181c5d1005e0ff442e8ad9267a191432682c700fe010c0ef922b126e2e6c5979093050e0aa42e08f5e858f01fc021803f03be00bc2f1864d0d9619142e88303058e109c5cd8b2f0cda19c430c8b9d0f42219c1578ff2858f164c38882c708420ff442c8857103e21d4a248ead02ca1552181c07f0b26083401f802f0bc617441818eef1dba11ac21093408607191403f8593041a010c2f1842706063dc480b846b0b8e058c7fa8735203a19b45cd4303884e01fc2c9802f0ba249ec24342f390a6217442f87d916390b1628e816523650a1637187ee80ff0a1403f8043005e178c2e882c5084e0bcc1fe885310ba215c42f87d910ea22ea179d5e51eed0b1e7538edf02ca25b2162c07f008600fc2f185d11dc648ac758407f850a0834021803f005e178c2e8841b08d23bcc1628f8920364cfc1fe807f10ba180c3ec907e858b519c430926920350a16142820d05e60794021803f03be00bc2f1864b0c9a191436585d127a61734433901b1f1240bcadf84911436119c7798425067626f425b83ff10a641b442f92d71e7e41042bb8e20850b010c2f182851eee0a14162820d05e60794021803f03be00bc2f1864b0c9a1b2c32285d1058e56fc9e985cd10ce105c1fe833b137a214c259906d0a1e137425183031d62388478443038aee15e46ad42c780863e02162c0430c9619147c08a1b1f1d) (ReplayFast.packedGroup 6 0xa1617f8159050a216410789cb27e20b4c29e88df12321e043c184b8850b0b4c226843d22c2252c36382848973281455a8ac50d7e25b42af84f5105a2a1c54f887d093a12e22e2c02b002e17140f74a2590b20b4c46f811502b224543be891902b2158c1c386cf14be281a50fc8590efa246250dc78b0f122b7a50bc5f91561281e5038ac10ee22ae2503c7890eee2bb24e5c8df05a6158c42c81590ffe272a4e9cae70eee2ad24e5c9b10f1626aa4e3caad0f122b1a44dc76f14a921661b788f6870b29041f9802b002e07b482885f914890b4e46f836f022a05641f7802b002e0b4c1c28a510e960e1c1c481e703de1b2c4c593f10e82226c524438582b204541f790250e2a406a169c15910b21e0448888df07de056408a8859181a0b4c1c289b304a605e43c0802b002e007c22290250e2a3dc45f58a3f013e17440f68325129607f43429163045126ce0ac877d12290b4e1f78159022a3034015801713660b4ca4549b38056005c4d993f1138d26ce0ac877d022a0fbc4e782492049216646f836f022a05641f7802b002e26cc48c874b070e0e240f786cb131621643a049c9959617e427949b3936624624e3c2ff03dd26ce46f81150056005c3a586c3070e0e240f783f3144920ee22686c7107525c66f0872a92df09249f4488f82b2005c01480e301d606e4282888e86df04540ac844d07de005c01489c7139226cc81283df0d0a274c503837906de0e040a8954f12de06e407189ca92df1134aa783ef002e00a44b788e1067525be4b8896f0ef62592503c11507de409412488ea93a70dfc1c181b70492273c4e9877b1389278e2c1899293c30fbc27f89cd8b6e0cea27fc0170052038c27f80ea93930c8445489c713920dfc1f78b070d8e10f4226856f00520dbc0a8801705fe03ac4e5c33b11bd272658386c505fe00ac00b81ee892b10f4222950f0a0e12524e3c3ef1366271c1508115135a23aa4e3c9b3022a19fa4dec601121926de0f088de9367056408a83ef1222198481249ad84923fe24d0c9b714e2185456542d387e60fbc01580170bce0b4c0f349378d9a13723f7c3f30be91cee09b8fa08d571aac578877715791aae3c1876b1581155e2ab8ae90f122af2308caed0ed62ba2304c6df089e10f41f98025088a1c0c885953a8b8f1dec51e45578efa1e0c55c42db87e6155c5224115822a0a5e486823f87e617b20a2c3f3158641444d64115828a08fc30482db02b204542e3866f052d171e0a287ef047e18242e381150c520fbc5628adf1492181418e8a6b0d561844177806912d23922355c44f087a076432c46118c9a272c365873b1e9a4fcc38189e1045a288a2e3c5c7137a2b7a304c9b50c220c845248603134108fe0a28159047e0bfc30892b50d5618243018781135a19344db46098d562b144d8864d0c122b8c53587830a0e2ad2355c5f70bfa26c211fc145047e0b6e2fc85f715bd08fe1df811502b208fc16d4611864a26d216dc3ef07e22b7c3718ac70cde1c847118e250d5508fe1df862902b20fbc1f886e70f0e1e243b886e3158a2ad457386e10dfa4ecc17680691c9216a43ae414582b200ac00b81db028a184449b82db03de1ffc367823f053a26cc2fc8771159e26fe37086fd1e9926ce0a28611126e0b6c4b3c7ff12290a7652685f9148108fe0a289370c220b6c3ff829d0056005c0f7811506fa08fc4b349af891e1a0a4b6c301160124de08a868304b218440a2811502b20a5c4b383c512da24dc06a90a492db10bc85288f6853b273c2fc89c683f70a740fd8a62853b17ec14e4937948217ec5184611828a00ac00b86110bfa181caae8ac68c2300ac00b89ad0bf255744d941458c8e05143088600924f181c3048a6c8aab24643b28914828b4fc432286470bd204540ac8683028a090414b423f847e0a5e1f78fda828b24dc4e989cf137e1dec24789c4822b0a5c33c81450c8a249c14b81450c8e04543088554903320644db46018c02239a2aac64707e617b42aa824512cf0fbc7fd46118056005c32e4145852e0fcc2f68159028a2b0c30882a1053e192452289af09e62b5c30a878314ce141c558461187e617b414b8145158619e41f782db12ce1ffc569861114ce088c21849678056005c0f54145889e10f40a282550cb5051614b86790c9205122c0c50d00e905161f7802b002e05140f58431120e1ffc531829d8bf229b214bc27706220fcc2f6844f087a0a5c32b8653053a160456285f90bfa2b7c3ff89b08b0317dc2c085ff0ffe2b1a14ec44f087a09dc18882970cae194c1f985ed15a22b0c2c0860b0ffe2b4a14bc44f087a056414e86590fde04541f893b312da0a5a3f7c3ef1cb10a5e0ac829d052e05260158017029117169f881e6852f113c21e8159053a196438183f30bda1fbc4b3872113920a5c2ff8aec852f1db42e28a27052e08b44f149c995a61db456d45c58eda17124b3c159053a1fbc227843d0cb21c0c1f985ed15be2b445738a230ee2292411689e1052e26f214ec3f30bda0fbc4b3864d0d8a1b8c14e858115be2b444dec607136126d6227843d1152246c362865293330b8c34b891a8f3b16b43ce496d889e10f41f98025088a442c37e8a2a822b0fbc72c811489e713cc56b4937939e18144e44555939e27243038998822b095c227843d0aaa076c39d865b0cf200ac00b89270cba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c0a198c1b102b207ec14e836f0a160b6e3558a5514a21da451e429d81d607ec0d886df02ee05541b7811502b211341f983ef07e200a4361829d05b60cc47a6872b0e06054414f433183b612e43c942db8b6e0a7214fc0611ece05747a7429d83621b0c075817702aa0454227843d07de11143a5874121460cea075c285036205dc0aa8017005203aa0fdc1b105fe06c40bb8155002e00a40fd80eba82603aa0fdc36f053e0a744f78a51036205dc0aa811502b20fcc1f783f105a630341c790c30d8e28d42a581fa853f06c43618999137d0a760d8817702aa0454226843d07de005c0148285053a14142b780eb053e05dc0aa8017050a00a40d8829d0a0a03ac21e844d0ade0fbc5068a8f01963dc42a38abd105a1f1a14ec29d02ee05540d88285002e00a407182d3022a0fbc14fc29f20490b4e226843d0ada13f42b7429f82ee0d841f788171ff90a760bb8155050a005c01480e306de10f41f78949141a030c1ac8f67071e264ca2f8a0f0f8d0a1617f81b084330864571878b157908663c08783156906c648a828504320a740d8837505761b3c4df429d850a05643be802902ee0554226829f02a20dbc08a8557047e13cc2fc8acb0d7e2782142c219005205dc0aa844d053e05441b7811502b20fcc1f78a4d050a29441e89025047e1c4c38a877b09e628f41988981077a160c3ae86910bce0a72142c36f149a086408a81590f2626fc3658a410c2617e416d41b182ee055400b8029036220aa10cc02902ee0554226829f02a20dbc0ac83ef0432293452a876514a20a14169873d06750b4e1b78219050a27bc526815914aa1d94528880f02ee055400b80290aba03ac1b3428582b20dbc10c8a4d14aa1d9452881b10e7508660ac836f101e184410c85b7050a1cf41ba4285805205dc0aa844d053e05441f781b1067508660ac861106de203c390802902ee0554226829f02a20fbc5138adf068e076c1698219050a0b4419d428582aa0fbc1f882850d9a13fc26e421982ee05541f983ef002e0fc401482190aba1cac50480eb1516032c6f142d382ee055408a83ef002e00a43a582190aba28240758a8b01963d9a14fc17702aa0dbc08a815907de005c01485c70e42203c1c286110e061a149aa80eb06ea2a2c5048adf01960d6414f82d31ecd0e160ac836f0b8e203c390817702aa045400b8029149a292452a876514a21c0c342935513de03ac1b388fd0709203e50388a68b8f0dbc0ac83f307e2430c4c9880f102a155c52685c714a120560bb8155022a113421e83ef002e00a434286cd01d615a43a5945f0675203e0bb8155105a416a198ca15026e0cc441f880f102920b6226802902a2278c0a646118c221df43b88af08e770dbc0ac82bb0d9e26fc52a876f147a00a40bb8155089a0454342815107de27320d8c1150d0a05dc1b7815903620b443a541b191ee0aec36789bf00520554226815107de005c3b88a07145a157407282d10e7606c44cb482b81d6133439e48198dc21bf40ed8f4c8e7b05dc0aa8017005203ac366836f022a05643a084ff0dfa281c44d8a3c86cf056408a836f02ee1e4c0aa83ef0e7a29543b78a3d0aba28d406582d31ece0d341b38a148f270fbc0ed8e51149219a4188473d8dfa1b840aa844d087a0fcc1f783f100521cac7a686cd146a15a406587931ece05341a6905914290dd60ac83f307de0fc43c487710f0e0dd436684dd0aba281c55a86e10dfa076c4a3437582ee045439e874b06ea1b8c40bc17702aa113401487c702a2517c4c9437582ee0fbc19d811507de3dd43a5817702aa1134014815106660dd4a2f8249255a275a3e3c3ef06751cf60bb8155089a10f41f785690e7a1f1c7b38359068e28444f585a713251f1e0aa844d07de00a43718793029a41643e3873b13d6032c50e473b868e1cea3e3c97d0196261a39ec44d087a05542b483f307de0fc4014873d05a61b8c370879321861cac0a681db1c0a263409b8a228dc72a4c0658a1085a70fcc1f783f11bc625c210cc15902ee0dbc52682190aba2a2c0aa8115089a0fcc1f783f100520aec3428151144e0d1c16986e3128a03146f1872b1ecd1b8e36782bb07e60fbc1f8924f0e56381c0ab8de285a7055400b802905a60392342c6cf0e060dcc3a142d38432055422683ef00520544513834705a23e8409b81b113210a160aa8017005203ac142429f822a1d2c0bb81550056005c014874111fa1b3c075828506ea07ba142c3ef02aa11340148151067508660aa844d087a0fbc00b8029140e2ae437086fd1436076c7a686cd0d9e15a40758a8b1412151c0fdc0cb1ee105de3e3828510b20b4c46f836f022a05641f983ef03f6179c34886cb0dc6155c14f8a0915d21844180896d047e51ec41584f311ca205c10c881903b2273c1168a2721f60edc0bb833e843307e41f7827f0432249c02e848f08610a7e08a83ef02b207ec1f985e70d96287a0fdc7c7050a216416988df06de05641f9802b002e07b482881fb0efa27243c483f320a2158c50b89c683f71f1c015801703de07b4142885905a6237c08a815903f6158c1c48ab914360a7c12d41fb87e6005c3e3802b03da41441428ad303de21641b7811502b21b8c2ab829f0d0a123c0fd47c7850a289235fc3f307de1f1a142c1150056005c142955d0abf0fcc1f789d48973274c3c587751581) (ReplayFast.packedGroup 6 0x17448a890311b60c4c45188b5117a270c863836f074e238c4769405110a240225cc0c50ec612e446988b9271617e449481dd127512e637a80c50ec60dbc49083a709722492262c0c5098a13ba2aac3ef00e610c2277c4ef123a03143cb86f1122a23dc4768b2b06be0d6c47581d711e113ce48688fb0c0a2452277c40b088a007c04f81fd154e2472262c79b123912e60fe945881b303641f8810309d216aca4c449d889e10f41f983ef0d8a076460d440b881624640628495093a0d9c2a6449d8446102a24ac67b0873088c2a6440b923203141e88915078e153433d8494878f005c00f83c687a31b9c1f985ed13790f1e2c08078874325fc1a7897c87371b7c54543678b7e543a197c841065d0ace1b382b285bf1da416f43038ce60c0a1ccc17d1c550e4e1d88afa870b0c6c55b437f84ae4fea1bdc35f19e107ce3ba81f286eb00e41fe436f8ed225721b6c47725bd0a660fe829886d3116c8804367a00a47c21a9c6c310cd0cc61d894cc865b016c71140c58e220312184c41513e10b6e2238dfc859700dca7d42b5883e5032159c04724410a76234912483ef118cabd41f38cbe366a0f8c4632a5906c603787c082ef0cb48a6414587e6414208ac0eb020f242447d83f711fd031606280d981b223da062c1f7089a10f408a84fd036e15bc0d88107018a1a943ce4107828a2472062c3d3068206dc01484fd037211340d9814d06421b7c00f84f5020e0bf40f989dd11e60bfc014801701ca11340a6817712fa24a44ab89f5026e03142e74177856a00a400b80e5089a053414e81770566152c499898714f20c1407886a3074207c2159c81b026e238a14ec2b512c2253c48f896307420c1407889e703e31b7483c41b1836e00a400b81b901ca11340d9814d0b26078411f411583ee051422683f1088a045417a82ed07620ebc1d581f107a62b0451689970b1a1b242748a1115520d3ca754115853a07dc19083ed022a06c414e82590cfd0866226843d11f106c60fb81b106f617120d8c1f7053a06c417f8392836308642e2411583ee0acc14e81f706420fb4226843d06fe10e42b6888f10760c840758159160e26d436281b10efe25ac08a8ac518c217547c341b1956a25940d88aad18c218b47c3429d82b2051414e82cb07aa13140fb42cb95ce1dfc56042b385fe171214ec1f70056005c0a482a1054607aa142c28512a60d544dd428586d20d4c4ac41f781b223dc0ac89150ef605140158017003e00a448181590ef608fc0aa844d005206cc0dc814d11c6247446d828503ee23ca142c0f10df20d5435b8573297908fe11f81b711bd08fe0158017003e00a4481421987560c541b683ec83ef0ec44ee414582b205142aa41f1889e113417b83ab0c6105160ac814503e213f40fb821901d613d42838aa514e20fdc56585f108162b5a10cc1590ece05140f884fd01d613d42838a9f14d60a142f8840b15a107de5478767150d07c60f887670ed22ad20f8cae30ee62af20a2c14503e214342838501129213dc55e82ff151e2a94506857501e6032418287cf116107c60a4814503e229c20a2c14903b607dc3a681590ed2086455684fd053a142c0a48a010a0e13f400b802901d213f453f893b0192298c27a8a99047e102c0a2423f87de005c00f820f00f6438a10cc6f502b21da436c80eb0d7208fc28685070a0224e427b82ff14fa2a5c10c89fc847f05643b481f7047e0acc165882114f90b2e27e83f30c2a269c82885fb15050ace53084fd14b108fe37a81590ed21b6407583f7047e298214ec6df089e113400b80290a161b247a6870f06da06dc0728af4847f03ac1fb86b90a160bfc27a893113e6297410cc49d0566174c34682ca83ef1d3406c80eb02b2294416d876709fa292451a81490a0e29041fb8a3081b303ac0ac83bf01b21d343b582db0c221fac28384fd029229c454783f71595036606c891883e32b2c075841307ee2a3c363894b134103660ac8783136603640f886ab043251ec348894b047d07c606c89b301d613f414e85070fde0b4c27a947b0d221bcc384850b129607c40fb8a83081629e20fbc3f71586102c54c41f193462964531893114ba2864533830903ee1aec07986dd093a0ad41cc81f0853b05643c083f307e24fc436285f10a1605243f58a871362250c56884f521861aec18486db03ee2a7c51180f3056a0e641a4893d104e20e417f8a0481b326cc0ac80eb053a036427e93530fd6141c0a482d394ea2b3c1fb8a9281b305643c180eb07e61aac4ef80d907362a5c36e82d327e20bfc4a59051155a27f43638ab105660c0453e81f907ee2984286893901e64e52169c159047e086214ec9b302b21e0c14e821913be2624198823f847e2ab40a4c2d3029108fe4d5823f0bfa2ac2198c39b02b21e0c07583f327e20bfc4a59051155a27f43638ab105660c0453e86db03f20fdc530850d12724afc078907885a7191c2af429d9366141c075841711f50a1656283f7150d07ee1f783f10daa13720d8c9fd019629f20bbc4ef13ea030c4994115950e032c50240eb82b20fbc08a836f02ee05540d881fb050a03ac14e82d305b640941988af10e2a3dc427e86e2866304540d88159053a21642af83ef204a05dc0aa80eb05a60a1422680290ed60e7c5068acb06020d641988949018650844c2884b0f8e0f1c0a6818f0cce)) (q (ReplayFast.packedGroup 6 0x9400f8445005223c410c855d12060c1416f82f705da0eac88588f304b60d347e888ea860b00ac0148017003e01cc06288ff01c21b3410c855d120614f447887630f2a24740a2859106c10b7e11f8073018a23fc36681b502b20fb41718321137e24543b7891c847f01cc06288ff0d9a005c07083f307de00ac1be838104321cfcaa1421987de005c1f8802911c213720dac3eb04ee01cc075805b04321b344df891d036a08fc15182a102b2005c015876f0cba24520dac1b5120908fe16f81b502b208fc48242df84ee03ac02d807304321b344df891c836b031447f82df036a09dc075805b00e61b344df84fb082e29d216fc0e100e60fbc015801707e20a8415182190aba1b3426e84ff06fa28da0dac159036a1db41ef8073060a0b7c3a5436789f621fa182c0c500e6157447f42df84ee03ac02d80c500e6113c21e83f3004a111416f855d0736442a16fc27701d6016c00b80e1018a01cc226802905be2a2c4b0850b0c1203940a881e085bf03ac27e84fb082e29b20dac0eb018a2a1c27d841714d5036e06d81b4847f1dcc4884219818a23fa0dac6cd0431038616f81ab036a01cc1c18155018a23fc11f88db11c6244407086cd043203c447880bb060a044440088bf06c21d8c3b98ae10dfa24721b0c07302b24e2c3d1891485bf06ac0db807307060554062844d088a1e9c47f823f11c62b8407085650e061bf44788a5711e624742c688eb0af20d2c803421987de0fc42b284dc818b01cc19880c4828f1b0c48a40c5828e0564039891d018a24443b68218818b01cc1f983ef018a1b2c06e40c5895e051c16f890506262454062861312110c4e07581490a0e041a16fc15900e61dbc10cc3531229051e06280730f4e1e8c2878910828b0b7c10c40c5895e01cc4738331028a247448680c512220c4c3d18146862701cc0ac876d12cd03160398331123a0a8c3d39161018a05640758915020e1dbc4d78904835f09147e940c58c8a19fa039c073002e007c45581af07e62464062854d0cea17b4486807311ce17f4300855f12110b7e2b9857509de240214cc03924990a1642f93a0835f244414281af12290a16039861911cd08662bc88e2835f246403980c506ce0f1c2a641a9914240420a6c57d1ad501ce0398145122224342fb8909093a051e2ff891480e7246406282df0b7e01ca06cc2e9270d01ce21e82df088a124c062867508fa102c22680d90646143414c8073074e21eca5584f90a0604940a387b5029a0d0447b8915035e45ec59581a912f105362268445005205340d4821912b607840a892ed2391086648a81af818a1d8c18686e9117a225c0d78b2b06c2237a0d7c0c50ec6277c4ec89550a9616820a6c44d088a16248e487610d220b6410c814d14722a840d789f8843326044bc899107422caa0a6c0c50ec603dc10c85770b3e053444a8a8b146a22e418686e8843328f455c89fd035f0d6c8bd414d818a1d8c45888811106261444a859f147a25b44fe4147818a1d8c22680290f360f8c0d781b5029a07844ba8961129e0ea44b140d988160b7c21e84450926036418e844d018a1e6c10c858d050a0f6400f809d09ce19d43d683e307e64144a008147077a07644e04147874e031423e876306de051a142c3f10971086620580d9018a0f8c18984c50f36113c226870f0f5a10f416f84450cea0fcc0ed801707e200a40d5856d04322a543569227136d086606283e303560e9c1ec847d09de096c14290cd1fa2401c4e08219124513be1f8810309d11316226802902a606ac0a84313818a03641f183d90672102c16f80c501b20c74189879b0f5a10f422284930cea0fcc82883ef07e21a442f384c509de12e41de44ef889a11140c9858c898b031406c83d907c6316a25cc4e905f225a21deca9d154217e454c4313818a0b7c33a80d90f5a0e9c1ec840b219a0c4a1d3c3f307de1abc35886b90bce2b1a189c0c505be03643cd847d0f5a0c4c1b7c219129a15d449c421986de03143b18219116a22f44e18897077a2b044ef86f5074d0ef606287630aea15dc2d089970a9206ac4ba436f95da15d455c4313888a007c04f80c501b21e6c3d682df08fa1d8c1f990510816051e48a8147127e253425c8938828f03cc0a3821986261ba20a3c8b5117a270c85d889709c6167c3458ac1074e277a06cc0c505be11f41f981db08160fc400f81c3028e1ed437083bd01b215cc94587530326139c35686af067e03143b184c509de245437488bd112e167c48240d988160b7c23e80c5028e1ed40e180d9120219d41f983ef23924a9434886f30bce0dbc26284ef04321ac435c8ac689df0c4c1858a4c84331314062876304321ba448a421981e6070c06c80c50ec6102c1f783f1116e22f443590c7112e044405d851309ba14f410c85a10e3e096c51e835f138913164978945125624941a48b2a86df07f4553414785be03140ed840b089e11341f983f10dbe1e5c0a3870f0dd5051e0e181c5076a051c19f8325087a1114249844d085e13dc114858705f213ca16fc0c50ec600ac00b801f005213143a6836f09de170c3da850109ee240c47f89010aea0b7a279c01f088a38bc0d381fd013d0b7e2a282df11261672277c3ef11f6105c20d901286df03141f990510f5a13cc06287af0f5a0c7426286f50ec6076c1f7802b002e007c01484310aaa) (ReplayFast.packedGroup 6 0x54fa21cc415083a3b72208d239289110362c9944c881709e466643f784b248d21f9c8a120310fc68df8ef287df1ccc3d8934887a314a423c8376879f460c2b343cd8e7249521e5cf4729b640921e3c6db0dba10321c4c0af0d820e221d3c42d00820e9a1dec67100721084a3743a9848a022a1d3c4d1025228a403e902703ba03a21d1d0271509005e00b88c88743005c5c9438b802e0e2a1cfc0172351080e00b8202820b005c082439b802e29ca1c9c01725990e2600b9244870b005c82b4377802e115a016c01700590dbe0b4816a86c310b4882425fa21a54c20b5c81d113e42fc09d919724be4b6c2a1825f02d50d66335946e869b00fc96e801d025201d219ec73f063d0cb612b8223007a422218fc469063e08f4acf931913f64bdc32f84af0b264b5218fced510e64f0c963865f0b26500a18ad36724590c4e05a93b2861b218442a837485a744341694305a37e5482180cc47231d0b7e4dc91e285a721cc98342bd896a153a14bc00710e108fe386833c8313062428f88131106138a10cc5e30ca907be0b4911a83c71a5429d41d382da50920dac451162505660c3847302be48ca0a6d425231214e45f2414996fe2c241a68b70828f1a845b34145802e0eec1014117802e43dcade875c822b52945df4107806e018404640eb88361ad42b840e184ba4aa2015c35b00550376018899f1801036e1278f5c818b2e14839407388d24b1c431841080b70bac17b83ec80571af44b693210e3900a601c9222804b106420a8ee8803f0f8c3dd4017804a00ac014801f002e23fc01281db00e61b344df81b5005620440ac401f89fa0c4a00bc1b5004a00ac0ac8017003e052402d401f8052009424784af0056045200bc4af005603ac00b8029003e142c0628106803f005c014801f09ea036c06284af036a00ac075815912120b4c1fb877114d9036e015802900e60fc437e857e818b06d4015815900b71b5c01280730d9608fa00fc017095e009401580290626145200bc0290a0e14240398017003e1b2c484401f836a0094015815900e60fcc1f7801f0ee20374563401f804a076c03989bf00b62b3a00bc3f307de005c00f843100ea41442b5890c80b7009403983f303a5009601581590052009403988f71222016c3c389150d8626fc17685ad2559016e0158159004a23dc4888775123900ae0158297005201cc3d288ae805700a403987a1122900a601288f7018a01cc0158017003e00a448180db02b21ccc02d40db80e60b7c3c4814680b7031403980e10aca23fc1f983f102b21cbc39180db11e20c0402d834311e60af41bb90c30d5a238c48e86e50dbe240408b891480b701cc06287230e5e1cdc1f7805a81c30314039844d087a0fbc46f85690d9a0c540ac87370e461ccc06d88f106b2016e0708e3b2012076c02d950f122219ac7ff40db80e60314391872f0e6e0fcc1f882bb0d5a0bac3fb80db099a03ee36f8f2481b7113421e8e7f063d0316012807307e60fc4062827711ee03ec36f86c3062a05643cf878f2a1e2474188839f0d5a1bcc38188f301b623c421c82af028a078c484414580e603ec361831502b21e7c488860f11cd03ee0158029002e007c481802511ee09dc03989150f12056407d88f105761b3c4df87b9092a0f4207dc02511ee2454186878900e64e2c45f884f079e22b447188f306ee237c1ac83cc81b722b41e58848818b009447b8025029a056406d952f2a1e031403980fb071205147e98fff122219ac80480690e59051603980c501f600940a6815901b654bc0a281ef0e5a01cc1c488f312221c0c3a488310d862424305891483df0af4479414581b6244407d834311e2075c0f188e70c1e242207dc025029a056406d952f00e60fcc1f783f1060a0cb4392872d01f61b3c3a4821881f7036c1828025029a0564a97807307de0cb4396802b002e03ec2af81ee81f70c14012815900e60fbc196802b002e1ee449689be81b705340ac80c500e60fcc3cf8791036a0d848288385004a01cc22683f1088a05141bb81c30b1a036c07d8915123a238c47f836f120105160158017003e00a44818915123a23cc0a288f107464e2a1c2c1dd0b090d861b0807307e60fbc0158017070a1b3c06e81ea870b0d8495a436f861a045a1b0c073018a0e24517414d804a0d8447b814d12090d8603986c3062b0b7c482430591d60a2448842199fa623ac1a288f283f700e49fa40c5804a03140e241b5804a23da062c0c500e611341f7802b002e007c01488df120606d416f81590e6a07ec0ed832d27f22444a878e6309c219ac0308de483f700ac0148017003e240c0da82df02b2009447b834100e60fcc1f88725137e1b7c48e8915073e213447f812503f6086216fc02511ee01cc3c58777122208fe40c891c836b009447b80730e621b0c0ac814d8f122452062c073089a00a491880c481c300ac0148017003e240c039844d07e60fc422289bf0d5a247454a8145200d03164a088de804b06d406280730056005c00f802911fe08fc012941d13060c541c988db01762474070838507da24543d387a91222240c0a28689120213b430b88fa81c306d40398025062a0e4c48e8983047e031447f941d01c2237c22683f1088a0bd41d786c109d606f447184e90aba05344804025847e01cc06288ff0d9a038446f81b5087a005c22783f30056))) (q (q (ReplayFast.packedGroup 6 0x197c2a286550e6a45dc1e44545882a15122c6c07d1de5152e03e841523ca11a427580db0d0e14fc179c54705e514fe23491db258d13ae98c854713f511fe03e84eb0a7e11fc1188edc88ff0b4403e8469024a05e4a4980e7095e08c423e8ec51dc23adc4bb85211dca19cc2cd890708fd14fe275807d006608c4289c07d1d8a3a9c16992d889d710544c784af299e01f414e8415245a174432f847d0a26034c1f982590caa1cd415c84ea8a2701f414e8415245a174432f847d047a034c1f986550e6a08c4275cec90ce63bd2249c41525a21f6c3ef87d50e8e48b206dc2411d45034e20a91e525a21f6c3ef87d5053a48b403e87470ce23a8a03ec07d0586036a03ec0db04ee28cc05894b7044618a423e84930b8e0554275891302d205740909155030a515403e801b00aa014c63b8fad22ba13ec06944eb84a61b42249c0b101b652dc111803f08fa124c2e384eb1156244c14f801b02c605a47b8956b0eb513ae06d804f0446094c7298a810cbe097489592ae892702c406d94b7237e11a4781841b0cc600dc3ee418982d2057c2c640db81b6124c0aa812108d2017405880bb074613ac7e9816902ba0624a748512892702c41d184eb1fa6094424944eb81b604841d180b108d2171c2bf8121292653a47cb94f309d5124e12f808a877b0b440bc93128747036c1de80b10cd602ec234942706ab0d54439436f9e1e50e47964189885a0e8a06dc0b10a9602c4a13887120da21cc331836f01b611a48a2842d1ec25384780907324ce0624af1436f81b6171c1b7849301610dbe05884690a7e02c41b7942686ab093c8868089000a207444f90bf25b60d540b5436f8162093c439910d011200143358469228a10b4a70836f1e0d171e058825f0f950ef6058846908360c1206dc0b1077a036c7ae854b806e11a420d86630fb914fe01b841b06b1036e05880db092711a400040db81b6055401f83bd092638c47ae8f171c4a0594030816300a23f5c2978fd3277e0a3c62388aa89270ef4058846908360d6401b8f76877b52dc058432d82fa0f4c0df43058cd6093c8e940db883602c4234866321a253a406d91d281c316dc75040b180d202c4070827700ba0b0c1824309848a4022070c36104460c240c2830904aa46fc0708255044600fc20a833d063e1ce4455801d21d6079c3228a0327690c261de8255237e0c24070c0e11e5d0c262498155237e088c01f8415065a51e48aa94390c3e00742578309275214fc33688551e96152c825449384aa088c01f85c51156007424945c5a03605947bb4493844600fc184865f0cda394c93b954c877b09541de91bf1e5e0a7432f866d1e960fac9da43bd8966038672c80e0830b13340c240b1877a0d8405893eb1fe102c61de83611fe20ef41b08f470b8a171c822930710e64434058900902c605747c888991f9902c622f81551d0601a42498f9122e2135c05845c782ca057c0b48f911f9a44c480445c588d219c420d85c489b705cc26d931c8b8b09048e943a982d20ea22d5c0510b43518c04f459f82f22d441688121297d16760ae8fb28b2305940af8f7528723ec21e5c16902ca057c80395a51ecd0ef61e583bd00d23f6c9838873221a4fac2498f7702f63cbc72c90f5044a08745219324892700dc90043cb877a124c1e5956d1fe10f2e20a831f0e660cf4ab683ca89270ef423e849329ca1252249c415063e1ccc19e94e507973f4c7f9866d048a567a1dec3cb077a4fac7ed43cb877a12cc20a956d1fd6568c8f281691f3e3d948988fd2877b01a401f847d07960ef47978e591fb601443389307115604b443b820f043a290c5278c7904ba4f8a1dec039082a11a42498f3f1e3e47943389307077a3c2414e8873047a092c0aa885501de3c9a249c03f08d211f402888ab025a08742c88feb1cea19c41de8a431c2e08f4125809d0ba2471c80184932519164610e8051025a2acc20a846923ca53947b28e351fde290c2ca8c7913f64334a4d8245047a114c6f68fd28b1b3e5ca498fd289b31cfc26c4587a766161612c958a8b07441427d91ce8b0315dc5ca457f89a218ba242c53923e50fe616881792626039c01384af07f22d420c4c3a501ee18848cb9279090a06222b5c04329a10cd60b78335029d038601f82231156450c9da82a50cbe03822afc01326dd155e31194ba8aab0874521454d88c243022a5c4690fd22184439926e8a933b5c8df8f26860b3bf47f8830520490bce17993a88a8b174417983748a87170c943453f8b864be229dc12907c605e451041af848206ba28fc4cd043d0fc61f88f3e8a2b16544fb45139f2e3d747628df31fad04fe09f92668a1f1e24682450d84ee0c4494d450982aa013401c8415267e0184963818f277a14bc2c981bd08760424602409382fa024a163c17b065e0b1a27fc165246513d612b92f289e741b486d417789ea396c0bb84f289eb166481044f39ef2408c4cd8fb4867b105419e4485a5f61212277cea11fa513ae0af8fd689cf1c6caa38a7a898b51242ca887113ee41b413e809486b3093c1ac43f387e63cf225cc243009e1884234866b23324bfc46b853f13c9003605e800c893b16dc3f644958ea23c72249c7350d0500ce7b88edd006655447eb44578c06120a14bc2972891113e87588aa85bf013c16f444d82425354a2a44459d1e2284762443da77e) (ReplayFast.packedGroup 6 0x3a8c3358355262d02f63e58073806601f403980bd01b640240b4816302ba3bc475790991d81036e03e803300e602f40d79275273a473c752816909923aaa05ec1af011501ce034803300fa02f40398e9b1b7e3b3412092751d5e0b441588ef102be3b048f984db087e17748e14073817a00cc03e85e308c201cc93a80d3a386021603e8eb080e7021403980bb23c2030690081d4817b00cc03e808b010e00dc03980a384823b32039c5e308c2470c06d403380e6097c0194073814654ac019c073014602f40199024801b003403140bd809a107423480ea806700cc06980a3083a11a48b98aaf02aa08f405e84830cbe07c4060866d2b5502f655791730062013420e846910e621c443a906d10be51a43ea907324ce0f1c96b880900c607d407883a5061e08bc11588350f7a128409c80bd0f7d034e051804d083a11a406980eb8fb61f7c886885f0faa21cc9d0845710110386312894681a701cc0519173155e034c07089ad047a055403980a3083a00cc2348189090203ac0fb81191e423cc40ae859906dd03ae2c9803308c6055403980a3083a11a414f80eb0a5e1f442b6885f0e664b5c26f80ef0b2600c45258176831308f403988750faa03ac08c82451e4104660398033113216747fd40eb81461074026803100c60424404820f02aa01cc019829f01d603be79081631e0503aea65818f0026009c0dd83e5242d03860608073204903060518aaf047a45cc0aa841d006611a4231873f01821f5443a84830902197c2c9939a8183028c557823d22e6055420e803320fa03040398f7681a7028c8b98073006603840698f171fa605740b18f9711323d72070c0a3155e08f48b9815500e600c420e803308d203843ea88750906120432f859324023f6423186d281c3028c557823d22e60554039841d006641f44b780d301823d72069d1e901450306070806080e711a4a7480a3083a11a4060808f0d0e034c048807323b603ac3e9882481a703042598155014600c420e846901a621cc20692c681a7028c343910d00e64cf4a0080a3083a21549d484af221a4cf411e80c10d0e12cc039914102aa00c401980ef1ec60c0c03093311fe5030605180d301461a1c060910d267a0c24039c0a3083a21541ba85d1221a4cf411e865f009a00cc23192992a22164c2fb807281a71f4c43088731175030605180c10d0e197c069885d0fb22094107951681a7028c118815500621a1c32f825300660cf4a908069083a0dd4abe85d12522034c963859307be545c2848a8d03820aac10d8df10771034e9e880a2818300cc19e80a308fa45dc24a40a380fa3b8c20a807d018200cc20a831f0e6601f4051959f0cda3bfa051c33d00fa521a019c0330146034c80d841d08d21a1c8ed80eb104a222c3e885f7050903ae075860f061900ce069841d01460a74118815505e604640198253031241f43ea8875106640920c4c2f30232034c1188165053a51047ba40338146034c118829d006645040c4403381a608c414e803285e7028c069823102ca05a414e841d08d2013c1e58e3d1c721654a2491fd10e2465443a411981a608c40af8155053a04642e240d380fa3bcc051807d1dc601f420a84b323ca05a476b85c71d61028e069901b05e6034c118816902be05940518f211e1e12b478140a381460bcc118841d08d2034c1ac815f02aa1204a24859307960f7c94481c1031e3eba1acc2f3046205a44398875221a1f54557823d02aa0bcc20e80d30b8a41f47fd42f381a601f477140d3882a44f4069904501460bcc069825504ee08c40aa868706224f449638593060b197c33690471cea0fac93b81c1038a23d415542f38b1a034e069829d8a7e124c343841505e5034e05180d3053a05a420a91e500fa3a342e38e90853b105405180d300fa057c7608155108e0a74a24841510e621549d4816900fa15242e39508853b05a420a91e500fa401c2e38eac81a709dc18880d282474a6c77b40d3a5a210548868873289201f474e929b1df1028e069901b01a6028c091807d02d23b44a718fd2824708c406980a300fa3b14768824b01164434439807d260e3b12069c1232562048c06980a308fa0a741f9816920110a7614e86870cbe15148bb8fd31e36058c0ae8f611f3647ccace9298853b1054234816909d61a1c29f8fd3050e151c412915b2751048e06980a300fa10542348ef302d213ac1208fd281a7034c968910d10e64b1c2c98469082a1f6c42f922d131e12bc14e807d08fa049421894e70a21034e11880d30b19028e03e812306b210e4182816502aa057c222804309c2028c4598189824a0622222cea711663d72182c12306b208c418244399fae22cc76e430580fa11a423e8ec5120e0c121acc1230c5201f4234847d082a00e44508359088a3c6c8f284930b8e3c02091c07d08fe05542a58033024640647eb8edd08720964018861d20f9048e0aa806900fa11a40af80a3083a00c408c8591203e25bc28a4119883a11a412c897720fa1f5443a84810b3612b47da40a380863a4c6da8eb70102063c8f980af2926111ca3081190246080c051403380fa00cc0b2851329c63d722a5c47f02aa01f423e84150072152c2e383f304b203bc42e87d920fa3bca2e3c039082a055403e846902be13ac11e80ef10ba1f6483e84ad1d81152e23f847d0a960fcc12c858d0d0e)) (q (ReplayFast.packedGroup 6 0x10745e78769179910763c2877317a508ce1ef82328837109c2cc93ae84fb0a1c13e8b2885a70b4c5dc434386860dba1aec013292d0d1e1a3835d06a22dd21a3cb45068e2d1a208c7651b010d6e1ad84110f0e1dd45e9441586ca3ffa208cbcb0ee22f3a1a5cbcd17961df45c5430186960c02206cd1d1a0a0d3c6a443f1807246ca07cc0f907e2360c3c38d3c850b0a147ea43f39a2a143c68743f18f021dfc3bc8d3a87cf1e2c3b98d5087971d9c3bf8d3e867b0cf4aaf9014879306f49c281c4878f2cf41f38b3a877f00e44bd41ed808607b4013887887732e743b28ba087532c345818b048717134c0734357974e495c6c1876b1a750d2e1ab834b26d90d5e5b4835716e90d6e5c58b8d0eda2e4208ac87b006700cc08a86190c1e2f021a4c34b1a390d161ab834519f103fe5b580ff06920d6c5b441cf839e075c01684430cad0deeab48ffe86b305a41ac436fa0623e0c915901486cb05a40b18f7a8047192c0088a2b0726008c0f3435fa67242b46be87711a710d660ae8fc686ab303c5ff8619184d0c6618c8c9b06f6341c1a58d1e868748b4811901d1ef20cfe23595c8867b109c2108ee483e7353441e90ab03e61de46a7431f863e0cf468883571a790cf61b2835f19fd0c7e6488caf06b6327218cc3bf19f6326a186c04b08e64c543f38094860b1c3419c430388423b12179c2f318a50bc6025934d0012060c178430196862d141a18b4685e731cc3b58c7485e3174494c918885bf11b402580310b2a108c8f29379098a47f443884f3279d0b4e5da8779176d059e0b387c8857b061c2ca9272857311ac4f642b3a142223415e429f849647aa14ecf3312e63c12142cff31fbe47ac7f0418d82ca063212fc671079108c6020842d097e0c62017c02f046106362cb851d25c1049e090816d0b8602bc093803f037a201c0c6830084771cfc0324233a50a520205ad135016a00b2118c46303e305c40f8422f8ca20e4c49a41f78a42057c97e41f5a0563dea0f8c52f234907ae25a8f0483c70b7c003800323a104662918118838f0494077418980c205747a84177806e54d20b5c4630ca60bc42b3414ba4363742091c5b72a020ac409284cd0e66573a08cc32b0f9903be12c83bd004e4a9a06dc18f03a5034e25884b710d903060af8f50817b443c60040898726078c3a24085a94618645e4407d88622d22019cb39166a182c59d400d896a105c97591d4801300d493583fc800b0014a20806900660024006806b82f60494023845f09ae375457785b701f6453c1c59350801b01ac05e8009818201a4019800d1f2201f4035845f0012058c03090090a5e0e64336904c80d701ac822407d800a01ac01988c100c250dc822400d80d6001401991050bc6473c8f084fb00fa003411882b91fd6055411e830480fb01ac7c4400d800a00c4026841d0066011c23493c91182120ca37820f10e621d411e81eb0faa071c006406b88d2001420e8031011202140698277001205a40b28155006601f423e8f91220a473c230806b09f6140c3fd40d3801205947b280c1a9c60012044c2310492188489b89f70a821f6a042c033273a00240b4807320110026118800588360024a13807d010a0024002846910e6443406040858012509c004807d10e644340448eb0801301f401980d308d201f4002800901b621cc88680c10109036ea138009801201f405e8efc80130024019807d010a4c5c32f8dc505663bf2042c07d10e6443404292d91de503061248c8d011605549078ec080e704942bf400981b6509c06d8073000a01f44398871221a41b4933818300120224751936501810026002800901b700cc039807d01b64c1c07740db806601cc03e80db01df478476640db932a0012039c07d1de601f40398efd1d9e12e4002407380e601f49838ece80e700cc9ce80728183323475940bda73a00ca039c873221a01f403980370182021a039c00510e241b403e88d71d45001605e94270066001422f80bd00e609dc03e847d10e644340778249011649d406d8a47213201ac56a8ec081df001403980bd10e644341ef90b9010a022601b9136800b02f4a13807d1d3a01cc1f88873221a02f403e846925b2048c12480890116001408c80ef01b5050e8f98485087e149c25285e52385048e03983df04a6443496c80bd0c5211a423e808502f254946f687030246483c19f412384d2066415581c10f4a19f205ec07d006602f4069d1e11df902f6019807304ee254403e80bd10e6034c74d8ef12892048a069c07307e200cc98b865f00e6095420191cf08d212042c9827712a201f42cd80d302730faca9782b281a737248dc40bd806601f4234910d017a3a6c7788081221a4b647578dbf01a63afc09c83a9201104e6057827712a2011c12982d109b653e42ee92ca81a72014886815f0a4249e471b808b0466000c0a140bd87e200cc23085e325b2034c019407380fa3b3c1698033008e01f42348073017a1f2c0aa8249011249d400280db0272135426b917122ae27fc2db81250bba03ec88b4139823203bca8f41199d82057c5d840ef82aa47cc057818f0a36052c19486210475036e019807d05ae3a940b494371d5502f603980bd0492022493a800501b601f416882b101de3b240af86211d821044a1c8eca81df0d04234866b262e05ac43940eb82be3b0206dc07d08d2) (q (ReplayFast.packedGroup 6 0xb6612a801511b20a141ad42d3854e17d4631414d8b3651cc0a64287824a07920a6c41b28e22d940a642858ffe56a4454427ba05e165c81a4275a05e3bacadb8f8083e710cc148908d28e505362cd8599202d04768f590348227081c80940ad9bb2412c7a5904720523a2416f8efe80572cb401589db073d00ae5c5827f16c500560158463015a00542f191cf052e130c26a86550ca6487c12a870500b607cc74540158056118c0568113297a0054139805b030a0474410814c830b118c228852d0a564ecc329411d8ace06dc2b74015822600ac056825507ca0f5432a85e1160e04749e9801508fe12c200ac255007e088c00a8185242d05362db82d28227053408982739fe600140efcf3b24364052089c34b029a00ac23180ad0dbe11ec13781df0226194c31286230b6e251ca3541138dbe118c2ed85e103b2190488b811306ed077e17984630caa19642f082730b6e0d8a0a6c02b08c602b412a93b50caa51fc53786590bc6176c2f0862508fe10c40ef814c84e7189419c870b005f0bdc01741df8b6e0f2a0a6d00b0b6e540456e85670e16251c18c82eb05b101f62c1841d01fd00ae056802b00fa077ca5e800501fe3ffc20e84e1186a06cc1bd814d06c9077e19082ff160e0a5c1f685e10756195411e81de840f486c79c41df8466001414281df0cde40f20efcb7f179a0d3c5b8407d805652f412a86550bc22c1c03e411d886204bc11191530552081c13a406d844601b48c7407d81fe095432a93d30bc601f4111834280fb11fc21883b8805702b403e802b069603fe002903c8057095407f802a81d319bc7f240b1807e4ddc455402b852e0bfc137862901d2496408e80b1050e124c283820100562d7420b8b84823b241c218802a81ff0bfc23d864f0c82178448d82e5060a03a607f823280fb02b4074811d00fa0d2c058c629016240f208ec6550bc64ed4218890701d24f4c2e681dd03be04748e48319046700147ff411d8caa17440f9900b023a074418c81252b26316a074c6550bc24fc448d82e705ca04c41ca86550bc2246c172875f05ce4fc417f835d0bc61744314807d04e600fc0f3801d00f6140428380e9067608cc13d831f1fa50e5613a82a686c74fc423e900b1fa635a413d4343810a0f1a182c30518b6020c1bb42f38ebe1d64172869112350a5e2409104850f0edc119c3e705e60a1a0e8d54d0685047632a85d128fe402c19e831906c60ed41a19189207a03869168f312046407414b8fb4815b0964a3f80ad088a096432a85e30c5208cc03e80b11c96374c90d8e26815b096432a85db015a399c0be80e1093d02b612c86550bc61744119807d023a0f4c0368395188e02b40e88ff307460dba056c0ad0779074608e83d304b208cc03e8395188e00fc32a81d1002e178458394bd0c5213842428c35016201841ff44e1836e0b4a1cac11d07ba0964119807d07a601b401f918e823b0964119807d0caa17842f185d1023a252c0ee838d072a49640bc81f30c520cea08ec259046601f432a85e10bc61744314811d05ca246c1a6834b0675047612c823300fa19542f185d10c521d7c08e81f3025e079419dc0b106dd047612c823300fa00fc32a85e112364f9c00e88aa80fb19549e985e10bc6241c218807d173e2e6c08e8b87160e12c208ec781023908ce12c865527a617842f185d12a4a0f7c9da8907086208cc3af84e1129607740f9839502de0cea270c5cd07be556ca8c891a888b118c0be89e884670f7c32a85d105ca246c27082a703ba08cc1c681f306661112270c3df0766432c1c881f302de1112241c4e50905136e2db841d89b610745e5876f179d136e5dd8bb70eda2ed21d8c3b1255912ae8df85aa87df16d41f7414d82da05320bfd3fd02fd120e23c84aa8027004c24143e78efe0f9a080c45d0201035e17780d6879b118c1e644d78bb6155a1cec4cd2259072620f8a1282ff05fc0e4430b86160e7206bc2f901ad0e7e1408b5a83c34d3c9b884fd073d06b657a855f269e07840a88153035a0e7e5b7878b0ee62e420f0c1e10302245a0d3c39f034d131612291ea897305a48d9407d88fe01f225bc6a1126908be12c822e894b04bc25242fb85d60bec11444b3807e0bfc4549377064e01d205ac0b5276512c65cd8b9d0bfe2e62255c19b230d12962d695d3038512562d691ba86372bd418d8121261502d601f822503a202d4623440d825e145a179cd69078a10346a489930ed2352a13dc44f04f60bca249c2ff0a16141c443444f996232743b58cae881700fc227427b84f6102a242cb5516ae1d945ac41338cba04cc908440d878a1032241c4ab0209120628091ce80572e7c5b68ba1170e1bd43b5802a88ff104c882890687730ee45cf4105820a13a223ec2ff160e0c62236c039246d0a260d381c2823b0a247f9406d823a01b437d906a882335f42088d7e86970d2c23687810f0e2f42236cb8d0ef22e3a234c5310bdd115e8789573236a1e245e94445867a0cea21fc125077910e68068597201d109e17f894b03d1108646580611eb50a1e14385970b363f8213ec27d16e50a1e7f385991fbd09e65968b7304f20a1c5b1433b86860cec465881b24563d6a13ec27d167209e45b142d388420b4a211cbcb179e1d945e643cbab2a2e6c3c583cb07cd0ede5c48bb50eea2eea119c3df071a0edc38482328843) (ReplayFast.packedGroup 6 0x9ec03a408984b239b473482770ec605f426c8e6702fe2dec2f0921f1f0201f412084a717fa532c0304075800a404c019902f0a3a40bc03a908d1f0205e4584815f024a524c7de407584ee1d8c03e406988a60fb202dc41329c100ce18880051fca00cc7ff9013002246fc77580350ec6095412284250046118c537805b1f0222640bd8fbd065608d40ae8bf504ba2fe419b88cd0141016e3b18163053217442db865500fe2e02019c0111cda13d4134826704ae0f7c157808107b60adc8e28057238e39dc1c287290625004601987631cd20042019c7630c5201a4008402f92be2aba015c5970e3212e2011c11d205d00762908fdc803340bc25a8f80802b473c20186ff235d004600a801100560d841394015805600fc008801511b2036400e812100321c9c39f873902f6375401186ad2766072c9f0844d0aba42dc5bc83c88047016c1ad40198056007400a80110032167c01180b100fa075c0d78b528047167c06c80330dda11ec0174019803a00ac00a802303ba0b4449a90f30e02006423d83a08047004403e80150c9a0074015807508f60d34011403391b21072017c033024200fcac9802f0c8619440448376805f048488992cb06cd00760178015003a00ac06c801111b203844c183710a7a10742ae856303660c1403e8bcb16e22dfc5df8ba502922c7c3598307026e032c164402f802a0074008826f0c9a00bc03e822c803b00ac00a801d0162004403e82010056005406c8bcb178e17e45df40b18dda11ec205822f01610076008807d003a01d607081dd002a192c01580d911b21bb4097847b00660e4c1a0838307a602d43728bcb16e22bcc5d5830501e6126a00ec0150c9a00ac06c803f11b203844c181e7003a01d40dc841c81c3005401580d911b20d6a06cc0d90ffe12ca06cc03f0c9a4fc409988a8815b4ce41af80ad0f121ddc6cb40ad86be4ce46a5876f1a8d01f612f80e88067192c1c98a2a8057004400a80330e7e00ac02fc17b0b6e0ac409282cf079100ae00a80330e7e004413788d900be193403e8ff3207a402c33880e10056075c43d8891269d01f646c82850e7e118c1ad87ff11520bfc2af82e905ca0c9c2db81f10511017e39f805f1fe60a2c13e8b53168242941418b4680bf1ce439f805f084e0d6c4c190a503d1017e39f802f050a0d6c3ff82ff04f20c047e940338022005402f803304b219349ce826f11b202b4070835b0d861ffc45482ff0e8a00ac098870303c23f4a019c05f002209bc00a88d90066178c23091cf052e160c36684c7083a48747f982fb04f900ce02f801104de005446c80ad00fa0d4c06c81c70065036646c807d06e20d4c20e81b7037203640788a2b0e020c62078c5e10bb61ca416881e5077a039c17d84a70d59036612f822c80fb0d6c3ff88a905fe09e417282871fa62244180405f8022005446c805f04b2193406c829700f9036613788d9015a0364070c3530067429401940d986b61b0c3ff874500561c0c38081ad1fa5017e008826f002a236402f91cf052e160c201841d1fe609f417d91b880bf004400a88d900be174403f80ad06b6260c0f4811501b20c7482e81d0815b3fcc056903c80ff1b0c213405f91b2038402f835313060dc403f841d04be06dc0d981b902922f2c5b88b09163e2bcc078849a81c309bc1b780e916c609d45c2405f80be01fe0568ff280bf09bc46c835b04be1ffc4548b631672053413c8131170a07cc57980391ce2017c181406d82de053a008c255002a0384231873f0e72478403f8011084e195c311806d07ca489419e813d20a210c4258406d84aa118c32b86230e72109c8f0873f276a0542008c015002203848f0807f04aa0a9c1a9806d067a10c443285c909610a9e00a80e1005e1cfc8f0807f2016095415381dd06010a9e12a82ae80ff005403f835301c2236426d406d87aa088c036938f05510a161a984da80ff0054070873f08c609549da828500fe195c311815182a241440e8c4310c19054615381e92412565c2b587f680ff0954142873f11b200442ed802f03a23ffc03f82a703ba2fcc2b18b812672054203fc28511b2565c03f85b72671074601785db00220954142866d03a20a9c110807e805f1cfc39390af005e22420e8c2550cda176c00882850e7e47b4acb807f8e721cfc46c85b717020d7c6b4815126361fdc26680fb00fd05461f983450691038612a801511b203848e782970b06100c37f91af07be03fc1af800504f503860a882d904aa00540e880e1244a40f40e8835307ca0dc412a833d057a04f49f9822d96c62d4c1168b7e827b07a463186cf0279038612a801114561a64070806d87aa0f9403641d184aa4ed4142833d207a0af407082df03d212dc16940e1a07a0cf480585d11456074438187012a6e0d64070415185b209541ef93b5067a0054142903d05d60af40a882df841e3d2c8148eff00724f3a0a8d2990e520fdc0f4920906e623540a8842106a90af68258f4b208e40a477f82df007211ac19f82bd0c1e3e541788fce85d7174416fd04b208e11b481442d984aa005446c82d906e20f7c1a982eb25320c6416f835308390bae00a82d906a60f7c1b8825511b228ac38082eb063310740db81b3029e0dec182cb0b16121db458742eb87be0d4c1b888d9083a0b7e0db81b3029e19b45a98b09163e2dfc1a881371f51))))) (q (q (q (ReplayFast.packedGroup 6 0x1c559806f019645140ef40cba28a2acc93185a71ffe4e3429483cd097a1ccc3d8824b202605ac0a5921e80df40f403780e3000e2acc2d8873507c61ec43db8753023a032c8298dd0823b047481790132b863e02037c0e3023a0d84037411d81c64674003804f9566044a001c471009e04840bc81bf030604fc001923282370deca1c8414822b05740b180fd9f7e50e47c140f982de0702078c2c5065245e2071cfe5000e2acc81c86671e7100ee8168fdf1e6611c4078402385aa0e2a003c01706c2001a00cc0191ace3fd200cc1691855001e0028017207a04bc003801908c6170c1cc83e302fa14b4a8a85248033001c8098fe51ffe170c231873315ba54040c4824b082e1ccc23190df036a0a62003c5c3025e001c071803b07c61cd43db80191faa403c7d58f6f0046070c0c1824111850066097803b239203e40aa8019082e08f418a403b9ffe060401d8fd5201e3eac7b7824b227245b201dc1811ffe06f40c180fd1fbe3e6401d8f5e81fb3ffc12581f5082e516c7c040e38b86038c1f1816f0e6a1edc8e480f984b20e42071c00700df404c20a8fff00de3f7cae18f5e80df092c00cc41700320efa020c1eb1e65001e2e1812f008201bc003903480df382c7258e611c4e1ec407d8ac902be1cd425784131ffe092c1df40078a76010401e85c3025e01bc003808121ea01441cd80e32986070a071c3d90356433404d406f807a170c0978841037a07148ff83d9226a463c623803d01fa046c91380e30982077490f81ce800f3ffc1bd80071faa3eac794824b03c5001e1bd8f3925a21f6c0038fbc808339b40378126802f005c020808b800a3f8a032d18b0c6d0106002801700823fcc019808b00c901b609281790389019603680f900ca3f7a07cc51d1d8e00c42378a0a80db3b1c0188fd511423c6402580f900da3f7a07cc5c308e60f8c0ac8f9902de4ba40e08125030613fc7af408b802e01047f980330116089c045846f0b8604bc46e8f19009e01cc7af8165235a00dc9198f990306540a045cfd511423c64045817d0b7a0f8c477818324e2231a045cfd511423c647ef84730072013c0ac8f990b8604bca818183246605948988f5e8083005c0199529000a01047ea8fd308de50dcab38f98808300147ea82491fa63f7c0b4808b0e36010446e8ec700621f7c3ea87db10be1f8c51d846f009a0ad483f841f0bbe18e2020cfd31fbe05a438d824901161f8440f9431095e1f6c42f906d0fc628ec28e80411e3211cc07c8ec71c4215dc082c41f25ad03e651485d124a5037e06f933c81eb00148084017800a005a067c24f24e9005e067801681e74a543ed8ad4819f00cc15c80ce81c3308460e85751865033ea7a88a124363cda04bd19704c21fa404b4017802e404a066c51d049e4cf43f0881f0fb602d4ab080e902ca48ac25a862a816b175414e40a58d8210f200bc005002d01b62de817d07c6007c9059082802f005c81d806d205a399473185bd261a3dfc0328fff0496058c07a91451dd101b600b806d00f7237479b905302d205940af90091efe44c47dd406da3ea3ba200bc665002e01b40528fff049a00cca1f8db700d601ea052c065287e3bb203dcea91ffe058c12d8bfd02e203cc75c406da87e00cc00b807b1dda3ffc77380cd02d209342e180a51d2a022c5da804f0fc61f6c3f08a3b20da217c40f926700da15dc209840e814b3b9c6db8db91ffe0334052814302c23ae2052cfff1dce1c6c0b4824d1d5200dc9fa407b80e650fc7738ea9049e03e2036c1690169005e3328016808305a49db81ee803f16f439b801e805b0644199806c802f090c216811521b2110400b8135196600b410094ba805b04c46554017885a045486c84410082005ca5d812f040201ec02a85f2802f0454019811d04b610b4097813321b2110c60f842d025e451446e84af09a2038456484bf099e01040eb81cd020a2144206894b07c6005c0008dd0802f089410784d101d20d0425f84cf095e010402e91b70e4a1ecc3aa90c3188e44d41c78017005a0554052803724ea1f8c3ef8a4f21ae0a4c06787fd2a0904ce10590511511045608e8033228a23742688114826318542fd8c4520a232da070c5930b860384818411d874e28a446e9145006604562e8885101d24fdc07840f9889649d2079c52321da1f32078c0011e6503a606c8f0481c351747c140d988e60002009c027002502d6a6b84e70ba2373a032c73700c901f62ea8039049e52c49cc4069849e188485f826124c229a200ac0d90ec6005403e80b51fca40bc13d851d00d21c4413d902f002211841208fdd195a3e0432691c280d31d8c03e80690e9a004414b8410802b005406cd1e1002100563b180d911b202d4008827b04aa1d8c1db83df0029036612a82190021032e11885d90a9901a63b18068816b004433685990b062ed2058c2450c7d0226231873f04ae51b4a3f83ce80eb1c143ac870706ed01a66c094bd11b20bcc07c400b82ba09141958235011a09743f187db18f21f148348183001500460088033800a40d2011d4070a463eda008c033000a01d47ff90131cda39a413b80110ec6092c011808901623bac2c98051007e04b4034812f0386155445540b19ffe0f1413b876301123bac028812d00d216dc03e8d3881133ffc12583c504ee1d8c03e882280eb001401980110112) (ReplayFast.packedGroup 6 0x16002837a827b001420a4137800a569a09ac0051cd504ce002903882630014734412d800a39ba093c0051cd904860028f7e823b00147f2411b800a3f7a08ac0052059044e002900e821f00147be40fd800a3e0207dc0051f0503c60028de681d3001480940e5800a3baa071c005205d03860028fe081bf00147d540cf800a3d42066c0051f79031e0028ec68187001479c40c18cee49da03ec3eb00f902de2d692e6816b0eec59240b3a37e000a056c2c30005029e3408016804f16dc0bd90b9099a0494021882f01ca06f48908027075e069a014c02903a5025e2978175071101f693b85432a5e0aac47a81c0801705ec092800a80f709a496440718dc20512037c17d093901a68e4838c80ab1cd402a403da8be00f202dc04726a21794276840480ab19dca83405394762bf2027d597040501061ef818f1e9257b408f94750036518201ec535277243ec24a402d866a02dc2f282530a6a00b4059945e8077094ca9e40298666459a003d16f0fb644ca001c0030d020d8400280071fc900760028fd4800f00148098039003a228401d8ab310a2001c001865f0d06016c01481af28dd00ee003801d1142118c028803f00061a0c45585bd0e6600a410e8fff0956092c223805b21bd00a623187330b7a076c12c926327620e649a391c90a5a14ac97787b50dbe4eca00ec0050225001e002800680171e949ee4007a026081c0288007025e000c0ed86830b8600fc09688ab043a002c1258fff276214ec0e18a430d1e1a7426e80fa801753842098051025a000c341812f03b60074014945b1cc2002a014c051025a000c341812f03b6379c005401da9c2104c028812d0b8604bc00181db12ee513c1bd83bf095e03ec005ca4324b631e2003c681000700147f2800306c200140018007009e0042001c00b011600140019145001640b403d80028017000c8a280050016000c00e80071fbe1c5446e8f191c4e10b40978e31074e467caef90271ebe01540298c4702ca00a40379461094a3e647f08da5101a4862014c7150ec61d2c1248be1197600a40eb80c91a2d007633080068017001400380030ec604bc46e842d074e577c01e87ff048600ec00e85ad001500f600188dd000e19a4aa2803a8017090c0058096803b1d8c28c84cf0e821bf45c093ad0159002e3348029230212bc3f18407147617448d04003800a000c7f180070cc2000c7f1824900063f8c7ea801d0016001c7af803d1fbe16dc0be8070807b198425a82490053059438a918105961f8421b9556803b000c0038fd51fc6092433095651fbe529ca80400b8006001c7f18661000e000c7f18fff0e2e09249408fd48007000c00581a91e6d002e001824f001600740be94f3005216dc09788a115664a3c7b78fab201e43a49924029a9ea3ca200ec0030016093c00386690052001c01e804111422acc21c900d1ede3eac38a801c80833ca47998f051e22552c02087150a42029c8c0403d825e001c0b7803d114240347b780c31e9100f605a8f288053001c8988f3911422acc8068fab201e1c540af94a91111002e0038fff0e2e09341e2866900061d8c014803d00d206240fd8f291ede3eac01b800a80d316dc097852f02e24efc947807d1ffe3cd478281631862302c17083b109d2038201ecfff000e1d8c060817b1be62acc788815d213500a60038fff0ec61d2c01e841500520dea01ec7171a9230c40db8d7f007a2acc5e28f28807b2f1421c4029a872513c79a8f2923d63cca001c0fd007a000c0038669005216b4066817d00d203c40638f80819b001c334808f00d21c5401d40c38e2a030a03ec5ad025e064c0b881bc807b001c3348fff0e2e01a2001c029025e00f49ac8029007a023c003803b049e05e4a1c86690b5a1c5403e8fab0a42057c5fe8c310702000a01ed439007a001c33485ad0ec63ffc1e2824d0e2e0334a1792132a020ac421d8a9b0d9e1d0c37e8aff157e067447480ad193e075c27b831a819b001c3b1837b022900a601486671efe032e01b92048187032c1c0898317b22ff40618c9281972f8465d8c3101860de468b40c78cd2093c06780610fc6308452787831085025e0748f7c80e3175406f4029812e001c3b180c1205a19a404b80070ec6030480680391cba397c05d812f00ba093c9cc802915e61f8c3ed8263021e293c83687f924ce0c2c038830f0525030601e812f24c9025e0038097018219a404b808f025e001c06381550195031e0038715012e14f4097876315e62f34063811b0e960e1c06680e316e203245d2411b8a7a1d8c5e680c702de1d2a04bc007012e19a407e4097812e03f690d9010812f02ec29e8465025e001c3b1805d0e2a03f4a03811b02aa0decab48023121e2bcc5e6810f0e821fe41c986fd0e0620a42338bcf16fe3b0c09b809682371c5429e8763022b2c245e681790e9503f638a853d0ec6187c2698bcd0e9605cc3a040e39efa3d4412781e2818f1d8c0638f7d1ede121c28e83f08197030438a80cb02ca031e29e876317ae30c40668c19096a031c21c8b19201d033649b86cd2aa9032e29e8f7d019a3dba060d0112066105c0c68f7e80df0f741e982fc800f00147f280e3000e01bc0aa80c124c614a47ff90c50229030603780e3000e0304818816502be03f2060c11b0b620f8c0aa80c1032623ba060c06112ee03047bd406f81c6)) (q (ReplayFast.packedGroup 6 0x2ae04c8095001a50fc8244099812a000400c8099272e031c05590412096020c82440ab8b82006404c8001001a00dc23980ab083e2e54056815502c6052c1ef9002815b11cc3a780870aee073c3ed40ab801a006423985c102ca4b643a787db10be041420f85808133003404a8fef00023fac96c87db0fc2207c0b290671f3e443428e85c1003200dc0d98ff101323fcc0b38da50b2e3f4c388854f02de12bc20f858e813319d40e54095812a000404c90b32035026600c92d90fb641b423a85c10132137c55d95830b11026600681d725b102562e080190932000400c800d011e026404a95b71fd5026632f939f0019004ea1f8fda80030064601836b0026000481040138026000400680cb01563fba042c65f273d004e0008019001a023c063911f180656e4810400188b6170400c803700022b74a1b8711010a004c6e080c70cbe06248124013810a004c00094371fb5021600c800d011e021404ac0c72b710216009845b0b82000494b84af001a109409f8099131d004e0098001801a419c00c800101760212000c00d20ce11cc04a80012a92031204ac00d20ce0064042cf9f018e447c7e695291f6500062e08019001a419c23980f3088e4e9c04a80010109025632f8aa30e663ea47e7824b21fd004e2b9845b0b82003401b8add02e24a5ca1b8711095e03640428ea10e661c9c3ac809502c602b43ed906d1c42060c978801317c502567fd900b012a4392079c00d20ce11cc22d85c1017615a40be80c59f52074405640bb801a12bc26495b31f65021622d85c1001a02140309052810b4a5ca1b84af2b66409200cc0c5010a104c00685c1003205fc214902480330314079801908523f6a00cc019017610a406280850826003480d8ffb204a1c6c96c825124861f8c51d91230c0617f431c40bb803210a40628413001a406c96c92430fb6083c83684712a6500660628413001a02ec0aa816500c200641ef814b0b4a11cc820401988520062079c0c508b603cc0308163252e04bca9384291ff504be22d929715ba3f4c1478143155629947f98501083903ce06280850826003402e8037017610a481280870fb644342389301289a40840be817101e63eca062c0850826023c04880c508b616ec097813fa27a3fc2097c15100190316209808f012247940d39044815b058c0a740858852170422e8413001a031433c8d9f210e0b6c2338449015a40848338fb3025e406c0b292432246083c2f48255041a02141a982ae825f10a42e0845d15ba05c494b8733027e140420e9028815b003402591e5015a097427a812f2a221f4c404820f04aa0aa2097d00302c60722062c42908260034062812f23ca0582097cfdb02ea406a062c4290b82003401b808f025e3f6c87787d120da0312097c00d23ea02640e440ad806e449c30d87e9221a2154ad092d0801b02b406a800c814b414c767400d801a3b8c0529433015b039400680ad01d102960978133025e003401b81bb026203940748b1b228a00cc23880e30a3a0292097c00d01aa3b8c214814d223e04ba0a6c19701aa05320cbc0d51df9056e12481cc829b3b3c01b904f273104be77993971dfa020c77f40c78cf250a204cc06102c613ba006c03724360c4400680c7029a16dc89580d5024e04bc0ad82550446454c8a190eb0fea0a942e8818304ba02641fe414d82b605342e085c30b5a038c07f8033225606320adc0d5035105360a680d501c644aca2d40c781aa031a0a6c0d501c6053433b80ff03c204bc06a93b10fea07140c1816f019a537c0ad85970826065c01941e181aa04da0a6c0d5047a0914111814c801b486c18880e51d9e1704a948efd08ba19e46cf908709323be4224841303c23bcca2d81650a3a08f4950800c83c303942e095291dfa19e424c8413210e112422e8dc501123b5c0b182550cae174412282988377000c0724029831e57b43cc816d07be00a40dd40cf82ca057c067403da516006c01e41df849e4c420ebc7db10be11c408241d3a5b2074646887da839f217c08241cd8c42464a0e5c7e91c4221843e98471083e41fc0828571041e15dc48541bf88e2001a0dec4af164506e61208261047106de06a8002836b0b1c01341b38c422c82012d529004a02420d8c17b099a0da20d7c16d024a0cbc0d894d30c3d06b62e8820f001106ae02584190aa6499a0bac1650911052e0a581c0815710940554151842a56cc92184af252e018204ac41908e600d4025885b10a62174434906d10be1f64710809522b24c542bb857d050209fc3c640a582ca001a041c621049205d2027c0af02da020c33c82550086054405293bf0436013a0d4d5290265069ea228fea833b1c2c11f83768327197c3348016805b064c13b8311005906460c180b0818f000c06341898c420924534414b8296071201dc179007505fe018943c80cb00c438d806514f505d633082ca82e7020c297837682d70964a9e4161a4363faa0a1c45b0285011622f8045012d013e15482af075a013a0a8c5370a724ecc94c414f84963002079c0f31da2419c7b3405b8dca016a020d58f008102c60ae80b0802b15cc00a40d78a62120a010c2e701ad004e0108012814b05b4052410184aa04020a6ce53046500b629a802d28bd052e084818300624a4a0a4c2510119051633a911c828716e4721413f8b76553c52d83310381) (ReplayFast.packedGroup 6 0x36406f84490876119c07780e9006a00cc09380ff06fe10641198169048a0234a2d87e30fb603f43e2906910be00a496b80cd0aee02c2077c0df0b2603fc33b813881bf03642cb80df08ee025206fc5970066036623c8475009d034e2278ca30eee330a068c47704e100b60be845b005a19fa065c5bb04d5032610a8454818b46fc02740c381aa013a017c241005d02fe04083d08003000474d40bb80023a7205bc0011d1d02ce0008f26815f000478a40ad80023a5a054c0011d2102960008da081330004784409580023d0a049c0011e3d02460008f4a811f000479f408780023cba042c0011d3101f60008f4680d30004746406580023a7a031c0011bb50156059804f8002030a025c80b03161f143f088cf25b500ee23b819b0b5e2d8495c81ff191e09b4a6284f9016d00b62dc839925d2420c2818aba804b114431186250c7a543200cc0190b6e024a00cc6a70d26176c200401388524e5a006c67707d6170c060807d030212ec02a873503ba01a2000c03b0026009400680011d6206c477993c11dc650e423a85a9003203ac0524019a10e54a477e4013805a006401280010026012ca198f768097009401d800d0b5211d49e081b128723f6c80d8fb3042a057c92184130109004e0098f9127824092009c013278250fc7b24019804a00ec00685a9005a00c402580d108ea000484390b3204a395c7bb81b12872375c80d8fb31ff638dc12887e30fbe443451d87d500ca10d420f8018805b00ec006802508ea023c2d4802d210e56e2016c031000200b49028f64805b00ec006802d240e50e40688feb1c66021c7cf402d804a00ec0d8800c804b00ec0068001011e039407e813501a200b4074804f01c6133429485a308e2106400c83c3221a009409991690239013e01680e900760394018804b01a204d400080fd001a50e409280cd0a4238dc0af87db0fbe41a43ea8857084a418492180630266084c10b80a902220fe43fc8233127a099411a402d8076003400080fd01ca00c40688135248e50e423880e3005a148471b815f221a0064209923b037e04ca01dc0d5000203f401d83a701d100ee06a800101fa04a409381b7011e088c0da803b22aa06bc20b9479012248b412a9576805f0924045402b8b66025200cc031009600043e987e92795003600c802b009e0034017901b204203a423982370b663ecc9b181870fd2201440e813b016240947fd80958e7e0e72017c019009e0034017904108e606e47f580e3024a17045669003084a09143e182b5155d00be00c804f001a023c013400d800203f47c78f8908b616cc006802f0306061c7ac817115ba53fca48400d800202547b280fd0b6637e46fa8249048a3e440068f6c812b000414881b8809f00ac00c8001009e3e3c7bb80952a523e4204ac001052202540dc8f64812b000407e82910b8237dc06880c708264dfc0aa816902960f7c7b6404f805600640688031009e00cc09a80e9192a0334212937f02d212b4119404f8056006404a8099009e02bc05695291f9902b600c802b012a026402780af095a02b4968816913a102b60b680ac815f00c428e90251f66049402184ad22fa3fec257816907d102b63ed906d10de3882055c4af299d013e00c804b013211cc04a853d0056034402784190156386c9bf812502aa51e407781ad02d502ae02180af0392055443781aa809f023c72c8e551f66013c2568fdb170a3fec1258238813302547e580af013205a421f90068133006401581c92041025600c80310096056401590210062012c0ac80d11cf6021e018922e80570064018804b000200ac04381591f1e4f040194087810e4f04098808980d6038a043c00101fa0dac7c4402b800200b401595b1286e3e22016c0cd27823d62015c001009600c4ad882911f1e14746fb80d100561f4c3f4841f279500ae00080fd08520a4488291971f21006607280011d624f0477180391df204942e08019046e05b4779851d005a3b3c56685431dae00ac77f402d80023ac4092802d29263b5a016c27700023ac407282371de605a4052401981ca000475893c11dc600e477c808f1d8232540138ef2801b19e404440018002049c0988087005a003401b80950266118488285e3239e006420991490a0246e43ed87df04c2038c42f87d5023a41fc2b8816504aa083c2f486070bfa081432d923d196a0e1c09b4095800204d4068802d001a00dc89b86210fb6217c20f8471012a041425087f2812b11c43ed87df20da217c3f987d522d604142b8907f074a15ec07b84e303f2085c41b4087810e00b4000800d009600dc0688019026a03a43ed87df084a1f5442b91e527520ff4031880901c612bc06480bf0ba6042c086821308c616dc94b8aa3019a08cc132832b04561f3442287f10dee034a043c001026654a4074402d812a0004006813303be0474a9480e9005a419c90680cd0fd250dc88692d901c500b6000952901d2049c0068037006611c483982390fd209448868233010e00b40304095a3be006600092d901c600641198ed923c203a200cd263000200342db8ea10476018496880df20ce044a000c00d003217040008095013202ac05692d90fb641b405d912708ce021604292aa8177098404c40ad806e41041308215061a1094882901a81570264000800d015611cc05681d3208902b605580d90131))) (q (q (ReplayFast.packedGroup 6 0xdc03e8679004e23140434027809e0004062800f006e01f422e809501261094ad680c70892009c04780cf0122063404c8dd7098a02ca013c0c50126013c000800f006e01f433c83f505b6170422e8027020202cc122802a806f00dc049804f278202642149397223e0244041808e806f44fc043402b813205dc3ef8857001e0254018802b023202ba015c08710064a5a009d43f000300ac01b8001002602dc332802b006e00ec056803901523774000403b806e029201cc02b006e00043108013016e093c07280a300720194334803b015a116c2dd817d252e53c42b487110a3618d44528ad9020e01a4022933d1dc500ee01580370002004c05b803900ca1884127800f010a466ca1d889c807300ac01b80010c42004c05b824f001e02140519083015a00ec01c8068807700dc0519083015a4c740078037010a147401580010c42004c05b824f01d6017c03480451dc600ec077808c808b004c01b80b7001e0214015800101ca028c22c917f0ba2011202fc0370056000400980b7049e003c04280398856460201bc0e5002600e405a802b1dfa00e407293c100c600dc075862100be3b8c01d808d0fc628ec038871b0baa18da038c01324a23f4a031c0390146533a01bc037002600ac7648ef100c63b8c98280631dc6017c99e4063817200e2022c66508de056a01cc0e500e200ac77e8045007200dc02f801300c602343f18a3b0baa49444b98ec880c700e401b8013292a0752022c0390026525475140378056011400980371d5e039422d805f08ee028c021809708b611dc04085bb2bba05ec01694fd0cfe096c0ce90090f4e0d1c57c40458c42017c0098ecf0cca0114771803b00c5011601b8eb1001e3be431080e508b6017c23b80a322fe1744319889d008a510c760403781a218840729465082616cc22d8477092e197c06880cb1dc600dc02f89a481a300ac77e40bb831e03e204bcbf7012d02e69e080e48147039405184af01763b8c05c824f263202ec20b8ee2817302ec771803b095e02e420b83fa817300ac05c84cd1d5e000442e8ad900be02e4a5981068177132405cc0e501723b8c22c810b017502e605184af00563bf4127945101760394779801302ca03ac75880b588ee036c1b6818f180d028e0098ece80e30414771405f802600ac12480a2802700ac77e807101ca1164085805f009e004c01580b500ca0294056804f2782020c03440a580be0dac027405f816a00ae07280bb001e3be40158477041256b476794331dc6029477994b300be0b5c76b824b00b63b02052cecf1dfe0a7c76b402b8056003c77c402b8682039422e80d101aa02e408084510a5614b42f58585276602946e48dab0036055c0158da681ab035438880e528663b8c22e8ef301ae02ec07b86452666071c20980392a12128a06bc0e501a23bfa06ac25901ca0344a198ee308ba035432d86550c4a19e405d8ecf021a3bfc7798597007203ac76085c104822fec0fb81792a11035607280d101aa1174a198ee30cf23bcc05d84770c76029c76781db0bc2176c2e882591dfe035c0c791f726b6028417b826c81af165c28e80eb05663ac42e0824102f22fea06ac0e508ba03cc05d40d1a8663b8c22e86750e6a082412c897728fe195403481010ba248ac77940b98b7652cc75080a8814f020423b837680371cfc23b81450102117400785bb28ca05f403a801b1545016e01c808d046a1f8c3ed825d0f8a41a40c880a0803714041d4400f801e02e4043800f00b6029c00d405b801e016c04940b9a166006a02dc01b08ea4e4c00d805b1b3e003c05a80d5003502d60008071aa523b8a02dc00f003611d49c98d9f2b72021a01ec425077d00ee01c80311dc5006e027800f8a1a00f495c85af001e066c00d80b5007500f60cd8479007a14340ff8aa7257100f6007850d0d060afc0cd85ad0b1646ec2998451164a536428680d71566039401e800f01c6016c07488a1083211a43298657047a09643d5945b235e24d410781ed01f900f6188827705da006e0cd84790171003e0cd85b129b211e4040811102260344945935b034a4ae400d800f00521f5c53b81c1025646ec86e807122ce04a484f867b2a2e00f40c0412b89f22aea094d2b903364d6c13641138222044c0cd85b129b204c423c84f10fad044e5598113239e14340728133287e0472089cab302624a6c07480e522120472088c50d251616c40cd858b0eae4f7c95c410d88a211241b6818f003602840a983b31d69042e2149332820b11dc9c941018b76267207bc45d01e711dca0b40b9814202e413640f1a77249640d140ef8fc628ec84b40df825652d2062d1f50175029e01c92010fbe1f5488180a680c7425c831920080530c440ed85c100c6566c23b827705de0b8c34f82291b86440c01487d308524434a2b8e548053076c354869709224aac60f84590bcd000e2c9843b0892037c00184770052031433c84990122033e209867906fe231404380b3048a3e942e88100818b11dc05391f5012500a606f800308ee00a403e80a7000611dca1f8092814f035405d4029812201f49cb84292a52021a001c05501ca000c06c80df08ce164c23d80a7005202c628e8032805300c40998249000e45bc0b487db04660f7c0369181011a03c402080ce800700a408e8029000647d40724029818a039413b8311009e) (ReplayFast.packedGroup 6 0x170c4bb8233015645f400284310a22137c12291dd081d02ae02a8001009a12bc02a8001238201ea035c17b00d603a40d4851f015901ae055806a815b0fd40d48011801e01f400880fe81570b0415d9342804f06a407a401b8036009a001c0030b42009a053c0a7004d00b6001802c81534d8401340a581e6009a051c0bf004d00be001802e8143000c0db409f8006572a04ec0030325005e0018016813708240134099800609b204bd333004d0256aee80268127000c7e9409180063fca047d4b3004d0236a32802681174bd40134089813e009a043c0031fe1021604d802680af015c01340838006022a03ec0030d050076001801c80f7000c08e40758006046a038c0031c5901be0018fea80d3000c7f7406780063d92032c0031fb5018e00180e080b7000c7ce405980063e7a028c0030451013e02880268097027401340479522009a020c18f004d00ee0ca8026806f0664013402b88ee009a010c0030cfd00660768026801b009c02c81fd1521001e01b80748007009c00c9529001a001c23b95ad0612009c00c9529000e11dcad68021008209dc188800307b6019a001c0270032001c23b95ad009e009c003867b07be003411e847700424e4cad6804104ee0c4400191c500de088494882cd131608440a3932b07190066006824900310036013802b007654a4003847700424e4c2e0804104ee0c440018e591f66471429183c1030645b47bb8dd7001a3fea01dc027005654a400384772726003c810402b804e001c23b95ad001e4124013800708ee56b48df8001006200ec04687df10ae006401085c1008209dc18880031d063f348e284250a464ea41ba83c1095e060c461802a8077009c003847700421704ad6804104ee0c44001815500c200ec804815d1c2a3d5c97291c48077009c001806102aa001c23b80210b8256b402082770622375c6f887ec8057009c2e8800708ee56b4010804104ee0c447418f910076471200cc027000e11dcad69393204900360ae832b00960502003c027001e214413b8311237e00040188003001a033401981330a4644fc00380e900c2057c04480fc801b003c0198027237e11fc00780030002049c066801901c6003407f805b0b2e08cc01580e9031a175c05580fc805709dc18880470e5200aa00cc027000603340938277062246fc8f08431024603f400c823300bf091408c400d804e095400782770622000c33b85c307d654bc00680c1024a086c11093a4808f09dc1888255008e473c9d184d7236d013e01391bf000244fc7414041804e11dc03d4003804e0104032804f00c6468c8df8907001e08cc001805f00d203a202fc05f01f501a6034824502ed01a63ef885723aa038a032c02700821e62031d4370006013c07f8027001e013c0208233237e017e000805b81c600cc38c824525850106013804f024e0102001c027000616d40c7817122c9000e013804f00b619dc007818f07d6170c0e080bb02aa08cc001813280b7009c02f805b04ee013c18891bf031e0fac2e181c12bda241ca9781c302da047c13482ab047a095408a80f528b6048202fc02700b609dc0278311237e00040c783eb0b860704af689072a5e070c05d81550212047c119826928ea091c1568049041e018a02dc05b004e09dc188818f07d6170caf6952f0386047c13482ab055a028402381d908761024281840480b7003c013805b07c2464202dd5b1009e08cc09e805b0007009c027818f07d6170c0e180e3009e02c4013818f009e009caf68277062246fc00080310ac2049c001947d023d016e33b8133009f009c027913b00e1013e2e08027009e519403e806904d6020a027c02700d201f42098429009e021c042848d00ca00a423b805f00b6008404181732a161bfc2e586270d364a4417e4083804e46fc0418000810f009c21491bf000216cc041d13f20350196013803700fa01a423b805b009e023c21480650b5216cc283848f09161d2c04181170cc2108a032c037004e023c214841300fa01a423b805b010a1234032874b072637bc0b94085804e11dc962913d203501960138477239a023c2468065009e1d7c214841300fa01a402d82950536021c8058085227a0e5c4d685011629021e013808f00ca013c3af842900fa01a4a59829b010e020a047c02700fa01a423b805b009e5194007874b0102170424c8083010a1d7c0c780a10536021e38b8295048e034a042c027237e000489f8ff48107009c8df8001227e4072040c105004d01f62e080270a7a01c40078069005211dc02f805b009e0084135875f010201f471782fd0d1e1a6c3a085e70106021414d82a305424f5a042c7150dbe35e41ab85d50b2e393a041c027237e000489f9028810314f4007804f00e21d7c034805b01021a3c34c87410dbe3a2c33087151b2a35fc3b78d988103009c23b805f004200a4027807d05f901c6013800f005211dc02f805b009e008433d85bf00e21a3c34c952f2a261ec203ec027031e17041e0407185fa0f5c37791ca80d3009c014805b009e11dc010818f0b820f04033ce832389019601385a901e1018e01880bd00cd017e0138057033e027202dc9a9004d013e013847704d2068405040458062154201dc22101bd00e6013824500b500de04080278186009a00cc463003100ae23082590bc6473c8dc865a804f03140498001009e)) (q (ReplayFast.packedGroup 5 0x132c09886ad07de04b2006c0950e66001e07f85b7002a000e00780328003014c0048001003a00ac22d800f0136001c04a85bb000600345998b3f0ed21dbc59e8b3b0c92191403f400d80520c7419284568007002c00e85bb01360234209808f001e00ac82580191f2a00340188061000605f402495ab01b9000600b8009011a104c04a865f00022abc016c7e30fbe293c3ea801d00590026029801d001200043d5400980a617040078009005e055401890410033014c00e85c1166600ac22e800f0136001c59f8019014a025c2ba857916622c4427b803b009a13a431d84a9014d00c6014832321f900be0298017084a1174052865f003a4b443f187df149e1f54120802c8013014c00492d10fbe1f54018400980a6109422e80a5003a17040178049001201142e884af0a8e308c599864900520c5c965402f88ba029432f8053002e294c023402d851a202412e8049008d00a6006802c804f00d40294001848200bc124802900e2005c015804f004e015401f80010095014602a808a804f00ac02780888003009c47a8000805b01740284001805a0002013c02700010156217800080a70284000403f807e0002027c04f000101360648016804b11040124045a382005a021c241002500de01b832c8083479c00b40398132021201ad43f002d00c68818016805b013c03b4027809e01e2011c0d915290086002810e8017002c002401d842a005a00dc1270102396200bc01700ce006c010806f00f6009c22e85c1024a02a4018802d00f6170409280310056026c04885970a3a003c22e8007002600d497184af0046007402c4023824a05e4036802301ce2c1c1be83a8803b01ec015801d0025009e010807b0b820494018802700dd00c602095cc804f021c013802d82be0162013c013006a44ba010c07b0017025404f800b2a010076049815d0071006e0078068802f005c037801b012201ec04d8013083200ac04a808f00c200b4049801d0072016a00ec0610fca004a00dc01700f600ac3b1801300de0074047802100b2018400d80390125007603d809500dd005eadb801380ca020403d4011a87e04ca002c011000a004c02180268027007402a8012800b4e74099806b273a01540008031001e01143b180170cbe01cc11995b1000a09440a4804d00a61f8a022c0110086003c03a806b005e0134022806280eb01f400b406380aa00048f38082808b1884022404d80d6015400091e700e9011602a8001001e1c540268063003a14742cb95b100e60014022404d80aa0004018800f013a29a2021d39d01d100461fa81a90022049403583f50352003c42880550002106401a8043009a) (q (ReplayFast.packedGroup 4 0x14c00080030021000600180010102000c0139024800300040d44003800e000c2d985b500f9000e00181270002006a001c003000200140aa84630006014404684130086004c003865f005a3002002c00f08c6000c0288005010200340058f7300620062007c46300060144007852f00c200c400e8af6800b0004001c003002a03a4002807b0466092c0018053000e01f40de821e802b001c264821f00f90016007852b0a5a001c0ed80250b0d000e007855b0ab2552400780050a5e08cc00180fd00be0332007c053000e076c0128463014e01ec007824b133a08ca007c00703b6009423180a7002a1324257800f218a055401e80e8801f001c0ed802508c6029c00a84c901d2001c0ed802508c6029c00a84af001e15b40aa803c801f001c0ed802508c6029c0078015001a1cfc32488d90aca08cc5a68b4f16b22be42ba81630041005600a8006801f118c00381db004a029c007801585ba01f2007c00d097a13a402b82f505f2040c01c400d800e076c23180a30a52168c0118024800f0254003800d0e7e118c00a800f003e420c1cc85bd0a0a14b43db80370ec100561f1800d801a0254001400d8b6e02548f0807b0466092c00a800d005203fc3d881310ba2118c0c291ef0ace0554257900101d100a600a84630ca651ac3128623097a) (ReplayFast.packedGroup 0 0xa60004021804080030004004805323ea01ea000c053002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32072 : (runProg 6 (evenMask 217) (s32072,get4 s32072 0) p32072).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1049 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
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
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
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
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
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
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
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
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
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
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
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
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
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
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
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
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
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
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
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
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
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
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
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
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 54] [58] 0 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6287 := (m.poolC false [12, 54] [58] 0 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6683 := (m.poolC false [46, 54] [58] 0 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6709 := (m.poolC false [54, 63] [24] 0 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6711 := (m.poolC false [54, 63] [58] 0 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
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
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h21 h35 h38 h52 h55 h72 h80 h82 h85 h99 h108 h119
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u70 := (R u6 Z247 6)
  have u16 := (R u80 Z777 80)
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have u33 := (R u37 (R u35 (R u1 Z1672 1) 35) 37)
  have good : Claims4 f s32072 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3439,Z7720,(R u1 Z3 1)⟩,⟨(R u91 Z971 91),Z4448,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R Z1737 u33 33) u38 38),Z5115,(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,⟨(R u52 Z2653 52),Z6250,(R u52 Z2653 52),(R u52 Z2653 52)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3718,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1208,Z4602,Z1208,Z1208⟩,⟨(R (R Z2033 u8 8) u38 38),Z5411,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R (R Z2908 u116 116) u119 119),(R (R Z6702 u55 55) u119 119),(R (R Z2908 u116 116) u119 119),(R (R Z2908 u116 116) u119 119)⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z4020 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1395 27),(R (R Z4759 u8 8) u72 72),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2263 108),Z5602,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z3137 121),Z7041,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R Z722 u70 70),Z4212,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨Z1541,(R (R Z4846 u8 8) u72 72),Z1541,Z1541⟩,⟨Z2417,Z5849,Z2417,Z2417⟩,⟨Z3279,(R (R Z7270 u55 55) u119 119),Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3525,(R (R Z7761 u55 55) u119 119),(R u65 Z28 65)⟩,⟨(R u82 Z1026 82),Z4486,(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨(R u52 Z1830 52),Z5174,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6450,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R Z350 u72 72),Z3813,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1242,Z4640,Z1242,Z1242⟩,⟨(R u57 Z2076 57),Z5461,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u121 Z2939 121),Z6748,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u80 Z602 80),Z4056,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R u91 Z1427 91),(R (R Z4781 u8 8) u72 72),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u37 Z2285 37),Z5662,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3186,Z7118,Z3186,Z3186⟩⟩,⟨⟨Z764,Z4272,Z764,Z764⟩,⟨(R u27 Z1565 27),(R (R Z4867 u8 8) u72 72),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R (R Z2461 u16 16) u44 44),Z5960,(R (R Z2461 u16 16) u44 44),(R (R Z2461 u16 16) u44 44)⟩,⟨Z3302,Z7343,Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3596,(R (R Z7835 u55 55) u119 119),(R u65 Z65 65)⟩,⟨(R u21 (R u6 Z1098 6) 21),Z4532,(R u21 (R u6 Z1098 6) 21),(R u21 (R u6 Z1098 6) 21)⟩,⟨(R u101 Z1892 101),Z5317,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2786,Z6512,Z2786,Z2786⟩⟩,⟨⟨Z466,Z3866,Z466,Z466⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4672,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2147 108),Z5507,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u57 Z2956 57),(R (R Z6777 u55 55) u119 119),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z642 u5 5),Z4106,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1500,(R (R Z4799 u8 8) u72 72),Z1500,Z1500⟩,⟨Z2333,Z5741,Z2333,Z2333⟩,⟨Z3205,Z7164,Z3205,Z3205⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z4340,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨Z1608,(R (R Z4891 u8 8) u72 72),Z1608,Z1608⟩,⟨(R u108 (R u80 Z2479 80) 108),(R (R Z6021 u55 55) u119 119),(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,⟨Z3321,Z7383,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3644,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u21 Z1151 21),Z4564,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u101 Z1937 101),Z5376,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u52 Z2870 52),Z6608,(R u52 Z2870 52),(R u52 Z2870 52)⟩⟩,⟨⟨Z504,(R (R Z3982 u8 8) u72 72),Z504,Z504⟩,⟨(R u27 Z1377 27),Z4714,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u35 Z2188 35),Z5567,(R u35 Z2188 35),(R u35 Z2188 35)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6845,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z681,Z4156,Z681,Z681⟩,⟨Z1516,(R (R Z4821 u8 8) u72 72),Z1516,Z1516⟩,⟨Z2369,Z5771,Z2369,Z2369⟩,⟨(R Z3263 u119 119),Z7232,(R Z3263 u119 119),(R Z3263 u119 119)⟩⟩,⟨⟨(R u82 Z926 82),Z4408,(R u82 Z926 82),(R u82 Z926 82)⟩,⟨Z1647,Z5052,Z1647,Z1647⟩,⟨(R u82 Z2585 82),Z6194,(R u82 Z2585 82),(R u82 Z2585 82)⟩,⟨Z3376,Z7662,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3446,(R (R Z7730 u55 55) u119 119),(R u1 Z10 1)⟩,⟨(R u91 Z980 91),Z4460,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1763,Z5135,Z1763,Z1763⟩,⟨(R u52 Z2657 52),Z6262,(R u52 Z2657 52),(R u52 Z2657 52)⟩⟩,⟨⟨(R (R (R u6 (R Z270 u5 5) 6) u8 8) u38 38),Z3742,(R (R (R u6 (R Z270 u5 5) 6) u8 8) u38 38),(R (R (R u6 (R Z270 u5 5) 6) u8 8) u38 38)⟩,⟨Z1216,Z4610,Z1216,Z1216⟩,⟨Z2042,Z5426,Z2042,Z2042⟩,⟨(R u57 Z2917 57),(R (R Z6711 u55 55) u119 119),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z565,(R (R Z4028 u8 8) u72 72),Z565,Z565⟩,⟨(R u27 Z1399 27),(R (R Z4764 u8 8) u72 72),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2267 108),Z5610,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 Z3144 121),(R (R Z7051 u55 55) u119 119),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R Z747 u16 16),Z4228,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1546,(R (R Z4852 u8 8) u72 72),Z1546,Z1546⟩,⟨Z2430,Z5853,Z2430,Z2430⟩,⟨Z3283,(R (R Z7281 u55 55) u119 119),Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3564,(R (R Z7768 u55 55) u119 119),(R u65 Z32 65)⟩,⟨(R Z1040 u116 116),Z4506,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u108 Z1855 108),Z5180,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2753,Z6470,Z2753,Z2753⟩⟩,⟨⟨(R u1 Z417 1),Z3830,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R Z1250 u72 72),Z4648,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u121 Z2102 121),Z5468,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2943 121),Z6756,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u108 Z606 108),Z4072,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1447,(R (R Z4785 u8 8) u72 72),Z1447,Z1447⟩,⟨(R u101 Z2304 101),Z5677,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3193,Z7129,Z3193,Z3193⟩⟩,⟨⟨(R u80 Z804 80),Z4286,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u27 Z1572 27),(R (R Z4876 u8 8) u72 72),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u108 Z2466 108),Z5966,(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3306,(R (R Z7351 u55 55) u119 119),Z3306,Z3306⟩⟩⟩,⟨⟨⟨Z88,Z3614,(R (R Z7846 u55 55) u119 119),Z88⟩,⟨(R u21 (R u6 Z1105 6) 21),Z4540,(R u21 (R u6 Z1105 6) 21),(R u21 (R u6 Z1105 6) 21)⟩,⟨(R u101 Z1896 101),Z5342,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2794,Z6538,Z2794,Z2794⟩⟩,⟨⟨Z475,Z3875,Z475,Z475⟩,⟨Z1330,Z4686,Z1330,Z1330⟩,⟨(R u108 Z2154 108),Z5516,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u121 Z2976 121),Z6823,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z660,Z4116,Z660,Z660⟩,⟨Z1504,(R (R Z4803 u8 8) u72 72),Z1504,Z1504⟩,⟨Z2345,Z5748,Z2345,Z2345⟩,⟨Z3209,Z7171,Z3209,Z3209⟩⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z4352,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1628,(R (R Z4895 u8 8) u72 72),Z1628,Z1628⟩,⟨(R u121 Z2516 121),Z6028,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3331,Z7389,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3663,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1182,Z4574,Z1182,Z1182⟩,⟨(R u37 (R u35 Z1959 35) 37),Z5381,(R u37 (R u35 Z1959 35) 37),(R u37 (R u35 Z1959 35) 37)⟩,⟨Z2874,(R (R Z6622 u55 55) u119 119),Z2874,Z2874⟩⟩,⟨⟨Z509,(R (R Z3990 u8 8) u72 72),Z509,Z509⟩,⟨(R u91 Z1381 91),Z4724,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2222 u99 99),Z5576,(R Z2222 u99 99),(R Z2222 u99 99)⟩,⟨(R Z3075 u44 44),Z6860,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R u6 Z691 6),Z4174,(R u6 Z691 6),(R u6 Z691 6)⟩,⟨Z1520,(R (R Z4826 u8 8) u72 72),Z1520,Z1520⟩,⟨Z2377,Z5775,Z2377,Z2377⟩,⟨Z3267,Z7242,Z3267,Z3267⟩⟩,⟨⟨(R u82 Z931 82),Z4418,(R u82 Z931 82),(R u82 Z931 82)⟩,⟨(R u80 Z1651 80),Z5078,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2594,Z6210,Z2594,Z2594⟩,⟨Z3384,Z7675,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3462,Z7745,(R u65 Z20 65)⟩,⟨Z995,Z4468,Z995,Z995⟩,⟨(R u35 (R Z1788 u33 33) 35),Z5152,(R u35 (R Z1788 u33 33) 35),(R u35 (R Z1788 u33 33) 35)⟩,⟨(R u52 Z2661 52),Z6276,(R u52 Z2661 52),(R u52 Z2661 52)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3756,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R Z1226 u8 8),Z4618,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2058,Z5436,Z2058,Z2058⟩,⟨(R u121 Z2931 121),Z6737,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R (R Z4036 u8 8) u72 72),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u27 Z1403 27),(R (R Z4768 u8 8) u72 72),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2271 108),Z5636,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3158,Z7060,Z3158,Z3158⟩⟩,⟨⟨(R u80 Z753 80),Z4244,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1550,(R (R Z4858 u8 8) u72 72),Z1550,Z1550⟩,⟨Z2434,Z5863,Z2434,Z2434⟩,⟨Z3292,(R (R Z7290 u55 55) u119 119),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3572,Z7807,(R u6 (R u1 Z36 1) 6)⟩,⟨(R u21 Z1049 21),Z4516,(R u21 Z1049 21),(R u21 Z1049 21)⟩,⟨(R (R Z1867 u99 99) u116 116),Z5188,(R (R Z1867 u99 99) u116 116),(R (R Z1867 u99 99) u116 116)⟩,⟨Z2771,(R (R Z6486 u55 55) u119 119),Z2771,Z2771⟩⟩,⟨⟨(R u65 Z441 65),Z3841,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1254,Z4656,Z1254,Z1254⟩,⟨Z2126,Z5493,Z2126,Z2126⟩,⟨(R u57 Z2947 57),(R (R Z6762 u55 55) u119 119),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u108 (R u80 Z610 80) 108),Z4084,(R u108 (R u80 Z610 80) 108),(R u108 (R u80 Z610 80) 108)⟩,⟨Z1470,(R (R Z4791 u8 8) u72 72),Z1470,Z1470⟩,⟨(R u101 Z2313 101),Z5710,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3197,Z7136,Z3197,Z3197⟩⟩,⟨⟨(R u80 Z810 80),Z4300,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R u91 Z1586 91),(R (R Z4882 u8 8) u72 72),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u80 Z2471 80),Z5988,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3311,Z7359,Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3620,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u6 Z1115 6),Z4548,(R u6 Z1115 6),(R u6 Z1115 6)⟩,⟨(R u101 Z1901 101),Z5363,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2799,Z6558,Z2799,Z2799⟩⟩,⟨⟨Z483,Z3881,Z483,Z483⟩,⟨(R u82 Z1350 82),Z4696,(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨(R u108 Z2158 108),Z5537,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u121 Z2980 121),Z6829,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z669,Z4130,Z669,Z669⟩,⟨Z1508,(R (R Z4807 u8 8) u72 72),Z1508,Z1508⟩,⟨(R Z2353 u38 38),Z5752,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3234,Z7180,Z3234,Z3234⟩⟩,⟨⟨(R u82 Z913 82),Z4362,(R u82 Z913 82),(R u82 Z913 82)⟩,⟨(R Z1632 u16 16),(R (R Z4901 u8 8) u72 72),(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨Z2541,Z6138,Z2541,Z2541⟩,⟨Z3351,Z7640,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z181,Z3689,Z181,Z181⟩,⟨(R (R Z1198 u85 85) u119 119),Z4584,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R u37 (R u35 Z1971 35) 37),Z5399,(R u37 (R u35 Z1971 35) 37),(R u37 (R u35 Z1971 35) 37)⟩,⟨(R u52 Z2878 52),(R (R Z6665 u55 55) u119 119),(R u52 Z2878 52),(R u52 Z2878 52)⟩⟩,⟨⟨(R u27 Z518 27),(R (R Z4000 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1385 91),Z4732,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2253 108),Z5587,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R Z3100 u116 116),Z6871,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u80 Z701 80),Z4184,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨Z1530,(R (R Z4834 u8 8) u72 72),Z1530,Z1530⟩,⟨Z2381,Z5782,Z2381,Z2381⟩,⟨Z3271,Z7251,Z3271,Z3271⟩⟩,⟨⟨(R u82 Z935 82),Z4430,(R u82 Z935 82),(R u82 Z935 82)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5085,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R (R Z2644 u99 99) u116 116),Z6224,(R (R Z2644 u99 99) u116 116),(R (R Z2644 u99 99) u116 116)⟩,⟨Z3401,(R (R Z7685 u55 55) u119 119),Z3401,Z3401⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3514,Z7756,(R u65 Z24 65)⟩,⟨(R Z1010 u18 18),Z4476,(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨(R u35 Z1822 35),Z5161,(R u35 Z1822 35),(R u35 Z1822 35)⟩,⟨(R u52 Z2665 52),(R (R Z6286 u55 55) u119 119),(R u52 Z2665 52),(R u52 Z2665 52)⟩⟩,⟨⟨(R Z326 u5 5),Z3763,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1234,Z4628,Z1234,Z1234⟩,⟨(R Z2062 u72 72),Z5450,(R Z2062 u72 72),(R Z2062 u72 72)⟩,⟨(R u121 Z2935 121),Z6743,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u80 Z592 80),(R (R Z4044 u8 8) u72 72),(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R u91 Z1423 91),(R (R Z4776 u8 8) u72 72),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2275 108),Z5655,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3174,Z7110,Z3174,Z3174⟩⟩,⟨⟨(R u80 Z758 80),Z4256,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u27 Z1554 27),(R (R Z4863 u8 8) u72 72),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2443,Z5871,Z2443,Z2443⟩,⟨Z3297,Z7335,Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3589,(R (R Z7815 u55 55) u119 119),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4524,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),Z5282,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38)⟩,⟨(R Z2779 u38 38),Z6493,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z455,Z3860,Z455,Z455⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4664,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2138 u44 44),Z5503,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u57 Z2951 57),Z6771,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z622,Z4096,Z622,Z622⟩,⟨(R Z1495 u85 85),(R (R Z4795 u8 8) u72 72),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u101 Z2322 101),Z5734,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3201,(R (R Z7150 u55 55) u119 119),Z3201,Z3201⟩⟩,⟨⟨(R u80 Z822 80),Z4310,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨(R u91 Z1596 91),(R (R Z4887 u8 8) u72 72),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2475,Z6000,Z2475,Z2475⟩,⟨Z3315,Z7372,Z3315,Z3315⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3637,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u82 Z1139 82),Z4556,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨(R u101 Z1932 101),Z5370,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨Z2803,(R (R Z6564 u55 55) u119 119),Z2803,Z2803⟩⟩,⟨⟨Z497,(R (R Z3974 u8 8) u72 72),Z497,Z497⟩,⟨Z1356,Z4706,Z1356,Z1356⟩,⟨Z2162,Z5548,Z2162,Z2162⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6838,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z677,Z4144,Z677,Z677⟩,⟨Z1512,(R (R Z4812 u8 8) u72 72),Z1512,Z1512⟩,⟨Z2362,Z5759,Z2362,Z2362⟩,⟨(R Z3258 u119 119),(R (R Z7186 u55 55) u119 119),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨(R u82 Z922 82),Z4388,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨(R u80 Z1642 80),Z4962,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2573,(R (R Z6161 u55 55) u119 119),Z2573,Z2573⟩,⟨Z3359,Z7649,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3696,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1202,Z4592,Z1202,Z1202⟩,⟨(R u101 Z1999 101),Z5404,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2901,(R (R Z6682 u55 55) u119 119),Z2901,Z2901⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z4010 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1390 91),(R (R Z4753 u8 8) u72 72),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2258 108),Z5594,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u57 Z3112 57),(R (R Z6876 u55 55) u119 119),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u80 Z709 80),Z4200,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1537,(R (R Z4841 u8 8) u72 72),Z1537,Z1537⟩,⟨Z2392,Z5841,Z2392,Z2392⟩,⟨Z3275,Z7256,Z3275,Z3275⟩⟩,⟨⟨(R u27 Z954 27),Z4440,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R Z1733 u33 33) u38 38),Z5092,(R (R Z1733 u33 33) u38 38),(R (R Z1733 u33 33) u38 38)⟩,⟨(R u52 Z2649 52),(R (R Z6228 u55 55) u119 119),(R u52 Z2649 52),(R u52 Z2649 52)⟩,⟨Z3432,Z7694,Z3432,Z3432⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3441,(R (R Z7721 u55 55) u119 119),(R u1 Z5 1)⟩,⟨(R u91 Z973 91),Z4450,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1760,Z5116,Z1760,Z1760⟩,⟨(R u52 Z2654 52),Z6252,(R u52 Z2654 52),(R u52 Z2654 52)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3719,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1210,Z4604,Z1210,Z1210⟩,⟨(R (R Z2034 u8 8) u38 38),Z5412,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨(R (R Z2910 u116 116) u119 119),(R (R Z6704 u55 55) u119 119),(R (R Z2910 u116 116) u119 119),(R (R Z2910 u116 116) u119 119)⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z4022 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1396 27),(R (R Z4760 u8 8) u72 72),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2264 108),Z5603,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z3138 121),Z7043,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z724,Z4214,Z724,Z724⟩,⟨Z1542,(R (R Z4847 u8 8) u72 72),Z1542,Z1542⟩,⟨Z2418,Z5850,Z2418,Z2418⟩,⟨Z3280,Z7271,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3546,Z7762,(R u65 Z29 65)⟩,⟨(R u82 Z1027 82),Z4500,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨Z1831,Z5177,Z1831,Z1831⟩,⟨(R u101 Z2732 101),Z6454,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z352,Z3816,Z352,Z352⟩,⟨Z1245,Z4642,Z1245,Z1245⟩,⟨(R u121 Z2093 121),Z5462,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2940 121),Z6752,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u80 Z603 80),Z4064,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨(R u91 Z1428 91),(R (R Z4782 u8 8) u72 72),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u37 Z2291 37),Z5670,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3187,Z7122,Z3187,Z3187⟩⟩,⟨⟨Z765,Z4276,Z765,Z765⟩,⟨(R u27 Z1566 27),(R (R Z4869 u8 8) u72 72),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u108 Z2462 108),Z5962,(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3303,Z7347,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3598,Z7836,(R u82 (R u65 Z69 65) 82)⟩,⟨(R u21 Z1099 21),Z4534,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u101 Z1893 101),Z5322,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2788,Z6523,Z2788,Z2788⟩⟩,⟨⟨Z471,Z3868,Z471,Z471⟩,⟨Z1307,Z4676,Z1307,Z1307⟩,⟨Z2148,Z5508,Z2148,Z2148⟩,⟨(R u121 Z2973 121),Z6818,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z643 u5 5),Z4108,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1501,(R (R Z4800 u8 8) u72 72),Z1501,Z1501⟩,⟨Z2339,Z5743,Z2339,Z2339⟩,⟨Z3206,(R (R Z7165 u55 55) u119 119),Z3206,Z3206⟩⟩,⟨⟨(R u80 (R Z828 u72 72) 80),Z4342,(R u80 (R Z828 u72 72) 80),(R u80 (R Z828 u72 72) 80)⟩,⟨Z1617,(R (R Z4892 u8 8) u72 72),Z1617,Z1617⟩,⟨(R u108 (R u80 Z2480 80) 108),(R (R Z6022 u55 55) u119 119),(R u108 (R u80 Z2480 80) 108),(R u108 (R u80 Z2480 80) 108)⟩,⟨Z3322,Z7385,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3645,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1154,Z4568,Z1154,Z1154⟩,⟨(R u101 Z1939 101),Z5377,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u52 Z2871 52),Z6618,(R u52 Z2871 52),(R u52 Z2871 52)⟩⟩,⟨⟨Z506,(R (R Z3984 u8 8) u72 72),Z506,Z506⟩,⟨(R u91 Z1378 91),Z4716,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2193 u44 44),Z5572,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z6846 u55 55) u119 119),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u6 Z688 6),Z4160,(R u6 Z688 6),(R u6 Z688 6)⟩,⟨Z1517,(R (R Z4822 u8 8) u72 72),Z1517,Z1517⟩,⟨Z2371,Z5772,Z2371,Z2371⟩,⟨Z3264,Z7235,Z3264,Z3264⟩⟩,⟨⟨(R u82 Z927 82),Z4412,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨(R u80 Z1648 80),Z5065,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u82 Z2586 82),Z6196,(R u82 Z2586 82),(R u82 Z2586 82)⟩,⟨Z3378,Z7664,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3447,(R (R Z7732 u55 55) u119 119),(R u1 Z15 1)⟩,⟨(R u91 Z982 91),Z4462,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u35 Z1773 35),Z5144,(R u35 Z1773 35),(R u35 Z1773 35)⟩,⟨(R u52 Z2658 52),Z6264,(R u52 Z2658 52),(R u52 Z2658 52)⟩⟩,⟨⟨(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38),Z3743,(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38),(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38)⟩,⟨Z1219,Z4612,Z1219,Z1219⟩,⟨Z2048,Z5428,Z2048,Z2048⟩,⟨(R u57 Z2924 57),(R (R Z6712 u55 55) u119 119),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z567,(R (R Z4030 u8 8) u72 72),Z567,Z567⟩,⟨(R u27 Z1400 27),(R (R Z4765 u8 8) u72 72),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2268 108),Z5612,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 Z3149 121),Z7056,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R Z749 u16 16),Z4234,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1547,(R (R Z4855 u8 8) u72 72),Z1547,Z1547⟩,⟨Z2431,Z5854,Z2431,Z2431⟩,⟨Z3284,Z7282,Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3568,Z7803,(R u65 Z33 65)⟩,⟨(R u21 Z1043 21),Z4510,(R u21 Z1043 21),(R u21 Z1043 21)⟩,⟨Z1857,Z5183,Z1857,Z1857⟩,⟨Z2758,Z6474,Z2758,Z2758⟩⟩,⟨⟨Z429,Z3833,Z429,Z429⟩,⟨(R Z1251 u72 72),Z4650,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u121 Z2106 121),Z5469,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2944 121),Z6758,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u108 Z607 108),Z4076,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u21 Z1455 21),(R (R Z4787 u8 8) u72 72),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u101 Z2307 101),Z5685,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3194,Z7131,Z3194,Z3194⟩⟩,⟨⟨(R u80 Z806 80),Z4288,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u91 Z1580 91),(R (R Z4879 u8 8) u72 72),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u108 Z2467 108),Z5968,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3307,Z7354,Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3615,(R (R Z7848 u55 55) u119 119),(R u1 Z89 1)⟩,⟨(R u6 Z1109 6),Z4542,(R u6 Z1109 6),(R u6 Z1109 6)⟩,⟨(R u101 Z1897 101),Z5347,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2796,Z6540,Z2796,Z2796⟩⟩,⟨⟨Z478,Z3876,Z478,Z478⟩,⟨(R Z1331 u18 18),Z4688,(R Z1331 u18 18),(R Z1331 u18 18)⟩,⟨(R u108 Z2155 108),Z5532,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2977 121),Z6824,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z665,Z4118,Z665,Z665⟩,⟨Z1505,(R (R Z4804 u8 8) u72 72),Z1505,Z1505⟩,⟨Z2348,Z5749,Z2348,Z2348⟩,⟨Z3210,(R (R Z7172 u55 55) u119 119),Z3210,Z3210⟩⟩,⟨⟨(R u82 (R u65 Z866 65) 82),Z4356,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨(R Z1629 u16 16),(R (R Z4898 u8 8) u72 72),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u121 Z2519 121),Z6106,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3337,(R (R Z7390 u55 55) u119 119),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3666,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R Z1195 u85 85),Z4576,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u37 Z1960 37),Z5392,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2875,(R (R Z6623 u55 55) u119 119),Z2875,Z2875⟩⟩,⟨⟨Z510,(R (R Z3992 u8 8) u72 72),Z510,Z510⟩,⟨(R u91 Z1382 91),Z4726,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2250 108),Z5578,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u108 Z3090 108),(R (R Z6861 u55 55) u119 119),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R Z694 u16 16),Z4176,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1525,(R (R Z4827 u8 8) u72 72),Z1525,Z1525⟩,⟨Z2378,Z5776,Z2378,Z2378⟩,⟨Z3268,Z7245,Z3268,Z3268⟩⟩,⟨⟨(R u82 Z932 82),Z4424,(R u82 Z932 82),(R u82 Z932 82)⟩,⟨(R u80 Z1652 80),Z5082,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u52 (R u35 Z2604 35) 52),Z6212,(R u52 (R u35 Z2604 35) 52),(R u52 (R u35 Z2604 35) 52)⟩,⟨Z3385,(R (R Z7676 u55 55) u119 119),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3463,(R (R Z7746 u55 55) u119 119),(R u65 Z21 65)⟩,⟨(R u52 Z999 52),Z4470,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨Z1818,Z5153,Z1818,Z1818⟩,⟨(R u52 Z2662 52),Z6282,(R u52 Z2662 52),(R u52 Z2662 52)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3758,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R Z1227 u8 8),Z4620,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R Z2059 u72 72),Z5439,(R Z2059 u72 72),(R Z2059 u72 72)⟩,⟨(R u121 Z2932 121),Z6738,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z4038 u8 8) u72 72),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u27 Z1404 27),(R (R Z4769 u8 8) u72 72),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2272 108),Z5643,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3160,Z7065,Z3160,Z3160⟩⟩,⟨⟨(R u80 Z754 80),Z4246,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨Z1551,(R (R Z4860 u8 8) u72 72),Z1551,Z1551⟩,⟨Z2435,Z5865,Z2435,Z2435⟩,⟨Z3293,Z7291,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3574,Z7809,(R u1 Z37 1)⟩,⟨(R u21 Z1051 21),Z4518,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u37 Z1879 37),Z5189,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2776 u38 38),(R (R Z6487 u55 55) u119 119),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u65 Z443 65),Z3854,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4658,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2134,Z5495,Z2134,Z2134⟩,⟨(R u57 Z2948 57),Z6767,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u108 Z611 108),Z4088,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1476,(R (R Z4792 u8 8) u72 72),Z1476,Z1476⟩,⟨(R u101 Z2316 101),Z5712,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3198,Z7146,Z3198,Z3198⟩⟩,⟨⟨(R u80 Z813 80),Z4304,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u91 Z1590 91),(R (R Z4883 u8 8) u72 72),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u108 Z2472 108),Z5990,(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3312,(R (R Z7360 u55 55) u119 119),Z3312,Z3312⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3632,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u82 Z1132 82),Z4550,(R u82 Z1132 82),(R u82 Z1132 82)⟩,⟨(R u101 Z1902 101),Z5366,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2800,(R (R Z6561 u55 55) u119 119),Z2800,Z2800⟩⟩,⟨⟨Z484,Z3883,Z484,Z484⟩,⟨(R u82 Z1351 82),Z4700,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R u108 Z2159 108),Z5544,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u121 Z2981 121),Z6833,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z670,Z4132,Z670,Z670⟩,⟨Z1509,(R (R Z4809 u8 8) u72 72),Z1509,Z1509⟩,⟨(R Z2354 u38 38),Z5754,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3240,Z7182,Z3240,Z3240⟩⟩,⟨⟨(R u82 Z914 82),Z4364,(R u82 Z914 82),(R u82 Z914 82)⟩,⟨(R u80 Z1635 80),(R (R Z4902 u8 8) u72 72),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u52 Z2544 52),Z6140,(R u52 Z2544 52),(R u52 Z2544 52)⟩,⟨Z3352,(R (R Z7641 u55 55) u119 119),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z187,Z3690,Z187,Z187⟩,⟨(R Z1199 u119 119),Z4586,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u37 Z1973 37),Z5401,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2879,(R (R Z6666 u55 55) u119 119),Z2879,Z2879⟩⟩,⟨⟨(R u27 Z522 27),(R (R Z4004 u8 8) u72 72),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1387 91),(R (R Z4747 u8 8) u72 72),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2254 108),Z5588,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨Z3105,(R (R Z6872 u55 55) u119 119),Z3105,Z3105⟩⟩,⟨⟨Z703,Z4186,Z703,Z703⟩,⟨Z1533,(R (R Z4836 u8 8) u72 72),Z1533,Z1533⟩,⟨Z2382,Z5783,Z2382,Z2382⟩,⟨Z3272,Z7252,Z3272,Z3272⟩⟩,⟨⟨Z936,Z4432,Z936,Z936⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5089,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R (R (R Z2645 u99 99) u116 116) u119 119),(R (R Z6225 u55 55) u119 119),(R (R (R Z2645 u99 99) u116 116) u119 119),(R (R (R Z2645 u99 99) u116 116) u119 119)⟩,⟨Z3403,(R (R Z7687 u55 55) u119 119),Z3403,Z3403⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3517,(R (R Z7757 u55 55) u119 119),(R u65 Z25 65)⟩,⟨(R u82 Z1016 82),Z4478,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R u52 (R u35 Z1824 35) 52),Z5165,(R u52 (R u35 Z1824 35) 52),(R u52 (R u35 Z1824 35) 52)⟩,⟨(R u52 Z2666 52),(R (R Z6287 u55 55) u119 119),(R u52 Z2666 52),(R u52 Z2666 52)⟩⟩,⟨⟨(R Z347 u72 72),Z3764,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1236,Z4630,Z1236,Z1236⟩,⟨(R Z2063 u72 72),Z5452,(R Z2063 u72 72),(R Z2063 u72 72)⟩,⟨(R u121 Z2936 121),Z6745,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z593,(R (R Z4046 u8 8) u72 72),Z593,Z593⟩,⟨(R u91 Z1424 91),(R (R Z4777 u8 8) u72 72),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2276,Z5656,Z2276,Z2276⟩,⟨Z3178,Z7112,Z3178,Z3178⟩⟩,⟨⟨(R u80 Z759 80),Z4262,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u27 Z1558 27),(R (R Z4864 u8 8) u72 72),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2449,Z5872,Z2449,Z2449⟩,⟨Z3299,Z7337,Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3591,Z7816,(R u1 Z44 1)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4526,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u101 Z1889 101),Z5314,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2780,Z6494,Z2780,Z2780⟩⟩,⟨⟨Z459,Z3861,Z459,Z459⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4666,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2140 u44 44),Z5504,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u57 Z2952 57),Z6773,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z628,Z4100,Z628,Z628⟩,⟨Z1496,(R (R Z4796 u8 8) u72 72),Z1496,Z1496⟩,⟨Z2325,Z5735,Z2325,Z2325⟩,⟨Z3202,Z7151,Z3202,Z3202⟩⟩,⟨⟨(R u80 (R Z824 u72 72) 80),Z4324,(R u80 (R Z824 u72 72) 80),(R u80 (R Z824 u72 72) 80)⟩,⟨(R u91 Z1597 91),(R (R Z4888 u8 8) u72 72),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u80 Z2476 80),Z6006,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3316,Z7374,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3639,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨(R (R Z1145 u70 70) u85 85),Z4558,(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨(R u101 Z1933 101),Z5372,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨Z2804,Z6568,Z2804,Z2804⟩⟩,⟨⟨Z498,(R (R Z3976 u8 8) u72 72),Z498,Z498⟩,⟨(R u27 Z1363 27),Z4708,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2163,Z5549,Z2163,Z2163⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6840,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z678,Z4148,Z678,Z678⟩,⟨Z1513,(R (R Z4815 u8 8) u72 72),Z1513,Z1513⟩,⟨Z2365,Z5767,Z2365,Z2365⟩,⟨(R Z3259 u119 119),Z7187,(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨(R u82 Z923 82),Z4390,(R u82 Z923 82),(R u82 Z923 82)⟩,⟨Z1643,Z4981,Z1643,Z1643⟩,⟨(R u82 Z2574 82),(R (R Z6162 u55 55) u119 119),(R u82 Z2574 82),(R u82 Z2574 82)⟩,⟨Z3372,(R (R Z7650 u55 55) u119 119),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z191,Z3708,Z191,Z191⟩,⟨Z1203,Z4594,Z1203,Z1203⟩,⟨(R (R Z2009 u99 99) u119 119),Z5405,(R (R Z2009 u99 99) u119 119),(R (R Z2009 u99 99) u119 119)⟩,⟨Z2905,(R (R Z6683 u55 55) u119 119),Z2905,Z2905⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z4012 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1391 91),(R (R Z4756 u8 8) u72 72),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2260 108),Z5596,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u57 Z3118 57),Z6877,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u80 Z710 80),Z4202,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨Z1538,(R (R Z4842 u8 8) u72 72),Z1538,Z1538⟩,⟨Z2395,Z5843,Z2395,Z2395⟩,⟨Z3276,Z7266,Z3276,Z3276⟩⟩,⟨⟨(R u91 Z964 91),Z4442,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R (R Z1734 u33 33) u38 38),Z5095,(R (R Z1734 u33 33) u38 38),(R (R Z1734 u33 33) u38 38)⟩,⟨(R u52 Z2650 52),Z6230,(R u52 Z2650 52),(R u52 Z2650 52)⟩,⟨Z3433,(R (R Z7695 u55 55) u119 119),Z3433,Z3433⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3443,Z7724,(R u1 Z6 1)⟩,⟨(R u91 Z977 91),Z4456,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1761,Z5117,Z1761,Z1761⟩,⟨(R u52 Z2655 52),Z6254,(R u52 Z2655 52),(R u52 Z2655 52)⟩⟩,⟨⟨(R u6 Z264 6),Z3722,(R u6 Z264 6),(R u6 Z264 6)⟩,⟨Z1212,Z4606,Z1212,Z1212⟩,⟨(R (R Z2035 u8 8) u38 38),Z5414,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R Z2911 u116 116),(R (R Z6709 u55 55) u119 119),(R Z2911 u116 116),(R Z2911 u116 116)⟩⟩,⟨⟨(R u91 Z558 91),(R (R Z4024 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1397 27),(R (R Z4761 u8 8) u72 72),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2265 108),Z5604,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z3142 121),Z7045,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z738,Z4218,Z738,Z738⟩,⟨Z1543,(R (R Z4848 u8 8) u72 72),Z1543,Z1543⟩,⟨Z2427,Z5851,Z2427,Z2427⟩,⟨Z3281,Z7278,Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3550,(R (R Z7766 u55 55) u119 119),(R u65 Z30 65)⟩,⟨(R u82 Z1029 82),Z4502,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R u52 Z1834 52),Z5178,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u101 Z2734 101),Z6456,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z406,Z3817,Z406,Z406⟩,⟨(R Z1248 u72 72),Z4644,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u121 Z2096 121),Z5463,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2941 121),Z6753,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u108 (R u80 Z604 80) 108),Z4068,(R u108 (R u80 Z604 80) 108),(R u108 (R u80 Z604 80) 108)⟩,⟨(R u91 Z1429 91),(R (R Z4783 u8 8) u72 72),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u37 Z2294 37),Z5674,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z3188,Z7125,Z3188,Z3188⟩⟩,⟨⟨Z768,Z4278,Z768,Z768⟩,⟨(R u27 Z1570 27),(R (R Z4872 u8 8) u72 72),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2463,Z5963,Z2463,Z2463⟩,⟨Z3304,Z7348,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3602,(R (R Z7840 u55 55) u119 119),(R u65 Z70 65)⟩,⟨(R u21 (R u6 Z1103 6) 21),Z4536,(R u21 (R u6 Z1103 6) 21),(R u21 (R u6 Z1103 6) 21)⟩,⟨(R u101 Z1894 101),Z5323,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2790,(R (R Z6525 u55 55) u119 119),Z2790,Z2790⟩⟩,⟨⟨Z472,Z3873,Z472,Z472⟩,⟨Z1323,Z4680,Z1323,Z1323⟩,⟨Z2150,Z5511,Z2150,Z2150⟩,⟨(R u121 Z2974 121),Z6819,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z644 u5 5),Z4112,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1502,(R (R Z4801 u8 8) u72 72),Z1502,Z1502⟩,⟨Z2341,Z5745,Z2341,Z2341⟩,⟨Z3207,Z7166,Z3207,Z3207⟩⟩,⟨⟨(R u80 (R Z829 u72 72) 80),Z4344,(R u80 (R Z829 u72 72) 80),(R u80 (R Z829 u72 72) 80)⟩,⟨Z1621,(R (R Z4893 u8 8) u72 72),Z1621,Z1621⟩,⟨(R u80 Z2481 80),(R (R Z6024 u55 55) u119 119),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3326,(R (R Z7386 u55 55) u119 119),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3651,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u21 Z1162 21),Z4570,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R Z1957 u70 70),Z5378,(R Z1957 u70 70),(R Z1957 u70 70)⟩,⟨(R u52 Z2872 52),Z6620,(R u52 Z2872 52),(R u52 Z2872 52)⟩⟩,⟨⟨Z507,(R (R Z3986 u8 8) u72 72),Z507,Z507⟩,⟨(R u91 Z1379 91),Z4718,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2197 108),Z5574,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6847,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u6 Z689 6),Z4164,(R u6 Z689 6),(R u6 Z689 6)⟩,⟨Z1518,(R (R Z4823 u8 8) u72 72),Z1518,Z1518⟩,⟨Z2374,Z5773,Z2374,Z2374⟩,⟨Z3265,(R (R Z7236 u55 55) u119 119),Z3265,Z3265⟩⟩,⟨⟨(R u82 Z929 82),Z4414,(R u82 Z929 82),(R u82 Z929 82)⟩,⟨(R u80 Z1649 80),Z5066,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u82 Z2587 82),Z6202,(R u82 Z2587 82),(R u82 Z2587 82)⟩,⟨Z3380,(R (R Z7665 u55 55) u119 119),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3449,Z7742,(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z985,Z4464,Z985,Z985⟩,⟨(R u35 (R Z1786 u33 33) 35),Z5148,(R u35 (R Z1786 u33 33) 35),(R u35 (R Z1786 u33 33) 35)⟩,⟨(R u52 Z2659 52),Z6270,(R u52 Z2659 52),(R u52 Z2659 52)⟩⟩,⟨⟨(R (R u6 (R Z272 u5 5) 6) u38 38),Z3746,(R (R u6 (R Z272 u5 5) 6) u38 38),(R (R u6 (R Z272 u5 5) 6) u38 38)⟩,⟨(R Z1224 u8 8),Z4614,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2049,Z5431,Z2049,Z2049⟩,⟨(R u57 Z2929 57),Z6731,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z579,(R (R Z4032 u8 8) u72 72),Z579,Z579⟩,⟨(R u27 Z1401 27),(R (R Z4766 u8 8) u72 72),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2269 108),Z5613,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 Z3150 121),Z7057,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u80 Z751 80),Z4240,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨Z1548,(R (R Z4856 u8 8) u72 72),Z1548,Z1548⟩,⟨Z2432,Z5857,Z2432,Z2432⟩,⟨Z3288,Z7284,Z3288,Z3288⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3569,Z7805,(R u65 Z34 65)⟩,⟨(R u21 Z1044 21),Z4512,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u108 Z1859 108),Z5184,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2764,Z6484,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z434 65),Z3835,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1252 u72 72),Z4652,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2112,Z5490,Z2112,Z2112⟩,⟨(R u121 Z2945 121),Z6759,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u80 Z608 80),Z4078,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R u21 Z1461 21),(R (R Z4788 u8 8) u72 72),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u101 Z2310 101),Z5695,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3195,Z7132,Z3195,Z3195⟩⟩,⟨⟨(R u80 Z807 80),Z4292,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u91 Z1584 91),(R (R Z4880 u8 8) u72 72),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u108 (R u80 Z2468 80) 108),Z5982,(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,⟨Z3308,Z7356,Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z92 1) 35),Z3616,(R (R Z7852 u55 55) u119 119),(R u35 (R u1 Z92 1) 35)⟩,⟨Z1110,Z4544,Z1110,Z1110⟩,⟨(R u101 Z1898 101),Z5348,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2797,Z6548,Z2797,Z2797⟩⟩,⟨⟨Z480,Z3879,Z480,Z480⟩,⟨(R u82 Z1344 82),Z4690,(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨(R u108 Z2156 108),Z5535,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u121 Z2978 121),Z6826,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z666,Z4120,Z666,Z666⟩,⟨Z1506,(R (R Z4805 u8 8) u72 72),Z1506,Z1506⟩,⟨(R Z2350 u38 38),Z5750,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3211,Z7177,Z3211,Z3211⟩⟩,⟨⟨(R u82 Z910 82),Z4358,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R Z1630 u16 16),(R (R Z4899 u8 8) u72 72),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u121 Z2529 121),Z6108,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3339,(R (R Z7395 u55 55) u119 119),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z175,Z3668,Z175,Z175⟩,⟨(R (R Z1196 u85 85) u119 119),Z4580,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R u37 Z1962 37),Z5393,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u52 Z2876 52),(R (R Z6624 u55 55) u119 119),(R u52 Z2876 52),(R u52 Z2876 52)⟩⟩,⟨⟨Z511,(R (R Z3996 u8 8) u72 72),Z511,Z511⟩,⟨(R u91 Z1383 91),Z4728,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2251 108),Z5579,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u108 Z3094 108),Z6862,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R u80 Z698 80),Z4178,(R u80 Z698 80),(R u80 Z698 80)⟩,⟨Z1527,(R (R Z4828 u8 8) u72 72),Z1527,Z1527⟩,⟨Z2379,Z5779,Z2379,Z2379⟩,⟨Z3269,(R (R Z7246 u55 55) u119 119),Z3269,Z3269⟩⟩,⟨⟨(R u82 Z933 82),Z4426,(R u82 Z933 82),(R u82 Z933 82)⟩,⟨Z1654,Z5083,Z1654,Z1654⟩,⟨(R (R (R Z2641 u99 99) u116 116) u119 119),Z6221,(R (R (R Z2641 u99 99) u116 116) u119 119),(R (R (R Z2641 u99 99) u116 116) u119 119)⟩,⟨Z3388,Z7677,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3465,Z7747,(R u65 Z22 65)⟩,⟨(R u52 Z1008 52),Z4472,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u35 Z1819 35),Z5154,(R u35 Z1819 35),(R u35 Z1819 35)⟩,⟨(R u52 Z2663 52),Z6284,(R u52 Z2663 52),(R u52 Z2663 52)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3760,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1231,Z4622,Z1231,Z1231⟩,⟨(R Z2060 u72 72),Z5441,(R Z2060 u72 72),(R Z2060 u72 72)⟩,⟨(R u121 Z2933 121),Z6740,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R (R Z4040 u8 8) u72 72),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u91 Z1421 91),(R (R Z4772 u8 8) u72 72),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2273 108),Z5647,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3172,(R (R Z7066 u55 55) u119 119),Z3172,Z3172⟩⟩,⟨⟨(R u80 Z755 80),Z4250,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1552,(R (R Z4861 u8 8) u72 72),Z1552,Z1552⟩,⟨Z2437,Z5869,Z2437,Z2437⟩,⟨Z3294,(R (R Z7292 u55 55) u119 119),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3575,(R (R Z7810 u55 55) u119 119),(R u1 Z39 1)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z4520,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u37 Z1880 37),Z5191,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2777 u38 38),(R (R Z6488 u55 55) u119 119),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u65 Z447 65),Z3858,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4660,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2135,Z5496,Z2135,Z2135⟩,⟨(R u57 Z2949 57),Z6768,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z618,Z4090,Z618,Z618⟩,⟨Z1483,(R (R Z4793 u8 8) u72 72),Z1483,Z1483⟩,⟨(R u101 Z2317 101),Z5713,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3199,Z7147,Z3199,Z3199⟩⟩,⟨⟨(R u80 Z815 80),Z4306,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨(R u91 Z1591 91),(R (R Z4885 u8 8) u72 72),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u108 Z2473 108),Z5992,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3313,Z7361,Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3633,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u82 Z1134 82),Z4552,(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨(R u101 Z1903 101),Z5368,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2801,(R (R Z6562 u55 55) u119 119),Z2801,Z2801⟩⟩,⟨⟨Z485,Z3885,Z485,Z485⟩,⟨Z1352,Z4702,Z1352,Z1352⟩,⟨Z2160,Z5545,Z2160,Z2160⟩,⟨(R u121 Z2982 121),Z6836,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z671,Z4136,Z671,Z671⟩,⟨Z1510,(R (R Z4810 u8 8) u72 72),Z1510,Z1510⟩,⟨(R Z2355 u38 38),Z5756,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3241,Z7183,Z3241,Z3241⟩⟩,⟨⟨(R u82 Z918 82),Z4366,(R u82 Z918 82),(R u82 Z918 82)⟩,⟨(R u80 Z1640 80),Z4911,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u52 Z2553 52),Z6158,(R u52 Z2553 52),(R u52 Z2553 52)⟩,⟨Z3353,Z7644,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3691,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R (R Z1200 u85 85) u119 119),Z4588,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨(R u101 Z1986 101),Z5402,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2899,(R (R Z6668 u55 55) u119 119),Z2899,Z2899⟩⟩,⟨⟨(R u27 Z524 27),(R (R Z4006 u8 8) u72 72),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u91 Z1388 91),(R (R Z4751 u8 8) u72 72),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2255 108),Z5590,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u57 Z3106 57),Z6873,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z704,Z4188,Z704,Z704⟩,⟨Z1535,(R (R Z4838 u8 8) u72 72),Z1535,Z1535⟩,⟨Z2388,Z5785,Z2388,Z2388⟩,⟨Z3273,Z7254,Z3273,Z3273⟩⟩,⟨⟨(R u27 Z941 27),Z4436,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1712,Z5090,Z1712,Z1712⟩,⟨(R (R Z2646 u99 99) u119 119),(R (R Z6226 u55 55) u119 119),(R (R Z2646 u99 99) u119 119),(R (R Z2646 u99 99) u119 119)⟩,⟨Z3415,Z7691,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3519,Z7758,(R u65 Z26 65)⟩,⟨(R u82 Z1018 82),Z4480,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R u35 Z1825 35),Z5168,(R u35 Z1825 35),(R u35 Z1825 35)⟩,⟨(R u52 Z2667 52),(R (R Z6288 u55 55) u119 119),(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R Z348 u72 72),Z3810,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1238,Z4632,Z1238,Z1238⟩,⟨(R u57 Z2067 57),Z5457,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2937 121),(R (R Z6746 u55 55) u119 119),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u80 Z596 80),(R (R Z4048 u8 8) u72 72),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R u91 Z1425 91),(R (R Z4778 u8 8) u72 72),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u37 Z2278 37),Z5659,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3180,Z7115,Z3180,Z3180⟩⟩,⟨⟨(R u80 Z760 80),Z4266,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u27 Z1559 27),(R (R Z4865 u8 8) u72 72),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R (R Z2458 u16 16) u44 44),Z5907,(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,⟨Z3300,Z7340,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3593,(R (R Z7817 u55 55) u119 119),(R u65 Z63 65)⟩,⟨Z1095,Z4528,Z1095,Z1095⟩,⟨(R u101 Z1890 101),Z5315,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2781,Z6495,Z2781,Z2781⟩⟩,⟨⟨Z460,Z3863,Z460,Z460⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4668,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2144 108),Z5505,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u57 Z2953 57),Z6774,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z639 u5 5),Z4102,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R Z1498 u85 85),(R (R Z4797 u8 8) u72 72),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2329,Z5736,Z2329,Z2329⟩,⟨Z3203,Z7160,Z3203,Z3203⟩⟩,⟨⟨(R u80 (R Z825 u72 72) 80),Z4326,(R u80 (R Z825 u72 72) 80),(R u80 (R Z825 u72 72) 80)⟩,⟨(R u91 Z1598 91),(R (R Z4889 u8 8) u72 72),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u80 Z2477 80),Z6018,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3317,(R (R Z7375 u55 55) u119 119),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z141,Z3641,Z141,Z141⟩,⟨Z1148,Z4560,Z1148,Z1148⟩,⟨(R u101 Z1934 101),Z5373,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2805,Z6605,Z2805,Z2805⟩⟩,⟨⟨Z499,(R (R Z3978 u8 8) u72 72),Z499,Z499⟩,⟨(R u27 Z1365 27),Z4710,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2168,Z5550,Z2168,Z2168⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6842,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u6 Z679 6),Z4150,(R u6 Z679 6),(R u6 Z679 6)⟩,⟨Z1514,(R (R Z4816 u8 8) u72 72),Z1514,Z1514⟩,⟨Z2367,Z5769,Z2367,Z2367⟩,⟨Z3260,Z7228,Z3260,Z3260⟩⟩,⟨⟨(R u82 Z924 82),Z4394,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨(R u80 Z1644 80),Z5014,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u82 Z2577 82),Z6186,(R u82 Z2577 82),(R u82 Z2577 82)⟩,⟨Z3373,Z7651,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3713,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1205,Z4596,Z1205,Z1205⟩,⟨Z2011,Z5408,Z2011,Z2011⟩,⟨(R (R Z2906 u116 116) u119 119),Z6688,(R (R Z2906 u116 116) u119 119),(R (R Z2906 u116 116) u119 119)⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z4014 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1393 91),(R (R Z4757 u8 8) u72 72),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2261 108),Z5598,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 Z3132 121),(R (R Z6881 u55 55) u119 119),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u80 Z713 80),Z4204,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨Z1539,(R (R Z4843 u8 8) u72 72),Z1539,Z1539⟩,⟨Z2401,Z5847,Z2401,Z2401⟩,⟨Z3277,Z7267,Z3277,Z3277⟩⟩,⟨⟨(R u91 Z967 91),Z4444,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R Z1735 u33 33) u38 38),Z5098,(R (R Z1735 u33 33) u38 38),(R (R Z1735 u33 33) u38 38)⟩,⟨(R u52 Z2651 52),Z6246,(R u52 Z2651 52),(R u52 Z2651 52)⟩,⟨Z3434,Z7696,Z3434,Z3434⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3445,(R (R Z7725 u55 55) u119 119),(R u1 Z9 1)⟩,⟨(R u91 Z979 91),Z4458,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1762,Z5127,Z1762,Z1762⟩,⟨(R u52 Z2656 52),Z6256,(R u52 Z2656 52),(R u52 Z2656 52)⟩⟩,⟨⟨(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38),Z3724,(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38),(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38)⟩,⟨Z1214,Z4608,Z1214,Z1214⟩,⟨(R (R Z2037 u8 8) u38 38),Z5421,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨(R u57 Z2915 57),(R (R Z6710 u55 55) u119 119),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z560,(R (R Z4026 u8 8) u72 72),Z560,Z560⟩,⟨(R u27 Z1398 27),(R (R Z4762 u8 8) u72 72),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2266 108),Z5606,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 Z3143 121),Z7047,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z739,Z4220,Z739,Z739⟩,⟨Z1545,(R (R Z4849 u8 8) u72 72),Z1545,Z1545⟩,⟨Z2429,Z5852,Z2429,Z2429⟩,⟨Z3282,Z7280,Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3563,Z7767,(R u65 Z31 65)⟩,⟨Z1032,Z4504,Z1032,Z1032⟩,⟨(R u52 Z1837 52),Z5179,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R (R Z2748 u85 85) u119 119),Z6464,(R (R Z2748 u85 85) u119 119),(R (R Z2748 u85 85) u119 119)⟩⟩,⟨⟨(R u1 Z411 1),Z3823,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1249,Z4646,Z1249,Z1249⟩,⟨(R u121 Z2100 121),Z5466,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2942 121),Z6754,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z605,Z4070,Z605,Z605⟩,⟨(R u91 Z1430 91),(R (R Z4784 u8 8) u72 72),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u37 Z2296 37),Z5675,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z3192,(R (R Z7126 u55 55) u119 119),Z3192,Z3192⟩⟩,⟨⟨Z776,Z4280,Z776,Z776⟩,⟨(R u27 Z1571 27),(R (R Z4874 u8 8) u72 72),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u80 Z2465 80),Z5964,(R u80 Z2465 80),(R u80 Z2465 80)⟩,⟨Z3305,Z7350,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3613,(R (R Z7842 u55 55) u119 119),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u21 Z1104 21),Z4538,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u101 Z1895 101),Z5333,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2792,(R (R Z6526 u55 55) u119 119),Z2792,Z2792⟩⟩,⟨⟨Z474,Z3874,Z474,Z474⟩,⟨(R Z1329 u18 18),Z4684,(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨Z2152,Z5515,Z2152,Z2152⟩,⟨(R u121 Z2975 121),Z6821,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z647,Z4114,Z647,Z647⟩,⟨Z1503,(R (R Z4802 u8 8) u72 72),Z1503,Z1503⟩,⟨Z2342,Z5747,Z2342,Z2342⟩,⟨Z3208,(R (R Z7170 u55 55) u119 119),Z3208,Z3208⟩⟩,⟨⟨Z830,Z4348,Z830,Z830⟩,⟨(R Z1627 u16 16),(R (R Z4894 u8 8) u72 72),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u57 Z2490 57),Z6026,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3327,Z7387,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z165,Z3661,Z165,Z165⟩,⟨Z1180,Z4572,Z1180,Z1180⟩,⟨Z1958,Z5379,Z1958,Z1958⟩,⟨Z2873,(R (R Z6621 u55 55) u119 119),Z2873,Z2873⟩⟩,⟨⟨Z508,(R (R Z3988 u8 8) u72 72),Z508,Z508⟩,⟨(R u91 Z1380 91),Z4720,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2203 108),Z5575,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨Z3052,Z6857,Z3052,Z3052⟩⟩,⟨⟨Z690,Z4168,Z690,Z690⟩,⟨Z1519,(R (R Z4825 u8 8) u72 72),Z1519,Z1519⟩,⟨Z2376,Z5774,Z2376,Z2376⟩,⟨Z3266,Z7238,Z3266,Z3266⟩⟩,⟨⟨(R u82 Z930 82),Z4416,(R u82 Z930 82),(R u82 Z930 82)⟩,⟨Z1650,Z5072,Z1650,Z1650⟩,⟨(R Z2588 u116 116),Z6204,(R Z2588 u116 116),(R Z2588 u116 116)⟩,⟨Z3382,Z7673,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3456,Z7743,(R u65 Z19 65)⟩,⟨Z989,Z4466,Z989,Z989⟩,⟨(R u35 (R Z1787 u33 33) 35),Z5150,(R u35 (R Z1787 u33 33) 35),(R u35 (R Z1787 u33 33) 35)⟩,⟨(R u52 Z2660 52),Z6272,(R u52 Z2660 52),(R u52 Z2660 52)⟩⟩,⟨⟨Z300,Z3749,Z300,Z300⟩,⟨(R Z1225 u8 8),Z4616,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2054,Z5432,Z2054,Z2054⟩,⟨(R u121 Z2930 121),Z6736,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R (R Z4034 u8 8) u72 72),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u27 Z1402 27),(R (R Z4767 u8 8) u72 72),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2270 108),Z5634,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3155,Z7058,Z3155,Z3155⟩⟩,⟨⟨(R u80 Z752 80),Z4242,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1549,(R (R Z4857 u8 8) u72 72),Z1549,Z1549⟩,⟨Z2433,Z5860,Z2433,Z2433⟩,⟨Z3291,(R (R Z7285 u55 55) u119 119),Z3291,Z3291⟩⟩⟩,⟨⟨⟨Z35,Z3570,(R (R Z7806 u55 55) u119 119),Z35⟩,⟨(R u21 Z1046 21),Z4514,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u108 Z1862 108),Z5187,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2766,(R (R Z6485 u55 55) u119 119),Z2766,Z2766⟩⟩,⟨⟨(R u65 Z437 65),Z3840,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1253 u72 72),Z4654,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2117,Z5492,Z2117,Z2117⟩,⟨Z2946,Z6761,Z2946,Z2946⟩⟩,⟨⟨(R u108 (R u80 Z609 80) 108),Z4080,(R u108 (R u80 Z609 80) 108),(R u108 (R u80 Z609 80) 108)⟩,⟨Z1463,(R (R Z4789 u8 8) u72 72),Z1463,Z1463⟩,⟨(R u101 Z2311 101),Z5700,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3196,(R (R Z7135 u55 55) u119 119),Z3196,Z3196⟩⟩,⟨⟨(R u80 Z809 80),Z4296,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u91 Z1585 91),(R (R Z4881 u8 8) u72 72),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u80 Z2470 80),Z5986,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3310,Z7357,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),Z3619,(R u35 (R u1 Z101 1) 35),(R u35 (R u1 Z101 1) 35)⟩,⟨(R u6 Z1111 6),Z4546,(R u6 Z1111 6),(R u6 Z1111 6)⟩,⟨(R u101 Z1899 101),Z5354,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2798,Z6552,Z2798,Z2798⟩⟩,⟨⟨Z481,Z3880,Z481,Z481⟩,⟨(R u82 Z1347 82),Z4692,(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨(R u108 Z2157 108),Z5536,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2979 121),(R (R Z6827 u55 55) u119 119),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z668,Z4124,Z668,Z668⟩,⟨Z1507,(R (R Z4806 u8 8) u72 72),Z1507,Z1507⟩,⟨(R Z2351 u38 38),Z5751,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R Z3233 u55 55),Z7178,(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨(R u82 Z911 82),Z4360,(R u82 Z911 82),(R u82 Z911 82)⟩,⟨(R Z1631 u16 16),(R (R Z4900 u8 8) u72 72),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨Z2537,Z6122,Z2537,Z2537⟩,⟨Z3341,(R (R Z7397 u55 55) u119 119),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z177,Z3670,Z177,Z177⟩,⟨(R (R Z1197 u85 85) u119 119),Z4582,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨(R u37 (R u35 Z1969 35) 37),Z5398,(R u37 (R u35 Z1969 35) 37),(R u37 (R u35 Z1969 35) 37)⟩,⟨(R u52 Z2877 52),Z6628,(R u52 Z2877 52),(R u52 Z2877 52)⟩⟩,⟨⟨(R u27 Z515 27),(R (R Z3998 u8 8) u72 72),(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u91 Z1384 91),Z4730,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2252 108),Z5580,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u108 Z3097 108),Z6869,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R u80 Z700 80),Z4180,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨Z1528,(R (R Z4831 u8 8) u72 72),Z1528,Z1528⟩,⟨Z2380,Z5780,Z2380,Z2380⟩,⟨Z3270,Z7249,Z3270,Z3270⟩⟩,⟨⟨(R u82 Z934 82),Z4428,(R u82 Z934 82),(R u82 Z934 82)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5084,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R (R Z2642 u116 116) u119 119),Z6223,(R (R Z2642 u116 116) u119 119),(R (R Z2642 u116 116) u119 119)⟩,⟨Z3390,(R (R Z7680 u55 55) u119 119),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3512,Z7754,(R u65 Z23 65)⟩,⟨(R u52 Z1009 52),Z4474,(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R u52 (R u35 Z1821 35) 52),Z5155,(R u52 (R u35 Z1821 35) 52),(R u52 (R u35 Z1821 35) 52)⟩,⟨(R u52 Z2664 52),(R (R Z6285 u55 55) u119 119),(R u52 Z2664 52),(R u52 Z2664 52)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3762,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1232,Z4624,Z1232,Z1232⟩,⟨(R Z2061 u72 72),Z5443,(R Z2061 u72 72),(R Z2061 u72 72)⟩,⟨(R u121 Z2934 121),Z6742,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R (R Z4042 u8 8) u72 72),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u91 Z1422 91),(R (R Z4774 u8 8) u72 72),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2274 108),Z5648,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3173,Z7108,Z3173,Z3173⟩⟩,⟨⟨(R u80 Z757 80),Z4252,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1553,(R (R Z4862 u8 8) u72 72),Z1553,Z1553⟩,⟨Z2438,Z5870,Z2438,Z2438⟩,⟨Z3295,Z7333,Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3579,Z7811,(R u6 (R u1 Z40 1) 6)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z4522,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u37 Z1885 37),Z5199,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2778 u38 38),Z6490,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u65 Z450 65),Z3859,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4662,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2137,Z5499,Z2137,Z2137⟩,⟨(R u57 Z2950 57),Z6769,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z621,Z4094,Z621,Z621⟩,⟨(R Z1494 u85 85),(R (R Z4794 u8 8) u72 72),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u101 Z2320 101),Z5715,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3200,Z7149,Z3200,Z3200⟩⟩,⟨⟨(R u80 Z819 80),Z4308,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u91 Z1592 91),(R (R Z4886 u8 8) u72 72),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u108 (R u80 Z2474 80) 108),Z5998,(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,⟨Z3314,Z7371,Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3635,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1136,Z4554,Z1136,Z1136⟩,⟨(R u101 Z1904 101),Z5369,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2802,(R (R Z6563 u55 55) u119 119),Z2802,Z2802⟩⟩,⟨⟨Z488,Z3891,Z488,Z488⟩,⟨(R u82 Z1353 82),Z4704,(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨Z2161,Z5546,Z2161,Z2161⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z6837 u55 55) u119 119),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u6 Z676 6),Z4140,(R u6 Z676 6),(R u6 Z676 6)⟩,⟨Z1511,(R (R Z4811 u8 8) u72 72),Z1511,Z1511⟩,⟨Z2358,Z5757,Z2358,Z2358⟩,⟨Z3247,Z7185,Z3247,Z3247⟩⟩,⟨⟨(R u82 Z920 82),Z4368,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1641,Z4917,Z1641,Z1641⟩,⟨(R u52 Z2555 52),Z6160,(R u52 Z2555 52),(R u52 Z2555 52)⟩,⟨Z3357,Z7646,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3694,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1201,Z4590,Z1201,Z1201⟩,⟨(R u101 Z1988 101),Z5403,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨Z2900,(R (R Z6681 u55 55) u119 119),Z2900,Z2900⟩⟩,⟨⟨(R u27 Z531 27),(R (R Z4008 u8 8) u72 72),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1389 91),(R (R Z4752 u8 8) u72 72),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2257 108),Z5593,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u57 Z3111 57),Z6875,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z707,Z4190,Z707,Z707⟩,⟨Z1536,(R (R Z4839 u8 8) u72 72),Z1536,Z1536⟩,⟨Z2389,Z5828,Z2389,Z2389⟩,⟨Z3274,(R (R Z7255 u55 55) u119 119),Z3274,Z3274⟩⟩,⟨⟨(R u27 Z945 27),Z4438,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1726,Z5091,Z1726,Z1726⟩,⟨(R u52 Z2648 52),(R (R Z6227 u55 55) u119 119),(R u52 Z2648 52),(R u52 Z2648 52)⟩,⟨Z3417,Z7692,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3524,Z7760,(R u65 Z27 65)⟩,⟨Z1021,Z4482,Z1021,Z1021⟩,⟨(R u52 (R u35 Z1828 35) 52),Z5171,(R u52 (R u35 Z1828 35) 52),(R u52 (R u35 Z1828 35) 52)⟩,⟨Z2700,Z6292,Z2700,Z2700⟩⟩,⟨⟨(R Z349 u72 72),Z3811,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1240,Z4636,Z1240,Z1240⟩,⟨(R u57 Z2074 57),Z5460,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u121 Z2938 121),Z6747,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u108 (R u80 Z598 80) 108),Z4052,(R u108 (R u80 Z598 80) 108),(R u108 (R u80 Z598 80) 108)⟩,⟨(R u91 Z1426 91),(R (R Z4780 u8 8) u72 72),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u37 Z2281 37),Z5661,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3181,(R (R Z7116 u55 55) u119 119),Z3181,Z3181⟩⟩,⟨⟨Z761,Z4270,Z761,Z761⟩,⟨(R u27 Z1560 27),(R (R Z4866 u8 8) u72 72),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R (R Z2460 u16 16) u44 44),(R (R Z5946 u55 55) u119 119),(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,⟨Z3301,(R (R Z7341 u55 55) u119 119),Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3595,Z7834,(R u82 (R u65 Z64 65) 82)⟩,⟨(R u21 Z1097 21),Z4530,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u101 Z1891 101),Z5316,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2784,Z6496,Z2784,Z2784⟩⟩,⟨⟨Z463,Z3864,Z463,Z463⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4670,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2145 108),Z5506,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u57 Z2955 57),Z6776,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z640 u5 5),Z4104,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R Z1499 u85 85),(R (R Z4798 u8 8) u72 72),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2332,Z5737,Z2332,Z2332⟩,⟨Z3204,(R (R Z7161 u55 55) u119 119),Z3204,Z3204⟩⟩,⟨⟨(R u80 Z826 80),Z4332,(R u80 Z826 80),(R u80 Z826 80)⟩,⟨Z1606,(R (R Z4890 u8 8) u72 72),Z1606,Z1606⟩,⟨(R u108 Z2478 108),Z6020,(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3319,Z7376,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z161,Z3642,Z161,Z161⟩,⟨(R u21 Z1150 21),Z4562,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u101 Z1936 101),Z5375,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2859,Z6607,Z2859,Z2859⟩⟩,⟨⟨Z501,(R (R Z3980 u8 8) u72 72),Z501,Z501⟩,⟨(R u27 Z1372 27),Z4712,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2170,Z5566,Z2170,Z2170⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6843,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u6 Z680 6),Z4152,(R u6 Z680 6),(R u6 Z680 6)⟩,⟨Z1515,(R (R Z4819 u8 8) u72 72),Z1515,Z1515⟩,⟨Z2368,Z5770,Z2368,Z2368⟩,⟨(R Z3262 u119 119),Z7230,(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨(R u82 Z925 82),Z4396,(R u82 Z925 82),(R u82 Z925 82)⟩,⟨(R u80 Z1646 80),Z5047,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2584,Z6192,Z2584,Z2584⟩,⟨Z3375,Z7661,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R Z193 u72 72),Z3716,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1206,Z4600,Z1206,Z1206⟩,⟨(R Z2032 u38 38),Z5409,(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨(R (R Z2907 u116 116) u119 119),(R (R Z6701 u55 55) u119 119),(R (R Z2907 u116 116) u119 119),(R (R Z2907 u116 116) u119 119)⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z4016 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1394,(R (R Z4758 u8 8) u72 72),Z1394,Z1394⟩,⟨(R u108 Z2262 108),Z5601,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z3136 121),(R (R Z6883 u55 55) u119 119),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z716,Z4208,Z716,Z716⟩,⟨Z1540,(R (R Z4845 u8 8) u72 72),Z1540,Z1540⟩,⟨Z2414,Z5848,Z2414,Z2414⟩,⟨Z3278,Z7269,Z3278,Z3278⟩⟩,⟨⟨(R u91 Z970 91),Z4446,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z1736 u33 33),Z5099,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u52 Z2652 52),Z6248,(R u52 Z2652 52),(R u52 Z2652 52)⟩,⟨Z3437,(R (R Z7710 u55 55) u119 119),Z3437,Z3437⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32072 ok32072)
