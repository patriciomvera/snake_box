import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s43250 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522841) (lf 8707709957593427836942) (lf 57349)) (node (lf 10920724715757726105608) (lf 837761898996252712) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 7822338331541218279556) (lf 126457259802696) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15504023753) (lf 135800692932644) (lf 15504023753) (lf 15504023753))) (node (node (lf 9740205152082650513412) (lf 3244369) (lf 936845490522816548) (lf 9740205152082650513412)) (node (lf 105015240155279) (lf 837768496066019380) (lf 105015240155279) (lf 105015240155279)) (node (lf 15906480325) (lf 7895990184446622285868) (lf 15906480325) (lf 15906480325)) (node (lf 69826572574827) (lf 1071965574978715718) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1261038683667218440) (lf 3178881) (lf 8707746011679214305340) (lf 1261038683667218440)) (node (lf 4362543157) (lf 1026930679290298440) (lf 4362543157) (lf 4362543157)) (node (lf 16711868617) (lf 9298240000213807661152) (lf 16711868617) (lf 16711868617)) (node (lf 16980582645) (lf 7674584199774221926408) (lf 16980582645) (lf 16980582645))) (node (node (lf 15100797085) (lf 1008913529116033048) (lf 15100797085) (lf 15100797085)) (node (lf 106115557138605) (lf 1144046259834699888) (lf 106115557138605) (lf 106115557138605)) (node (lf 9371954918371161194702) (lf 135802974158860) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 140203773386943) (lf 882795691481792524) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1138823) (lf 3522857) (lf 936826796409225230) (lf 1138823)) (node (lf 11879653513) (lf 1135014319756378152) (lf 11879653513) (lf 11879653513)) (node (lf 1646665) (lf 138555109113976) (lf 1646665) (lf 1646665)) (node (lf 16711753897) (lf 130853897633902) (lf 16711753897) (lf 16711753897))) (node (node (lf 1206988891270258692) (lf 3293533) (lf 8781532974780047196196) (lf 1206988891270258692)) (node (lf 132504104607919) (lf 1144013270727770164) (lf 132504104607919) (lf 132504104607919)) (node (lf 184724396580936) (lf 8265042159511796252716) (lf 184724396580936) (lf 184724396580936)) (node (lf 140203773452463) (lf 135803645722704) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10404369013426366930962) (lf 11677491246) (lf 1062952874743267388) (lf 10404369013426366930962)) (node (lf 16711688377) (lf 1080980468130512980) (lf 16711688377) (lf 16711688377)) (node (lf 1117010369560772760) (lf 135798812934152) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 2089207) (lf 8191201120230085984264) (lf 2089207) (lf 2089207))) (node (node (lf 303139) (lf 783712106397941788) (lf 303139) (lf 303139)) (node (lf 4362592315) (lf 123155772080156) (lf 4362592315) (lf 4362592315)) (node (lf 6913040483) (lf 135805658841100) (lf 6913040483) (lf 6913040483)) (node (lf 70926889590897) (lf 891816085010481164) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 106501) (lf 3506487) (lf 999895884635029530) (lf 106501)) (node (lf 1342130966965370914) (lf 1008913530458210348) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 13490512009) (lf 7379508363183486566428) (lf 13490512009) (lf 13490512009)) (node (lf 15906726115) (lf 999902479355985980) (lf 15906726115) (lf 15906726115))) (node (node (lf 14161207443) (lf 3178861) (lf 1071946879858491428) (lf 14161207443)) (node (lf 1482931) (lf 1135009370007896122) (lf 1482931) (lf 1482931)) (node (lf 14698586323) (lf 9372080991117006307372) (lf 14698586323) (lf 14698586323)) (node (lf 16175194321) (lf 882780298318807048) (lf 16175194321) (lf 16175194321))) (node (node (lf 237581) (lf 15033524320) (lf 1071964472044535876) (lf 237581)) (node (lf 1126004372998078618) (lf 1026943869671735392) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8389402715) (lf 999897532694511624) (lf 8389402715) (lf 8389402715)) (node (lf 17114833147) (lf 8707800026287440527368) (lf 17114833147) (lf 17114833147))) (node (node (lf 88255274414894044026257412) (lf 1116978478823964700) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12819226783) (lf 126455380754476) (lf 12819226783) (lf 12819226783)) (node (lf 13134604257418382426148) (lf 1062947927880466446) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3293443) (lf 108860241657868) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9597689991) (lf 3260741) (lf 7674737332057157451802) (lf 9597689991)) (node (lf 103365905588388) (lf 864786795295408174) (lf 103365905588388) (lf 103365905588388)) (node (lf 1679555) (lf 9150666010240467468316) (lf 1679555) (lf 1679555)) (node (lf 13429788193594314358828) (lf 1112518863486812228) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 1237015) (lf 3473779) (lf 1062958375522631750) (lf 1237015)) (node (lf 466983) (lf 1035933476740448320) (lf 466983) (lf 466983)) (node (lf 12618104422856248573974) (lf 9150666030031676768320) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2056419) (lf 8781289765007005958152) (lf 2056419) (lf 2056419))) (node (node (lf 14966579355) (lf 17047249022) (lf 1071971069114302544) (lf 14966579355)) (node (lf 68723839311901) (lf 1117018061242564708) (lf 68723839311901) (lf 68723839311901)) (node (lf 69825498701911) (lf 98417296834572) (lf 69825498701911) (lf 69825498701911)) (node (lf 8389500989) (lf 999877188910170124) (lf 8389500989) (lf 8389500989))) (node (node (lf 8412526040113556504708) (lf 1008913529518686238) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 565315) (lf 138550545711156) (lf 565315) (lf 565315)) (node (lf 130307497435301) (lf 96768030072868) (lf 130307497435301) (lf 130307497435301)) (node (lf 3260685) (lf 7305649321597894688782) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 155655) (lf 3277083) (lf 8191237152325639897102) (lf 155655)) (node (lf 11342766245) (lf 954855489308098600) (lf 11342766245) (lf 11342766245)) (node (lf 1630279) (lf 139651399532616) (lf 1630279) (lf 1630279)) (node (lf 16175128745) (lf 135802840809540) (lf 16175128745) (lf 16175128745))) (node (node (lf 110512261111943) (lf 3162451) (lf 96768030146596) (lf 110512261111943)) (node (lf 131404458745999) (lf 954870335466537012) (lf 131404458745999) (lf 131404458745999)) (node (lf 16040730831) (lf 7084360466799689891884) (lf 16040730831) (lf 16040730831)) (node (lf 61030076833839) (lf 108863664685126) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1253513) (lf 13087473688) (lf 8191246184813662093372) (lf 1253513)) (node (lf 4362543145) (lf 1117002671837872200) (lf 4362543145) (lf 4362543145)) (node (lf 16711950549) (lf 9298276037806919712880) (lf 16711950549) (lf 16711950549)) (node (lf 16980549861) (lf 738665114269679624) (lf 16980549861) (lf 16980549861))) (node (node (lf 12953297049) (lf 1080947482781679640) (lf 12953297049) (lf 12953297049)) (node (lf 139101174472877) (lf 1144050657881211000) (lf 139101174472877) (lf 139101174472877)) (node (lf 9371954918370892693662) (lf 135803645329420) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 1148553160883421374) (lf 1062939679260966924) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 1204363) (lf 3260715) (lf 8781713106670514438158) (lf 1204363)) (node (lf 3959808045) (lf 810742500255236140) (lf 3959808045) (lf 3959808045)) (node (lf 44535120437257) (lf 6641602569237720039448) (lf 44535120437257) (lf 44535120437257)) (node (lf 1117019166727536808) (lf 11812208759) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 148437157003279) (lf 3277151) (lf 8707755005684329529380) (lf 148437157003279)) (node (lf 132504104607913) (lf 878307492936286266) (lf 132504104607913) (lf 132504104607913)) (node (lf 8855446076609906966728) (lf 9371846803936382615596) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 9372026984762365821102) (lf 1071986465699643500) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 8043492070650799079562) (lf 13087703092) (lf 8707755023276515573828) (lf 8043492070650799079562)) (node (lf 1531963) (lf 1135023667417153620) (lf 1531963) (lf 1531963)) (node (lf 778331) (lf 806234502379896840) (lf 778331) (lf 778331)) (node (lf 1693423836756623476) (lf 7305793433487435923464) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 15235063971) (lf 864776894858919964) (lf 15235063971) (lf 15235063971)) (node (lf 4228341791) (lf 138548935098396) (lf 4228341791) (lf 4228341791)) (node (lf 15772459235) (lf 16576937996) (lf 15772459235) (lf 15772459235)) (node (lf 70926889525313) (lf 1071960072789655564) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 565253) (lf 3506491) (lf 7305757414586021543962) (lf 565253)) (node (lf 7315234853) (lf 1080958477897957420) (lf 7315234853) (lf 7315234853)) (node (lf 1646789) (lf 7379562406379015110684) (lf 1646789) (lf 1646789)) (node (lf 1941613) (lf 1071960072789655603) (lf 1941613) (lf 1941613))) (node (node (lf 5704458259) (lf 3309933) (lf 999902483181191228) (lf 5704458259)) (node (lf 1482805) (lf 900825487919087680) (lf 1482805) (lf 1482805)) (node (lf 5704933445) (lf 8265042163909842763828) (lf 5704933445) (lf 5704933445)) (node (lf 16175177905) (lf 1062924286097981448) (lf 16175177905) (lf 16175177905))) (node (node (lf 12617752730) (lf 15302418532) (lf 936857582734803014) (lf 12617752730)) (node (lf 35738222026781) (lf 1080987063388209219) (lf 35738222026781) (lf 35738222026781)) (node (lf 8389402709) (lf 1071931485487259656) (lf 8389402709) (lf 8389402709)) (node (lf 17114816747) (lf 8781650052977196253192) (lf 17114816747) (lf 17114816747))) (node (node (lf 125906229436579) (lf 1144000076588236828) (lf 125906229436579) (lf 125906229436579)) (node (lf 1581121) (lf 139649520484396) (lf 1581121) (lf 1581121)) (node (lf 15369789605) (lf 98418103107610) (lf 15369789605) (lf 15369789605)) (node (lf 3449251) (lf 114357799878668) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10134610055) (lf 3211591) (lf 891797397205205018) (lf 10134610055)) (node (lf 1062952877965025444) (lf 1008901983371526190) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1695939) (lf 9372062967922403770396) (lf 1695939) (lf 1695939)) (node (lf 132507057823917) (lf 1112519962998456388) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 5838675991) (lf 3408249) (lf 1062963873080770640) (lf 5838675991)) (node (lf 1515687) (lf 1116998270033264704) (lf 1515687) (lf 1515687)) (node (lf 14967038151) (lf 9372062987713613070400) (lf 14967038151) (lf 14967038151)) (node (lf 1859763) (lf 6936669400828223897608) (lf 1859763) (lf 1859763))) (node (node (lf 14966579343) (lf 774702703288090648) (lf 1071986462277091436) (lf 14966579343)) (node (lf 95509714830349899919622172) (lf 1144039662764933220) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 69825364418591) (lf 12013928460) (lf 69825364418591) (lf 69825364418591)) (node (lf 1139548161054703804) (lf 738675003700232204) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 6912548903) (lf 1080950781316562974) (lf 6912548903) (lf 6912548903)) (node (lf 1614019) (lf 125356808634426) (lf 1614019) (lf 1614019)) (node (lf 13208400242012121219110) (lf 882803944261713956) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3211535) (lf 846773496498847758) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 548883) (lf 3490079) (lf 7674737325460087685134) (lf 548883)) (node (lf 101716705222821) (lf 1008913530189774888) (lf 101716705222821) (lf 101716705222821)) (node (lf 12027664485213765386246) (lf 136354475212896) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16712081637) (lf 114361223217232) (lf 16712081637) (lf 16712081637))) (node (node (lf 7379454317793297612932) (lf 3424599) (lf 8191201135623248773156) (lf 7379454317793297612932)) (node (lf 1071961176731410574) (lf 1026927929504596020) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 13893165199) (lf 7084387488397454164012) (lf 13893165199) (lf 13893165199)) (node (lf 13503584177088541573166) (lf 1112511167710609488) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 32437539397651) (lf 10604339230) (lf 8191291220809935880252) (lf 32437539397651)) (node (lf 8120639529) (lf 1144024269602144328) (lf 8120639529) (lf 8120639529)) (node (lf 16711852185) (lf 98415418466312) (lf 16711852185) (lf 16711852185)) (node (lf 16443547829) (lf 936845488643768328) (lf 16443547829) (lf 16443547829))) (node (node (lf 105563720745112) (lf 1134990678310223896) (lf 105563720745112) (lf 105563720745112)) (node (lf 139100905971869) (lf 123155503644696) (lf 139100905971869) (lf 139100905971869)) (node (lf 8657838175) (lf 135804584968204) (lf 8657838175) (lf 8657838175)) (node (lf 70927023841377) (lf 107763951239180) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 1597587) (lf 3375413) (lf 7305649328194964455450) (lf 1597587)) (node (lf 3959808035) (lf 864785695783780396) (lf 3959808035) (lf 3959808035)) (node (lf 13490512069) (lf 9297915703657241051164) (lf 13490512069) (lf 13490512069)) (node (lf 7449976939) (lf 882808889044140092) (lf 7449976939) (lf 7449976939))) (node (node (lf 927828394254614662) (lf 3375461) (lf 8707800041680603316260) (lf 927828394254614662)) (node (lf 1080969475564880044) (lf 1008908580441292858) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1080987069898670280) (lf 9371954890327439704108) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 70926084202605) (lf 130850474541107) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 1286173) (lf 12885450816) (lf 8707800059272789360708) (lf 1286173)) (node (lf 8254873627) (lf 1026938375871692886) (lf 8254873627) (lf 8254873627)) (node (lf 6376087579) (lf 882803942382665736) (lf 6376087579) (lf 6376087579)) (node (lf 16712114361) (lf 8781532959386884407304) (lf 16712114361) (lf 16712114361))) (node (node (lf 55528088969251) (lf 954870333855924252) (lf 55528088969251) (lf 55528088969251)) (node (lf 8523341855) (lf 95668786282536) (lf 8523341855) (lf 8523341855)) (node (lf 1876069) (lf 846775145766289422) (lf 1876069) (lf 1876069)) (node (lf 70926620958785) (lf 999906875724562444) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 13221798021) (lf 3309885) (lf 8781496940485470027802) (lf 13221798021)) (node (lf 33538124849165) (lf 1116999921515298860) (lf 33538124849165) (lf 33538124849165)) (node (lf 14027399305) (lf 8855337961075482624028) (lf 14027399305) (lf 14027399305)) (node (lf 68727060930661) (lf 891820490371940420) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 5704491033) (lf 3285391) (lf 891820490170613828) (lf 5704491033)) (node (lf 103916265447589) (lf 954870336271843392) (lf 103916265447589) (lf 103916265447589)) (node (lf 958549) (lf 9298239976024551850036) (lf 958549) (lf 958549)) (node (lf 811091) (lf 6051171642093026263048) (lf 811091) (lf 811091))) (node (node (lf 34636696870927) (lf 16107044931) (lf 8781713137456840015942) (lf 34636696870927)) (node (lf 68723570860085) (lf 1135030260728823904) (lf 68723570860085) (lf 68723570860085)) (node (lf 1567320846489043028) (lf 135798813884424) (lf 1567320846489043028) (lf 1567320846489043028)) (node (lf 16846119099) (lf 1071931486695702536) (lf 16846119099) (lf 16846119099))) (node (node (lf 125905424130181) (lf 774706001822973982) (lf 125905424130181) (lf 125905424130181)) (node (lf 12953575613) (lf 138550143057966) (lf 12953575613) (lf 12953575613)) (node (lf 16443613413) (lf 936847139119169562) (lf 16443613413) (lf 16443613413)) (node (lf 3383707) (lf 1071986461069115404) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13356032135) (lf 3162443) (lf 936833393478991898) (lf 13356032135)) (node (lf 4228243471) (lf 1080959575597277230) (lf 4228243471) (lf 4228243471)) (node (lf 1794243) (lf 6862963501421172195358) (lf 1794243) (lf 1794243)) (node (lf 9298240007368016167116) (lf 135802840416324) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10671546515) (lf 3506553) (lf 1071978768916922462) (lf 10671546515)) (node (lf 1466535) (lf 1135014321366990912) (lf 1466535) (lf 1466535)) (node (lf 9076798001593970114710) (lf 9372026963314640552008) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389599349) (lf 8191047997842755108872) (lf 8389599349) (lf 8389599349))) (node (node (lf 105014032031887) (lf 878300893584719896) (lf 105014032031887) (lf 105014032031887)) (node (lf 106115557187757) (lf 1144040758518464614) (lf 106115557187757) (lf 106115557187757)) (node (lf 12913288357932668993566) (lf 135802302988300) (lf 12913288357932668993566) (lf 12913288357932668993566)) (node (lf 139104597409980) (lf 891797393312530444) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 15503515811) (lf 1144001176099864606) (lf 15503515811) (lf 15503515811)) (node (lf 1613893) (lf 123158187999296) (lf 1613893) (lf 1613893)) (node (lf 16040911047) (lf 1112497970618089508) (lf 16040911047) (lf 16040911047)) (node (lf 3326223) (lf 999895883829723150) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1138821) (lf 3375401) (lf 891790800135438350) (lf 1138821)) (node (lf 12416524453) (lf 1080956278874701864) (lf 12416524453) (lf 12416524453)) (node (lf 7896134315035445444742) (lf 139653278580836) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16711983273) (lf 135804585640030) (lf 16711983273) (lf 16711983273))) (node (node (lf 1269899) (lf 3178845) (lf 7305793448880598712356) (lf 1269899)) (node (lf 106114751783085) (lf 1116991672963498036) (lf 106114751783085) (lf 106114751783085)) (node (lf 8781650092566125265038) (lf 8855301941074556616748) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507192058031) (lf 1071971072536854608) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 50031738740763) (lf 11543863340) (lf 8707863105269526151228) (lf 50031738740763)) (node (lf 12416622745) (lf 1026937272601968724) (lf 12416622745) (lf 12416622745)) (node (lf 16711753881) (lf 108863664611398) (lf 16711753881) (lf 16711753881)) (node (lf 1040503) (lf 96766151098376) (lf 1040503) (lf 1040503))) (node (node (lf 123158188507288) (lf 756690508633669660) (lf 123158188507288) (lf 123158188507288)) (node (lf 9298023808194401697948) (lf 102265050841116) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1843423) (lf 135805524606988) (lf 1843423) (lf 1843423)) (node (lf 70927023808577) (lf 129754184122380) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 872488965) (lf 3359031) (lf 738675009874329626) (lf 872488965)) (node (lf 1342104577880981538) (lf 954857688331354156) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 14027399367) (lf 8264916049926136627228) (lf 14027399367) (lf 14027399367)) (node (lf 909419) (lf 936852084572684348) (lf 909419) (lf 909419))) (node (node (lf 1204243) (lf 3408231) (lf 8781650068370359042084) (lf 1204243)) (node (lf 434227) (lf 1080966174479351866) (lf 434227) (lf 434227)) (node (lf 6107619411) (lf 9298239971626505338924) (lf 6107619411) (lf 6107619411)) (node (lf 1657395039200723052) (lf 693629111150673928) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 33537051025421) (lf 14228217940) (lf 8781650085962545086532) (lf 33537051025421)) (node (lf 138001528610971) (lf 1117010368419266646) (lf 138001528610971) (lf 138001528610971)) (node (lf 14698569883) (lf 891811141637423112) (lf 14698569883) (lf 14698569883)) (node (lf 8389615707) (lf 8707754990291166740488) (lf 8389615707) (lf 8389615707))) (node (node (lf 55528894341157) (lf 1026906486276390940) (lf 55528894341157) (lf 55528894341157)) (node (lf 17114341567) (lf 105564659515436) (lf 17114341567) (lf 17114341567)) (node (lf 64328745918533) (lf 936847138313863182) (lf 64328745918533) (lf 64328745918533)) (node (lf 3162371) (lf 936857579513495564) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4764803079) (lf 3547567) (lf 8191237158922709663770) (lf 4764803079)) (node (lf 103915728511141) (lf 1144021519279570988) (lf 103915728511141) (lf 103915728511141)) (node (lf 876611) (lf 8855446047466539712540) (lf 876611) (lf 876611)) (node (lf 13429788193594314408036) (lf 1112503470323793988) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10182981046451145162756) (lf 3441009) (lf 1071964475265761348) (lf 10182981046451145162756)) (node (lf 9002857885867424759972) (lf 1008911876090257472) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1761367) (lf 9371900858127027437632) (lf 1761367) (lf 1761367)) (node (lf 2007267) (lf 7305550239107557474312) (lf 2007267) (lf 2007267))) (node (node (lf 10551960982613777399830) (lf 16912572540) (lf 8781650092559614853200) (lf 10551960982613777399830)) (node (lf 35738221977645) (lf 1144037463741677664) (lf 35738221977645) (lf 35738221977645)) (node (lf 1567320846488993820) (lf 135799215603724) (lf 1567320846488993820) (lf 1567320846488993820)) (node (lf 8658067565) (lf 846754799297871884) (lf 8658067565) (lf 8658067565))) (node (node (lf 6641602578041397330052) (lf 878307491057238046) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12953559217) (lf 116560312827956) (lf 12953559217) (lf 12953559217)) (node (lf 16443547813) (lf 1112519960179884058) (lf 16443547813) (lf 16443547813)) (node (lf 3326217) (lf 7674539167076483022862) (lf 3326217) (lf 3326217)))) (node (node (node (lf 40133852209157) (lf 3293515) (lf 1071941382300352538) (lf 40133852209157)) (node (lf 61027123585039) (lf 1135002772938129454) (lf 61027123585039) (lf 61027123585039)) (node (lf 1925259) (lf 9372026940224896368670) (lf 1925259) (lf 1925259)) (node (lf 9298226494919463764140) (lf 999907976914124870) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 7895918115861830975622) (lf 3416479) (lf 130853695914094) (lf 7895918115861830975622)) (node (lf 2023615) (lf 954873085252239432) (lf 2023615) (lf 2023615)) (node (lf 14430150809) (lf 9372081013107238862932) (lf 14430150809) (lf 14430150809)) (node (lf 8389566565) (lf 792723703497785352) (lf 8389566565) (lf 8389566565))) (node (node (lf 122608365592719) (lf 900827138058944536) (lf 122608365592719) (lf 122608365592719)) (node (lf 103916399665309) (lf 1135039056821846128) (lf 103916399665309) (lf 103916399665309)) (node (lf 140202833862815) (lf 135802839924748) (lf 140202833862815) (lf 140202833862815)) (node (lf 115457138711704186634616894) (lf 1071941381091704844) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1384489) (lf 783718703467708456) (lf 1384489) (lf 1384489)) (node (lf 11953940565910645915652) (lf 139650862661696) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 131407143297191) (lf 1062947929356861476) (lf 131407143297191) (lf 131407143297191)) (node (lf 3375385) (lf 7231970431693979353102) (lf 3375385) (lf 3375385)))))) (node (node (node (node (node (lf 155653) (lf 3162395) (lf 846754803861651470) (lf 155653)) (node (lf 1333096278779019272) (lf 864783496760524840) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 8412634141899923931268) (lf 131954818023496) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15504023721) (lf 103366106939452) (lf 15504023721) (lf 15504023721))) (node (node (lf 9740205152083657170950) (lf 3260753) (lf 999895885306118180) (lf 9740205152083657170950)) (node (lf 131404458762415) (lf 864790093830291508) (lf 131404458762415) (lf 131404458762415)) (node (lf 129756332400836) (lf 9150368781461153497132) (lf 129756332400836) (lf 129756332400836)) (node (lf 62129856929839) (lf 1071965570952183878) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 10268893321) (lf 3309953) (lf 8781532987974186729532) (lf 10268893321)) (node (lf 3825639465) (lf 1035937878545055816) (lf 3825639465) (lf 3825639465)) (node (lf 14430052505) (lf 9372026976508780085344) (lf 14430052505) (lf 14430052505)) (node (lf 16712114405) (lf 8191093033839028895752) (lf 16712114405) (lf 16712114405))) (node (node (lf 12953313433) (lf 1026904287253135384) (lf 12953313433) (lf 12953313433)) (node (lf 106115557138589) (lf 1135043454868357240) (lf 106115557138589) (lf 106115557138589)) (node (lf 8265145767599913156766) (lf 114354578415628) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 1148555360443678942) (lf 891802890870751244) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 1204359) (lf 3162411) (lf 8707863079980758712334) (lf 1204359)) (node (lf 12416524425) (lf 1144006673658003496) (lf 12416524425) (lf 12416524425)) (node (lf 44535120453701) (lf 139654620758136) (lf 44535120453701) (lf 44535120453701)) (node (lf 1117024664420122824) (lf 135805659381870) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 1171471) (lf 3342685) (lf 882795695508586532) (lf 1171471)) (node (lf 106114751766697) (lf 1144013269854871604) (lf 106114751766697) (lf 106114751766697)) (node (lf 184725470322760) (lf 8412616112101741101100) (lf 184725470322760) (lf 184725470322760)) (node (lf 9372026984762366017742) (lf 1062971569863491678) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 102815008792731) (lf 13087653934) (lf 1071960073998024764) (lf 102815008792731)) (node (lf 12416524441) (lf 1080980471888609364) (lf 12416524441) (lf 12416524441)) (node (lf 1117015867253129368) (lf 806222407751811080) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 2023655) (lf 8707709954294892953608) (lf 2023655) (lf 2023655))) (node (node (lf 319523) (lf 878297595318222876) (lf 319523) (lf 319523)) (node (lf 4362592303) (lf 125354795368476) (lf 4362592303) (lf 4362592303)) (node (lf 7181475939) (lf 8590352396) (lf 7181475939) (lf 7181475939)) (node (lf 70926889590881) (lf 936852081955274764) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 2483134469) (lf 3522871) (lf 1071953478673088538) (lf 2483134469)) (node (lf 1417261) (lf 1026915282369413164) (lf 1417261) (lf 1417261)) (node (lf 14027399365) (lf 9297969746852769595420) (lf 14027399365) (lf 14027399365)) (node (lf 16846266603) (lf 1112511166368432188) (lf 16846266603) (lf 16846266603))) (node (node (lf 14161240211) (lf 3195245) (lf 882808892869345340) (lf 14161240211)) (node (lf 1532083) (lf 1135014320964337722) (lf 1532083) (lf 1532083)) (node (lf 14430134419) (lf 8855446057362144362542) (lf 14430134419) (lf 14430134419)) (node (lf 16175194289) (lf 891787497707765768) (lf 16175194289) (lf 16175194289))) (node (node (lf 499741) (lf 15033172035) (lf 8191291226307494019142) (lf 499741)) (node (lf 1548349) (lf 1026943873429831776) (lf 1548349) (lf 1548349)) (node (lf 6510305309) (lf 1062947927477813256) (lf 6510305309) (lf 6510305309)) (node (lf 16980599019) (lf 8781587002582412951560) (lf 16980599019) (lf 16980599019))) (node (node (lf 88255274414894044227608580) (lf 1116999920441557020) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 17114325167) (lf 131952938975276) (lf 17114325167) (lf 17114325167)) (node (lf 13134604257418382180388) (lf 1071934784022142990) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3318163) (lf 999913472794427404) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10134560903) (lf 3293509) (lf 8191246166121964421146) (lf 10134560903)) (node (lf 129754184655012) (lf 878307492130979886) (lf 129754184655012) (lf 129754184655012)) (node (lf 1794253) (lf 9298239962830412316700) (lf 1794253) (lf 1794253)) (node (lf 132507057873125) (lf 1071964470836232243) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 1677910035) (lf 3539315) (lf 1071965574777389126) (lf 1677910035)) (node (lf 93696104730989123072213014) (lf 1035935129564659776) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14967038163) (lf 9298239982621621616704) (lf 14967038163) (lf 14967038163)) (node (lf 2056403) (lf 639585922467348488) (lf 2056403) (lf 2056403))) (node (node (lf 10671546511) (lf 878287699444989976) (lf 8781713150650979549278) (lf 10671546511)) (node (lf 33538661785629) (lf 1117018065000661092) (lf 33538661785629) (lf 33538661785629)) (node (lf 53332690001951) (lf 90167939727372) (lf 53332690001951) (lf 53332690001951)) (node (lf 139105067180221) (lf 1062927584632881164) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 8412526040113757855876) (lf 1026907585788018718) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 581699) (lf 105565599039546) (lf 581699) (lf 581699)) (node (lf 134705543946405) (lf 135801498533924) (lf 134705543946405) (lf 134705543946405)) (node (lf 3293453) (lf 7674584203072756809742) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 286727) (lf 3293467) (lf 8707745986390446866446) (lf 286727)) (node (lf 97318121824393) (lf 954870334661230632) (lf 97318121824393) (lf 97318121824393)) (node (lf 56630687899719) (lf 123159530176596) (lf 56630687899719) (lf 56630687899719)) (node (lf 16711999689) (lf 108863665078342) (lf 16711999689) (lf 16711999689))) (node (node (lf 756688309476966532) (lf 3342675) (lf 7231970443788607258660) (lf 756688309476966532)) (node (lf 855780697969049742) (lf 1008905281906409524) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14027448463) (lf 7379508371979579588652) (lf 14027448463) (lf 14027448463)) (node (lf 69826438291503) (lf 108860242059334) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1515673) (lf 10470121500) (lf 8707755018878469062716) (lf 1515673)) (node (lf 4362543129) (lf 1135017066589290568) (lf 4362543129) (lf 4362543129)) (node (lf 15101239449) (lf 9372063014101892137072) (lf 15101239449) (lf 15101239449)) (node (lf 16980549845) (lf 846773496096194568) (lf 16980549845) (lf 16980549845))) (node (node (lf 15100780697) (lf 1080971123154092056) (lf 15100780697) (lf 15100780697)) (node (lf 139101174472861) (lf 1144052853146370172) (lf 139101174472861) (lf 139101174472861)) (node (lf 9371950412022486253726) (lf 122052099334156) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 9408965512754617893054) (lf 1071946878649925644) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1335435) (lf 3309867) (lf 1062927585975828494) (lf 1335435)) (node (lf 7181033517) (lf 878300894926897196) (lf 7181033517) (lf 7181033517)) (node (lf 1477224663142154308) (lf 9298239960631389061144) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 1117024664419893416) (lf 16577331328) (lf 1117024664419893416) (lf 1117024664419893416))) (node (node (lf 1215997190170861574) (lf 3318163) (lf 8781541981979301953572) (lf 1215997190170861574)) (node (lf 864788446912544936) (lf 900827140340645946) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1008921229322191048) (lf 8855446056262632734764) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 9372026984762097385646) (lf 1112519965682810988) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 8043618172539944263818) (lf 12483387450) (lf 8781541999571487998020) (lf 8043618172539944263818)) (node (lf 4228358203) (lf 1144030862913814612) (lf 4228358203) (lf 4228358203)) (node (lf 745555) (lf 1112479277041090568) (lf 745555) (lf 745555)) (node (lf 13872528070710259515448) (lf 7674728314962298044424) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1017911383462019235) (lf 900805696709787676) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 8523341883) (lf 139648446742556) (lf 8523341883) (lf 8523341883)) (node (lf 15504007331) (lf 806229005224329230) (lf 15504007331) (lf 15504007331)) (node (lf 70926889394241) (lf 103362683437068) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 4630814725) (lf 3178813) (lf 7674692296060883664922) (lf 4630814725)) (node (lf 4094009357) (lf 1080958476085649452) (lf 4094009357) (lf 4094009357)) (node (lf 13490495625) (lf 8265006121918684200988) (lf 13490495625) (lf 13490495625)) (node (lf 62129722712165) (lf 1071960077420576828) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 5704491027) (lf 3342701) (lf 1062952877964492860) (lf 5704491027)) (node (lf 3825639461) (lf 900825483422752832) (lf 3825639461) (lf 3825639461)) (node (lf 696403) (lf 8855337974269622157364) (lf 696403) (lf 696403)) (node (lf 132507057660081) (lf 1071931485486940168) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1302559) (lf 15436177510) (lf 8707863110767084290118) (lf 1302559)) (node (lf 68723839311931) (lf 1080987068958376032) (lf 68723839311931) (lf 68723839311931)) (node (lf 6510256157) (lf 1071955126732570632) (lf 6510256157) (lf 6510256157)) (node (lf 17114816731) (lf 999873892657643528) (lf 17114816731) (lf 17114816731))) (node (node (lf 99517413531813) (lf 1144000075715338268) (lf 99517413531813) (lf 99517413531813)) (node (lf 1441187619047702584) (lf 98967723868206) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 130307497681093) (lf 846775146571595802) (lf 130307497681093) (lf 130307497681093)) (node (lf 3482023) (lf 1062971565098647564) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11208351879) (lf 3227975) (lf 8191291202118238208026) (lf 11208351879)) (node (lf 1433647) (lf 1008913530592428078) (lf 1433647) (lf 1433647)) (node (lf 1794255) (lf 9372080982320913285148) (lf 1794255) (lf 1794255)) (node (lf 139104396091565) (lf 107760730013747) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 2080563219) (lf 3424633) (lf 1071971072335528016) (lf 2080563219)) (node (lf 1515671) (lf 1116999922857476160) (lf 1515671) (lf 1515671)) (node (lf 14967038103) (lf 9372081002112122585152) (lf 14967038103) (lf 14967038103)) (node (lf 1728691) (lf 7231817306008113594376) (lf 1728691) (lf 1728691))) (node (node (lf 14966841503) (lf 878296495538143256) (lf 14966841503) (lf 14966841503)) (node (lf 95509714816837451367415836) (lf 1080990367493259366) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 12913288357932669026390) (lf 11812134924) (lf 12913288357932669026390) (lf 12913288357932669026390)) (node (lf 139105000128700) (lf 96767358222348) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 6912598055) (lf 1080971123556745246) (lf 6912598055) (lf 6912598055)) (node (lf 1630403) (lf 131953878499386) (lf 1630403) (lf 1630403)) (node (lf 13208400238163494748198) (lf 882795694904606756) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3244303) (lf 882802293517877262) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 548899) (lf 3227941) (lf 8191246159524894654478) (lf 548899)) (node (lf 97318121808009) (lf 1026913083346157608) (lf 97318121808009) (lf 97318121808009)) (node (lf 12027736542807803314182) (lf 138553498501216) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16175112393) (lf 114361021423696) (lf 16175112393) (lf 16175112393))) (node (node (lf 900812294652502150) (lf 3473751) (lf 8707709969688055742500) (lf 900812294652502150)) (node (lf 8781505959783715618958) (lf 1035926879670681652) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16040845519) (lf 7379535393577343860780) (lf 16040845519) (lf 16040845519)) (node (lf 13503584177088541540398) (lf 1062963873282097232) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 50031738724379) (lf 13087522846) (lf 8707800054874742849596) (lf 50031738724379)) (node (lf 8120639513) (lf 963886877818667092) (lf 8120639513) (lf 8120639513)) (node (lf 16711950537) (lf 12013461516) (lf 16711950537) (lf 16711950537)) (node (lf 16443416757) (lf 999895883427069960) (lf 16443416757) (lf 16443416757))) (node (node (lf 123155906789528) (lf 1135014318682636312) (lf 123155906789528) (lf 123155906789528)) (node (lf 139100905906333) (lf 94568469331996) (lf 139100905906333) (lf 139100905906333)) (node (lf 70925010329681) (lf 129749620252684) (lf 70925010329681) (lf 70925010329681)) (node (lf 70927023841345) (lf 108863462883340) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 1597603) (lf 3391797) (lf 7674584209669826576410) (lf 1597603)) (node (lf 7181033507) (lf 864785690951942188) (lf 7181033507) (lf 7181033507)) (node (lf 13490512069) (lf 6641602571436743295004) (lf 13490512069) (lf 13490512069)) (node (lf 893035) (lf 891816092325429308) (lf 893035) (lf 893035))) (node (node (lf 927837190347636870) (lf 3391845) (lf 8781587017975575740452) (lf 927837190347636870)) (node (lf 1080969475564880040) (lf 1008913531397734458) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 1080987069898653896) (lf 9298185928430976794668) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 62129856946257) (lf 130853897240686) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1946378253) (lf 13087801408) (lf 8781587035567761784900) (lf 1946378253)) (node (lf 94905178124558541550665754) (lf 1080981567642140758) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14967070931) (lf 882780301741817864) (lf 14967070931) (lf 14967070931)) (node (lf 2039993) (lf 882780302345797640) (lf 2039993) (lf 2039993))) (node (node (lf 29140078370853) (lf 963856091493089308) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953575611) (lf 95669054717996) (lf 12953575611) (lf 12953575611)) (node (lf 59930162520133) (lf 882803942785318926) (lf 59930162520133) (lf 59930162520133)) (node (lf 70926084087873) (lf 1062957271447273484) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 107763146489989) (lf 3350935) (lf 846761400931418138) (lf 107763146489989)) (node (lf 59927477723173) (lf 1135014320024813612) (lf 59927477723173) (lf 59927477723173)) (node (lf 14027399305) (lf 9150485866255372320796) (lf 14027399305) (lf 14027399305)) (node (lf 62129722662957) (lf 891820486345408580) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 5704687641) (lf 3309935) (lf 936856486444400708) (lf 5704687641)) (node (lf 134702591025317) (lf 963875882702389312) (lf 134702591025317) (lf 134702591025317)) (node (lf 14295916741) (lf 9371954898024021098554) (lf 14295916741) (lf 14295916741)) (node (lf 111830139851395718072385586) (lf 792711608869699592) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 52228882915343) (lf 16107724912) (lf 1062958372301406278) (lf 52228882915343)) (node (lf 33539064438813) (lf 1135030264486920288) (lf 33539064438813) (lf 33539064438813)) (node (lf 1567305452923551772) (lf 78068748238860) (lf 1567305452923551772) (lf 1567305452923551772)) (node (lf 9372081034554964132026) (lf 693632409685573644) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 99517413499013) (lf 783713205909569566) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953575601) (lf 102266661453876) (lf 12953575601) (lf 12953575601)) (node (lf 15906676933) (lf 999897533902471194) (lf 15906676933) (lf 15906676933)) (node (lf 3178761) (lf 129750962896908) (lf 3178761) (lf 3178761)))) (node (node (node (lf 7305658333200028598407) (lf 3195211) (lf 8707863086577828479002) (lf 7305658333200028598407)) (node (lf 7449600047) (lf 1080971124630487086) (lf 7449600047) (lf 7449600047)) (node (lf 1925315) (lf 8412490003615593103390) (lf 1925315) (lf 1925315)) (node (lf 9298240007368016167084) (lf 936857586157355078) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 14429642899) (lf 3539321) (lf 122057602891870) (lf 14429642899)) (node (lf 1466519) (lf 1144019867797536832) (lf 1466519) (lf 1466519)) (node (lf 15101255893) (lf 9372081006510169096264) (lf 15101255893) (lf 15101255893)) (node (lf 8121131109) (lf 8707556831907562078216) (lf 8121131109) (lf 8121131109))) (node (node (lf 122606218076303) (lf 864774700667502616) (lf 122606218076303) (lf 122606218076303)) (node (lf 106115557187741) (lf 1144040762276560998) (lf 106115557187741) (lf 106115557187741)) (node (lf 140202833862875) (lf 107756703342604) (lf 140202833862875) (lf 140202833862875)) (node (lf 2089087) (lf 936833390257324044) (lf 2089087) (lf 2089087))) (node (node (lf 11745419399) (lf 1144021518340046878) (lf 11745419399) (lf 11745419399)) (node (lf 55531042054213) (lf 131954281152576) (lf 55531042054213) (lf 55531042054213)) (node (lf 16040911015) (lf 936847139790258212) (lf 16040911015) (lf 16040911015)) (node (lf 3178773) (lf 1062946278613024782) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1204357) (lf 3408169) (lf 8191291195521168441358) (lf 1204357)) (node (lf 11342749833) (lf 1080971124227833896) (lf 11342749833) (lf 11342749833)) (node (lf 8486430125394151096454) (lf 136355548954736) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16712081609) (lf 129754386006124) (lf 16712081609) (lf 16712081609))) (node (node (lf 147336437276676) (lf 3195229) (lf 7674728330355460833316) (lf 147336437276676)) (node (lf 132503030849709) (lf 1116999922052169780) (lf 132503030849709) (lf 132503030849709)) (node (lf 1712209) (lf 9150449846254446313516) (lf 1712209) (lf 1712209)) (node (lf 140203907735759) (lf 1071971068510322768) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 50031738707987) (lf 11543273516) (lf 8781650081564498575420) (lf 50031738707987)) (node (lf 16711622837) (lf 1026937276360065108) (lf 16711622837) (lf 16711622837)) (node (lf 1117015867253227720) (lf 114361222750288) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 974951) (lf 7231970428395444469768) (lf 974951) (lf 974951))) (node (node (lf 123158188490904) (lf 774704907143184412) (lf 123158188490904) (lf 123158188490904)) (node (lf 9298023808194401632412) (lf 105563585773596) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 15101321425) (lf 130849266098188) (lf 15101321425) (lf 15101321425)) (node (lf 70927023743073) (lf 130853695766540) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 73733) (lf 3408183) (lf 882802294323183642) (lf 73733)) (node (lf 1342130966160048162) (lf 954870334929666092) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 114912455614601) (lf 9297933718055750565916) (lf 114912455614601) (lf 114912455614601)) (node (lf 876643) (lf 1112503469786923068) (lf 876643) (lf 876643))) (node (node (lf 221203) (lf 3424615) (lf 999889285820432420) (lf 221203)) (node (lf 483379) (lf 1080971125435793466) (lf 483379) (lf 483379)) (node (lf 6107586579) (lf 9372026947921477763116) (lf 6107586579) (lf 6107586579)) (node (lf 16175194349) (lf 738665108095467528) (lf 16175194349) (lf 16175194349))) (node (node (lf 1946378253) (lf 14228676692) (lf 999906878006476868) (lf 1946378253)) (node (lf 855787295844221082) (lf 1135024766928781398) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 16846119067) (lf 1112497968739041288) (lf 16846119067) (lf 16846119067)) (node (lf 8389615675) (lf 8781541966586139164680) (lf 8389615675) (lf 8389615675))) (node (node (lf 88253503491431971867082756) (lf 1026927927893983260) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12819325103) (lf 109962706092076) (lf 12819325103) (lf 12819325103)) (node (lf 64328745918501) (lf 936826795805245454) (lf 64328745918501) (lf 64328745918501)) (node (lf 3195139) (lf 999907975236206604) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1543626759) (lf 3178821) (lf 8707745992987516633114) (lf 1543626759)) (node (lf 130304007577765) (lf 810743599766863918) (lf 130304007577765) (lf 130304007577765)) (node (lf 876635) (lf 9150593952646429409308) (lf 876635) (lf 876635)) (node (lf 13429734148749317144620) (lf 999906881429028932) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 10182981059645553180690) (lf 3482023) (lf 107763951730756) (lf 10182981059645553180690)) (node (lf 1098981675520925874) (lf 1008913531800387648) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 52232641470535) (lf 8855446067257749012544) (lf 52232641470535) (lf 52232641470535)) (node (lf 2007251) (lf 7674485120582419595272) (lf 2007251) (lf 2007251))) (node (node (lf 10671579287) (lf 16913031292) (lf 999913475076243536) (lf 10671579287)) (node (lf 35738221977629) (lf 1035953271707844708) (lf 35738221977629) (lf 35738221977629)) (node (lf 1826911) (lf 98416625664012) (lf 1826911) (lf 1826911)) (node (lf 70926889492541) (lf 882783596853706764) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 8412526040113757855906) (lf 954849991749959710) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12953526449) (lf 123157382692916) (lf 12953526449) (lf 12953526449)) (node (lf 15369543845) (lf 98416626499610) (lf 15369543845) (lf 15369543845)) (node (lf 3178765) (lf 792723703900438542) (lf 3178765) (lf 3178765)))) (node (node (node (lf 40134926082057) (lf 3342667) (lf 846773497975242788) (lf 40134926082057)) (node (lf 11142328850567594819598) (lf 1135014320159031342) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8634058124478226382986) (lf 7379472340983537303592) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 9298240007367613317292) (lf 1112511167039520838) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1253401) (lf 3359103) (lf 7305793462074738245692) (lf 1253401)) (node (lf 1368215) (lf 963880284506996808) (lf 1368215) (lf 1368215)) (node (lf 15101255881) (lf 9372026971011221946454) (lf 15101255881) (lf 15101255881)) (node (lf 8389566549) (lf 6936714436824497684488) (lf 8389566549) (lf 8389566549))) (node (node (lf 8191210140077751713934) (lf 954846693215076376) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 139100906021045) (lf 1135039060579942512) (lf 139100906021045) (lf 139100906021045)) (node (lf 140202699612375) (lf 108856349188108) (lf 140202699612375) (lf 140202699612375)) (node (lf 115457138711701987074490430) (lf 84670985486348) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 22542605918217) (lf 878297596123529256) (lf 22542605918217) (lf 22542605918217)) (node (lf 125908377247941) (lf 117661166649416) (lf 125908377247941) (lf 125908377247941)) (node (lf 9076870067985174806694) (lf 1071946878650048548) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3424537) (lf 7305757407988951777294) (lf 3424537) (lf 3424537)))))) (node (node (node (node (node (lf 286725) (lf 3195163) (lf 7305793436785970806798) (lf 286725)) (node (lf 97318121824421) (lf 878307491728326696) (lf 97318121824421) (lf 97318121824421)) (node (lf 8412670170696942895236) (lf 136352864600136) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16712081639) (lf 135802303938620) (lf 16712081639) (lf 16712081639))) (node (node (lf 9740205152083657170948) (lf 3293521) (lf 1062946280089419812) (lf 9740205152083657170948)) (node (lf 131403519221903) (lf 878307492533633076) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027448519) (lf 9371729710346070769708) (lf 14027448519) (lf 14027448519)) (node (lf 69826572574823) (lf 1112519963132674118) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1253527) (lf 1138755) (lf 882808889648119868) (lf 1253527)) (node (lf 3825639449) (lf 1080973874818842696) (lf 3825639449) (lf 3825639449)) (node (lf 16711868569) (lf 9372063005305799114848) (lf 16711868569) (lf 16711868569)) (node (lf 16712114389) (lf 8707601867903835865096) (lf 16712114389) (lf 16712114389))) (node (node (lf 15100797081) (lf 1026927927625547800) (lf 15100797081) (lf 15100797081)) (node (lf 139101174472885) (lf 1135043458626453624) (lf 139101174472885) (lf 139101174472885)) (node (lf 9371954918371161194654) (lf 114361222430732) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 1148555360443678910) (lf 936838887815544844) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1335431) (lf 3195179) (lf 8781650056275731136526) (lf 1335431)) (node (lf 6789194545579406164104) (lf 1144021519011135528) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 40136939708425) (lf 9297861658262689251352) (lf 40136939708425) (lf 40136939708425)) (node (lf 1117024664420122792) (lf 11812208691) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 148436083138566) (lf 3162463) (lf 7674737337554715590692) (lf 148436083138566)) (node (lf 132503030833321) (lf 1144021519816441908) (lf 132503030833321) (lf 132503030833321)) (node (lf 184725470445649) (lf 8855337969871575646252) (lf 184725470445649) (lf 184725470445649)) (node (lf 9372026984762366017710) (lf 122057804218462) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 102814874558611) (lf 12080734260) (lf 7674737355146901635140) (lf 102814874558611)) (node (lf 16711622825) (lf 1117009265149542484) (lf 16711622825) (lf 16711622825)) (node (lf 1117015867118911640) (lf 1112467182413004808) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 2023639) (lf 8781496930589865377800) (lf 2023639) (lf 2023639))) (node (node (lf 811043) (lf 878304192388087836) (lf 811043) (lf 811043)) (node (lf 4362592287) (lf 131951865233436) (lf 4362592287) (lf 4362592287)) (node (lf 7181492323) (lf 12013535244) (lf 7181492323) (lf 7181492323)) (node (lf 70926889590849) (lf 999902477677985804) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 4630618117) (lf 3359035) (lf 96767359057946) (lf 4630618117)) (node (lf 4094009381) (lf 1026927928967725100) (lf 4094009381) (lf 4094009381)) (node (lf 14027399365) (lf 7084387479601361141788) (lf 14027399365) (lf 14027399365)) (node (lf 16040943843) (lf 1062952878165819452) (lf 16040943843) (lf 16040943843))) (node (node (lf 945853788618670227) (lf 3244397) (lf 891816092124102716) (lf 945853788618670227)) (node (lf 1466531) (lf 1144016569262653498) (lf 1466531) (lf 1466531)) (node (lf 8043744303020015894674) (lf 9371954891426951331886) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 132507191877809) (lf 936823494652559368) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 4093878285) (lf 15033983072) (lf 8707800060372300988486) (lf 4093878285)) (node (lf 35738222026805) (lf 1035951072684589152) (lf 35738222026805) (lf 35738222026805)) (node (lf 8389353557) (lf 1062924286836965384) (lf 8389353557) (lf 8389353557)) (node (lf 16980599003) (lf 936823497874341896) (lf 16980599003) (lf 16980599003))) (node (node (lf 125905424130211) (lf 1134992877333479452) (lf 125905424130211) (lf 125905424130211)) (node (lf 17114325151) (lf 136350985551916) (lf 17114325151) (lf 17114325151)) (node (lf 15906676963) (lf 98415821193230) (lf 15906676963) (lf 15906676963)) (node (lf 3326211) (lf 1062963868517138444) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11208302727) (lf 3342661) (lf 8707755000186771390490) (lf 11208302727)) (node (lf 129754989985965) (lf 900827139535339566) (lf 129754989985965) (lf 129754989985965)) (node (lf 1925325) (lf 9372026939125384740892) (lf 1925325) (lf 1925325)) (node (lf 139104396091621) (lf 1071964475467087940) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 2080579607) (lf 3252619) (lf 108863463358534) (lf 2080579607)) (node (lf 1515699) (lf 1080969473014235200) (lf 1515699) (lf 1515699)) (node (lf 14430134471) (lf 9372026958916594040896) (lf 14430134471) (lf 14430134471)) (node (lf 2056371) (lf 6051225685288554807304) (lf 2056371) (lf 2056371))) (node (node (lf 14966579351) (lf 756688309610414104) (lf 1062971566440939614) (lf 14966579351)) (node (lf 68723570810925) (lf 1135032463510175844) (lf 68723570810925) (lf 68723570810925)) (node (lf 69825498701855) (lf 135800692178956) (lf 69825498701855) (lf 69825498701855)) (node (lf 139104664527037) (lf 1071934784021839884) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1368103) (lf 1026927928028200990) (lf 1368103) (lf 1368103)) (node (lf 680003) (lf 109963645616186) (lf 680003) (lf 680003)) (node (lf 9003074083391570215076) (lf 846775147242684452) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3326221) (lf 8707601871202370748430) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 548871) (lf 3326235) (lf 8781532962685419290638) (lf 548871)) (node (lf 11879653543) (lf 963877533915988008) (lf 11879653543) (lf 11879653543)) (node (lf 47833655336967) (lf 138552693194836) (lf 47833655336967) (lf 47833655336967)) (node (lf 16711999657) (lf 135802975027270) (lf 16711999657) (lf 16711999657))) (node (node (lf 900803497552822404) (lf 3359063) (lf 7305757420083579682852) (lf 900803497552822404)) (node (lf 1071961176731410598) (lf 1008913530995081268) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14966972615) (lf 9150395803058917769260) (lf 14966972615) (lf 14966972615)) (node (lf 13503584177088541573222) (lf 135802974634054) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 1269787) (lf 10469531676) (lf 8781541995173441486908) (lf 1269787)) (node (lf 8120705081) (lf 1135017070347386952) (lf 8120705081) (lf 8120705081)) (node (lf 16711852233) (lf 9372081028500401651824) (lf 16711852233) (lf 16711852233)) (node (lf 16980549813) (lf 882802293115224072) (lf 16980549813) (lf 16980549813))) (node (node (lf 15101075613) (lf 1116976279800709144) (lf 15101075613) (lf 15101075613)) (node (lf 103915996946589) (lf 1144052856904466556) (lf 103915996946589) (lf 103915996946589)) (node (lf 1843297) (lf 122057803939852) (lf 1843297) (lf 1843297)) (node (lf 70927023841401) (lf 90168543707148) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 1597579) (lf 3326251) (lf 1071934785230585870) (lf 1597579)) (node (lf 3959791651) (lf 837764093187670060) (lf 3959791651) (lf 3959791651)) (node (lf 1477224663142154248) (lf 9372026936926361485336) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 1117024664285675688) (lf 882808885621522483) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 113811198828687) (lf 3342687) (lf 891802894763343908) (lf 113811198828687)) (node (lf 8855301943827497320616) (lf 954870335869190202) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1080978823360118984) (lf 9150593961442522431532) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 9372022478413690945710) (lf 129754385612908) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 8043618171440365453450) (lf 13087752250) (lf 891820486949388356) (lf 8043618171440365453450)) (node (lf 4094124059) (lf 1144030866671910996) (lf 4094124059) (lf 4094124059)) (node (lf 1007707) (lf 98418102960136) (lf 1007707) (lf 1007707)) (node (lf 1693419988264583224) (lf 8191237149027105013768) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 1351717) (lf 900827138327379996) (lf 1351717) (lf 1351717)) (node (lf 4228243487) (lf 109961766567966) (lf 4228243487) (lf 4228243487)) (node (lf 15772442787) (lf 806234502782550030) (lf 15772442787) (lf 15772442787)) (node (lf 70926621089889) (lf 891820483057057804) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 11074084997) (lf 3195197) (lf 8191201130125690634266) (lf 11074084997)) (node (lf 7315365933) (lf 1080971124496269356) (lf 7315365933) (lf 7315365933)) (node (lf 13490495625) (lf 8855301932278463594524) (lf 13490495625) (lf 13490495625)) (node (lf 68727060930667) (lf 103366106546236) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 5704687635) (lf 3162479) (lf 1071960077219250236) (lf 5704687635)) (node (lf 4094074917) (lf 900827140743299136) (lf 4094074917) (lf 4094074917)) (node (lf 7852433477) (lf 8265105214304626065460) (lf 7852433477) (lf 7852433477)) (node (lf 16174948529) (lf 74775380721672) (lf 16174948529) (lf 16174948529))) (node (node (lf 17044242358287) (lf 15436636262) (lf 8781650087062056714310) (lf 17044242358287)) (node (lf 33539064504365) (lf 1117015862219309152) (lf 33539064504365) (lf 33539064504365)) (node (lf 8389402653) (lf 1112519958971924488) (lf 8389402653) (lf 8389402653)) (node (lf 17114816699) (lf 8781713103371979554824) (lf 17114816699) (lf 17114816699))) (node (node (lf 125905692598437) (lf 1144021518205829148) (lf 125905692598437) (lf 125905692598437)) (node (lf 11806492703664705601592) (lf 125356003328046) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 130307497681061) (lf 882803943590625306) (lf 130307497681061) (lf 130307497681061)) (node (lf 3514795) (lf 1071978764487606284) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13355835527) (lf 3342663) (lf 8707800036183045177370) (lf 13355835527)) (node (lf 3154436111) (lf 1026927929101942830) (lf 3154436111) (lf 3154436111)) (node (lf 1925327) (lf 6420241643651337650206) (lf 1925327) (lf 1925327)) (node (lf 139104127590573) (lf 107764153057348) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5838659603) (lf 3449251) (lf 114361021497424) (lf 5838659603)) (node (lf 2023609) (lf 1135012668542779456) (lf 2023609) (lf 2023609)) (node (lf 14430036119) (lf 8855446071655795523656) (lf 14430036119) (lf 14430036119)) (node (lf 9224480056518695862450) (lf 7305604282303086018568) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 87421577519247) (lf 783709907374686232) (lf 87421577519247) (lf 87421577519247)) (node (lf 95509714830349899516968988) (lf 1117019164512288870) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 12913153249393756520478) (lf 16577331212) (lf 12913153249393756520478) (lf 12913153249393756520478)) (node (lf 139105000063164) (lf 846761396367736844) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 11745435815) (lf 1116979578335592478) (lf 11745435815) (lf 11745435815)) (node (lf 1728707) (lf 138550948364346) (lf 1728707) (lf 1728707)) (node (lf 16040911075) (lf 1112496871106445348) (lf 16040911075) (lf 16040911075)) (node (lf 3260687) (lf 891809492772634638) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 9518817198302440767492) (lf 3309861) (lf 8707754993589701623822) (lf 9518817198302440767492)) (node (lf 11879653541) (lf 1026927928699289640) (lf 11879653541) (lf 11879653541)) (node (lf 12027736550504384708614) (lf 139653010145376) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16175112361) (lf 135803646115920) (lf 16175112361) (lf 16175112361))) (node (node (lf 900812294652502148) (lf 3490135) (lf 8781496945983028166692) (lf 900812294652502148)) (node (lf 1071961176664227982) (lf 1080962875944468532) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14966972559) (lf 9297996777246626889772) (lf 14966972559) (lf 14966972559)) (node (lf 140203907735787) (lf 1112518864292118608) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 32437673615379) (lf 11275427880) (lf 8781587031169715273788) (lf 32437673615379)) (node (lf 12953526453) (lf 963886881576763476) (lf 12953526453) (lf 12953526453)) (node (lf 15101141145) (lf 98417297514532) (lf 15101141145) (lf 15101141145)) (node (lf 9298276040562678857908) (lf 1062946278210371592) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1008911880251736216) (lf 1143997877564981272) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 7084401006900703232156) (lf 95667980976156) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 8657838161) (lf 129754385448972) (lf 8657838161) (lf 8657838161)) (node (lf 70927023808625) (lf 114361021104140) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 7158066364012550996100) (lf 3473717) (lf 8191093043734633545754) (lf 7158066364012550996100)) (node (lf 7181131823) (lf 878307491996762156) (lf 7181131823) (lf 7181131823)) (node (lf 110514274869385) (lf 6862963500321660567580) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449960547) (lf 936852081955274803) (lf 7449960547) (lf 7449960547))) (node (node (lf 927837191354310794) (lf 3457381) (lf 936838891037130788) (lf 927837191354310794)) (node (lf 1080969475564863656) (lf 1026927929907249210) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1728595) (lf 9150620983040286703660) (lf 1728595) (lf 1728595)) (node (lf 70926084202577) (lf 130850474614894) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 4093878299) (lf 13422911560) (lf 936856483223175236) (lf 4093878299)) (node (lf 105016045559963) (lf 1080981571400237142) (lf 105016045559963) (lf 105016045559963)) (node (lf 16846151899) (lf 1112496869227397128) (lf 16846151899) (lf 16846151899)) (node (lf 2056315) (lf 7674737322161552801800) (lf 2056315) (lf 2056315))) (node (node (lf 55528357437477) (lf 1008892087766876188) (lf 55528357437477) (lf 55528357437477)) (node (lf 12953575599) (lf 98967589650476) (lf 12953575599) (lf 12953575599)) (node (lf 59930162520101) (lf 891811142040076302) (lf 59930162520101) (lf 59930162520101)) (node (lf 116061638510497148659695712) (lf 1071964470836232204) (lf 116061638510497148659695712) (lf 116061638510497148659695712)))) (node (node (node (lf 1105927) (lf 3375425) (lf 7305793443383040573466) (lf 1105927)) (node (lf 59926403915789) (lf 1144008872681259052) (lf 59926403915789) (lf 59926403915789)) (node (lf 1646729) (lf 9298059818845317169180) (lf 1646729) (lf 1646729)) (node (lf 68727060930605) (lf 1112497972765573188) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5704687645) (lf 3342703) (lf 999906881227702340) (lf 5704687645)) (node (lf 134702859460773) (lf 963877535526600768) (lf 134702859460773) (lf 134702859460773)) (node (lf 16443416773) (lf 8855392024062220468288) (lf 16443416773) (lf 16443416773)) (node (lf 2023669) (lf 6936615357632695353352) (lf 2023669) (lf 2023669))) (node (node (lf 52228882882575) (lf 16644137080) (lf 1071965571556163654) (lf 52228882882575)) (node (lf 68723570860077) (lf 1144037459983581280) (lf 68723570860077) (lf 68723570860077)) (node (lf 1567320846489042972) (lf 98415820259340) (lf 1567320846489042972) (lf 1567320846489042972)) (node (lf 2072701) (lf 738668406630367244) (lf 2072701) (lf 2072701))) (node (node (lf 125906229502117) (lf 810734803673841694) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115557171377) (lf 105565196386356) (lf 106115557171377) (lf 106115557171377)) (node (lf 15906676901) (lf 1062947928685772826) (lf 15906676901) (lf 15906676901)) (node (lf 3211529) (lf 130850474541068) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1122313) (lf 3244363) (lf 8781650062872800903194) (lf 1122313)) (node (lf 7449468943) (lf 1116988374428614702) (lf 7449468943) (lf 7449468943)) (node (lf 1925339) (lf 8486276979910565527582) (lf 1925339) (lf 1925339)) (node (lf 8855504637150434525356) (lf 1112503470458011718) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10671546503) (lf 3187075) (lf 1071986465498316908) (lf 10671546503)) (node (lf 1564839) (lf 1144021520621748288) (lf 1564839) (lf 1564839)) (node (lf 14430150857) (lf 9298239993616737894484) (lf 14430150857) (lf 14430150857)) (node (lf 8121131093) (lf 8781343808202534502408) (lf 8121131093) (lf 8121131093))) (node (node (lf 122608365592731) (lf 878307490654584856) (lf 122608365592731) (lf 122608365592731)) (node (lf 139101174472891) (lf 1117024658312331376) (lf 139101174472891) (lf 139101174472891)) (node (lf 140202833862871) (lf 107764152565772) (lf 140202833862871) (lf 140202833862871)) (node (lf 70927023726687) (lf 999883785980035084) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 15503581351) (lf 774711504212951080) (lf 15503581351) (lf 15503581351)) (node (lf 11953868501719538221060) (lf 136352327729216) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15503777959) (lf 1112503468176310308) (lf 15503777959) (lf 15503777959)) (node (lf 3227925) (lf 1071953477867782158) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1335429) (lf 3424553) (lf 8707800029585975410702) (lf 1335429)) (node (lf 101716705222793) (lf 1116999921246863400) (lf 101716705222793) (lf 101716705222793)) (node (lf 8486466154191170060422) (lf 138554572243056) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16712081577) (lf 135805525164140) (lf 16712081577) (lf 16712081577))) (node (node (lf 147337511018500) (lf 3244381) (lf 8191237164420267802660) (lf 147337511018500)) (node (lf 106114751783081) (lf 1135006071473012788) (lf 106114751783081) (lf 106114751783081)) (node (lf 62128917192777) (lf 9298023798844391161900) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203907735727) (lf 1112519963803762768) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10404368998033204142098) (lf 13087637548) (lf 999902479959965756) (lf 10404368998033204142098)) (node (lf 12953526441) (lf 1035944471856726100) (lf 12953526441) (lf 12953526441)) (node (lf 1008923978503880856) (lf 12013535351) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 974935) (lf 7305757404690416893960) (lf 974935) (lf 974935))) (node (node (lf 1335331) (lf 774704902311346204) (lf 1335331) (lf 1335331)) (node (lf 9298023808193998979228) (lf 109961632350236) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1843409) (lf 130853897093132) (lf 1843409) (lf 1843409)) (node (lf 70927023743041) (lf 11812208652) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 2483101701) (lf 3424567) (lf 891809493577941018) (lf 2483101701)) (node (lf 1342130966965370924) (lf 1008900883859898412) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1646791) (lf 6862999529118679597084) (lf 1646791) (lf 1646791)) (node (lf 1007723) (lf 999902477677985843) (lf 1007723) (lf 1007723))) (node (node (lf 679955) (lf 3457383) (lf 8781713118765142343716) (lf 679955)) (node (lf 417827) (lf 1116994971498381370) (lf 417827) (lf 417827)) (node (lf 102157552558725185994768402) (lf 9298276000423524368428) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 132507192107217) (lf 96766150148104) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 4093878299) (lf 14362435670) (lf 8781713136357328388164) (lf 4093878299)) (node (lf 1126004373065261234) (lf 1144031962425442390) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1126021967331868826) (lf 936847137911209992) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 8523833403) (lf 891787501600555016) (lf 8523833403) (lf 8523833403))) (node (node (lf 88255274414894044227608610) (lf 1080949681804935196) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12819325087) (lf 123156845821996) (lf 12819325087) (lf 12819325087)) (node (lf 59930162274341) (lf 1112503466699915278) (lf 59930162274341) (lf 59930162274341)) (node (lf 3227907) (lf 1062958370958917644) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2617368583) (lf 3195205) (lf 8781532969282489057306) (lf 2617368583)) (node (lf 130304812916909) (lf 878300895061114926) (lf 130304812916909) (lf 130304812916909)) (node (lf 181426532859970) (lf 9298167905236374257692) (lf 181426532859970) (lf 181426532859970)) (node (lf 13429788193594314407980) (lf 1112511166905303108) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 10182981059645553131524) (lf 3391859) (lf 936857585956028486) (lf 10182981059645553131524)) (node (lf 1098979476296319140) (lf 1026926277485690944) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 12618104422856248672278) (lf 9150593972437638709312) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2007219) (lf 8190993954647226564616) (lf 2007219) (lf 2007219))) (node (node (lf 10671579279) (lf 17046790270) (lf 8781713142954398154832) (lf 10671579279)) (node (lf 68723839311925) (lf 1080989264223535204) (lf 68723839311925) (lf 68723839311925)) (node (lf 53332690034775) (lf 135800021008396) (lf 53332690034775) (lf 53332690034775)) (node (lf 8658067517) (lf 891790796242665484) (lf 8658067517) (lf 8658067517))) (node (node (lf 8412490009117514285188) (lf 954870333990141982) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 869299194305118384) (lf 125356405981236) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 134706081079493) (lf 96768029515812) (lf 134706081079493) (lf 134706081079493)) (node (lf 3195149) (lf 6936714440123032567822) (lf 3195149) (lf 3195149)))) (node (node (node (lf 9740061028098481635332) (lf 3178833) (lf 882802294994272292) (lf 9740061028098481635332)) (node (lf 97318524477583) (lf 1144009971319988270) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027432133) (lf 9371954888128416448552) (lf 14027432133) (lf 14027432133)) (node (lf 1957999) (lf 1062958375723958342) (lf 1957999) (lf 1957999))) (node (node (lf 1677910025) (lf 3383707) (lf 7674728343549600366652) (lf 1677910025)) (node (lf 2023591) (lf 1008916277022687304) (lf 2023591) (lf 2023591)) (node (lf 16711950551) (lf 9371972933313251541088) (lf 16711950551) (lf 16711950551)) (node (lf 7852564565) (lf 7231862342004387381256) (lf 7852564565) (lf 7852564565))) (node (node (lf 10671595673) (lf 954870333587488792) (lf 10671595673) (lf 10671595673)) (node (lf 139100906021037) (lf 1144046256076603504) (lf 139100906021037) (lf 139100906021037)) (node (lf 140202699612319) (lf 108863664209932) (lf 140202699612319) (lf 140202699612319)) (node (lf 140204578824415) (lf 96768029392908) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 31338833158153) (lf 810740301231980584) (lf 31338833158153) (lf 31338833158153)) (node (lf 125908377182341) (lf 123158724870216) (lf 125908377182341) (lf 125908377182341)) (node (lf 16175128805) (lf 1071955128611618852) (lf 16175128805) (lf 16175128805)) (node (lf 3473689) (lf 7674692289463813898254) (lf 3473689) (lf 3473689)))))) (node (node (node (node (node (lf 548869) (lf 3244315) (lf 7674728318260832927758) (lf 548869)) (node (lf 92919941079177) (lf 900827139132686376) (lf 92919941079177) (lf 92919941079177)) (node (lf 8412670172895966150788) (lf 138551887888456) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16175128777) (lf 107764153450564) (lf 16175128777) (lf 16175128777))) (node (node (lf 92919001325703) (lf 3342673) (lf 1071953479344177188) (lf 92919001325703)) (node (lf 131403384938639) (lf 900827139937992756) (lf 131403384938639) (lf 131403384938639)) (node (lf 14966989007) (lf 6862999537914772619308) (lf 14966989007) (lf 14966989007)) (node (lf 62129856897071) (lf 108860241657907) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 12416393353) (lf 10201686040) (lf 7674737350748855124028) (lf 12416393353)) (node (lf 8120639541) (lf 1117002668079775816) (lf 8120639541) (lf 8120639541)) (node (lf 15101239497) (lf 9372081019704308629600) (lf 15101239497) (lf 15101239497)) (node (lf 16712114357) (lf 8781388844198808289288) (lf 16712114357) (lf 16712114357))) (node (node (lf 15101075615) (lf 1035911486507892760) (lf 15101075615) (lf 15101075615)) (node (lf 106115557073053) (lf 1144050654123114616) (lf 106115557073053) (lf 106115557073053)) (node (lf 9371954918371161129118) (lf 114357195898892) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 1148555360443547838) (lf 999889283538255884) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 1597575) (lf 3244331) (lf 999877191192526862) (lf 1597575)) (node (lf 3154485283) (lf 878297596391964716) (lf 3154485283) (lf 3154485283)) (node (lf 44535120453641) (lf 6346391613663047041048) (lf 44535120453641) (lf 44535120453641)) (node (lf 1080990369708572840) (lf 12013928576) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 148437156880390) (lf 3211615) (lf 8191246171619522560036) (lf 148437156880390)) (node (lf 132504104607917) (lf 864793392365174842) (lf 132504104607917) (lf 132504104607917)) (node (lf 1513271053890756680) (lf 9150485875051465343020) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 8855513644349823500462) (lf 1071986461069115443) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 6862900449933387776138) (lf 12080144436) (lf 8191246189211708604484) (lf 6862900449933387776138)) (node (lf 9150449853405299277976) (lf 1117009268907638868) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1794139) (lf 806229004821676040) (lf 1794139) (lf 1794139)) (node (lf 2039929) (lf 846751505326768136) (lf 2039929) (lf 2039929))) (node (node (lf 11208532131) (lf 864776899690758172) (lf 11208532131) (lf 11208532131)) (node (lf 4228341807) (lf 136349911810076) (lf 4228341807) (lf 4228341807)) (node (lf 15504023779) (lf 8590909452) (lf 15504023779) (lf 15504023779)) (node (lf 70926889525345) (lf 1062952873400696844) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 303109) (lf 3440955) (lf 7231970438291049119770) (lf 303109)) (node (lf 3020201997) (lf 1035935128222482476) (lf 3020201997) (lf 3020201997)) (node (lf 114912455598217) (lf 7379535384781250838556) (lf 114912455598217) (lf 114912455598217)) (node (lf 16846282987) (lf 1112518862949941308) (lf 16846282987) (lf 16846282987))) (node (node (lf 3556974611) (lf 3260781) (lf 936852088397889596) (lf 3556974611)) (node (lf 1466515) (lf 1144021520219095098) (lf 1466515) (lf 1466515)) (node (lf 1744981) (lf 7084387492795500675124) (lf 1744981) (lf 1744981)) (node (lf 16175177937) (lf 999873890375270408) (lf 16175177937) (lf 16175177937))) (node (node (lf 12684861595) (lf 15301959780) (lf 8781587036667273412678) (lf 12684861595)) (node (lf 35738222026797) (lf 1080987065200279648) (lf 35738222026797) (lf 35738222026797)) (node (lf 8389353501) (lf 1112518859460280328) (lf 8389353501) (lf 8389353501)) (node (lf 16980598971) (lf 8707863076682223829000) (lf 16980598971) (lf 16980598971))) (node (node (lf 99517413499043) (lf 1135014318951071772) (lf 99517413499043) (lf 99517413499043)) (node (lf 9371810785588751483038) (lf 138550008840236) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15369789637) (lf 806234503587856410) (lf 15369789637) (lf 15369789637)) (node (lf 3416479) (lf 1071971067906097164) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13355786375) (lf 3162439) (lf 8781541976481743814682) (lf 13355786375)) (node (lf 129754989961380) (lf 954870335063883822) (lf 129754989961380) (lf 129754989961380)) (node (lf 1679499) (lf 9298275991627431346204) (lf 1679499) (lf 1679499)) (node (lf 132507057823949) (lf 1071964471440556100) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1677910023) (lf 3375481) (lf 999913478297469008) (lf 1677910023)) (node (lf 1564857) (lf 1080971125838446656) (lf 1564857) (lf 1564857)) (node (lf 14430134423) (lf 9298276011418640646208) (lf 14430134423) (lf 14430134423)) (node (lf 1859795) (lf 792718205939564552) (lf 1859795) (lf 1859795))) (node (node (lf 12819095695) (lf 878294296514854936) (lf 1071978765695696990) (lf 12819095695)) (node (lf 68723570745373) (lf 1144039659006836836) (lf 68723570745373) (lf 68723570745373)) (node (lf 52232909938719) (lf 11811577868) (lf 52232909938719) (lf 52232909938719)) (node (lf 139105000128748) (lf 78073915621388) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 3154452519) (lf 1035914785042776094) (lf 3154452519) (lf 3154452519)) (node (lf 811075) (lf 123157785346106) (lf 811075) (lf 811075)) (node (lf 1892455) (lf 882795691481915428) (lf 1892455) (lf 1892455)) (node (lf 3162383) (lf 738668412804562958) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 286739) (lf 3440927) (lf 882783600880680974) (lf 286739)) (node (lf 11342766217) (lf 1008898684836642856) (lf 11342766217) (lf 11342766217)) (node (lf 12027736550504451858498) (lf 131956428636256) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15503794345) (lf 114361021104179) (lf 15503794345) (lf 15503794345))) (node (node (lf 900812293645844612) (lf 3408215) (lf 7674692301558441803812) (lf 900812293645844612)) (node (lf 1071953480082833550) (lf 1026919680415924276) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 16040714439) (lf 9297969755648862617644) (lf 16040714439) (lf 16040714439)) (node (lf 13503521126143666995246) (lf 999913478498795600) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 32437673631771) (lf 13087506460) (lf 891816088902877244) (lf 32437673631771)) (node (lf 3825541145) (lf 1144024265844047944) (lf 3825541145) (lf 3825541145)) (node (lf 14295834777) (lf 9372081032898448162936) (lf 14295834777) (lf 14295834777)) (node (lf 16443547861) (lf 891809492369981448) (lf 16443547861) (lf 16443547861))) (node (node (lf 15101075609) (lf 1116999920173121560) (lf 15101075609) (lf 15101075609)) (node (lf 139100905971885) (lf 94568200896536) (lf 139100905971885) (lf 139100905971885)) (node (lf 6510338129) (lf 122053777408012) (lf 6510338129) (lf 6510338129)) (node (lf 70927023841393) (lf 103365904662540) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 1335443) (lf 3440943) (lf 6936714446720102334490) (lf 1335443)) (node (lf 7181131821) (lf 878304193461829676) (lf 7181131821) (lf 7181131821)) (node (lf 114912455614661) (lf 6346436651858344083484) (lf 114912455614661) (lf 114912455614661)) (node (lf 1925227) (lf 882808893070671932) (lf 1925227) (lf 1925227))) (node (node (lf 783713206178758790) (lf 3514795) (lf 8191291207615796346916) (lf 783713206178758790)) (node (lf 1080961229026328744) (lf 963877535123947578) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1080987069898670284) (lf 9298167914032467279916) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 1974385) (lf 135805524770924) (lf 1974385) (lf 1974385))) (node (node (lf 8043618172539877081226) (lf 12886040640) (lf 8191291225207982391364) (lf 8043618172539877081226)) (node (lf 4228341787) (lf 1008923977362178134) (lf 4228341787) (lf 4228341787)) (node (lf 745499) (lf 846775145363636232) (lf 745499) (lf 745499)) (node (lf 2040053) (lf 8707745983091911983112) (lf 2040053) (lf 2040053))) (node (node (lf 29139809902627) (lf 954848892238331932) (lf 29139809902627) (lf 29139809902627)) (node (lf 8523341871) (lf 94569274638376) (lf 8523341871) (lf 8523341871)) (node (lf 8634112179769926238370) (lf 98418103009294) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 70926621089857) (lf 936856480001851404) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 13221568645) (lf 3277117) (lf 8707709964190497603610) (lf 13221568645)) (node (lf 7315234829) (lf 1116987274916986924) (lf 7315234829) (lf 7315234829)) (node (lf 1712329) (lf 9150449837458353291292) (lf 1712329) (lf 1712329)) (node (lf 68726792478821) (lf 135802303545404) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 3557007385) (lf 3211631) (lf 103365905219644) (lf 3557007385)) (node (lf 93091568025198314593337380) (lf 954868683447631936) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 696389) (lf 9371954894725486215220) (lf 696389) (lf 696389)) (node (lf 1085498367919390896) (lf 5682236760618164142088) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 52228882915351) (lf 16107266160) (lf 999907977518104646) (lf 52228882915351)) (node (lf 33539064504349) (lf 1117015865977405536) (lf 33539064504349) (lf 33539064504349)) (node (lf 8389304349) (lf 98415418540040) (lf 8389304349) (lf 8389304349)) (node (lf 16846250171) (lf 1062924287440945160) (lf 16846250171) (lf 16846250171))) (node (node (lf 125906229469349) (lf 878294296917508126) (lf 125906229469349) (lf 125906229469349)) (node (lf 1441222253865320504) (lf 131953073193006) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 125909316706469) (lf 891811142845382682) (lf 125909316706469) (lf 125909316706469)) (node (lf 3547567) (lf 122054381387788) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355901063) (lf 3539273) (lf 8781587012478017601562) (lf 13355901063)) (node (lf 7449468967) (lf 1080959577409585198) (lf 7449468967) (lf 7449468967)) (node (lf 1695883) (lf 6641602572536254922782) (lf 1695883) (lf 1695883)) (node (lf 139104127393965) (lf 107760730431556) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 5838725143) (lf 3473785) (lf 1062971569662165086) (lf 5838725143)) (node (lf 1564851) (lf 1135012667535679552) (lf 1564851) (lf 1564851)) (node (lf 122609976631447) (lf 9371954905720602493000) (lf 122609976631447) (lf 122609976631447)) (node (lf 2007157) (lf 7674539163777948139528) (lf 2007157) (lf 2007157))) (node (node (lf 122606218076311) (lf 810731505138958360) (lf 122606218076311) (lf 122606218076311)) (node (lf 106115557187765) (lf 1135033563021803622) (lf 106115557187765) (lf 106115557187765)) (node (lf 12913288357932669026334) (lf 103366105989132) (lf 12913288357932669026334) (lf 12913288357932669026334)) (node (lf 1139548161054703804) (lf 882790193923571724) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 11745419427) (lf 1116999920575774750) (lf 11745419427) (lf 11745419427)) (node (lf 1859779) (lf 109964048269376) (lf 1859779) (lf 1859779)) (node (lf 15504007367) (lf 891811143516471332) (lf 15504007367) (lf 15504007367)) (node (lf 3293455) (lf 936845489046421518) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1106053) (lf 3326245) (lf 8781541969884674048014) (lf 1106053)) (node (lf 101716168319113) (lf 1035935127954047016) (lf 101716168319113) (lf 101716168319113)) (node (lf 8486466157489772093634) (lf 126459138850916) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16711983305) (lf 122057804611678) (lf 16711983305) (lf 16711983305))) (node (node (lf 1171595) (lf 3539287) (lf 846766898489557028) (lf 1171595)) (node (lf 97318524526761) (lf 1080971125033140276) (lf 97318524526761) (lf 97318524526761)) (node (lf 16040714383) (lf 7379562415175108132908) (lf 16040714383) (lf 16040714383)) (node (lf 140203907735783) (lf 1071971067906097203) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 50029859659795) (lf 13087604776) (lf 936852085176664124) (lf 50029859659795)) (node (lf 12416622761) (lf 1008922877850550356) (lf 12416622761) (lf 12416622761)) (node (lf 16711950489) (lf 12013928567) (lf 16711950489) (lf 16711950489)) (node (lf 991351) (lf 1071953477465128968) (lf 991351) (lf 991351))) (node (node (lf 123158188507292) (lf 1144021517937393688) (lf 123158188507292) (lf 123158188507292)) (node (lf 9298023808194401697964) (lf 98966515908636) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15101321425) (lf 129750358917132) (lf 15101321425) (lf 15101321425)) (node (lf 70927023808609) (lf 122057602613260) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 1089541) (lf 3522869) (lf 8781388854094412939290) (lf 1089541)) (node (lf 7181131811) (lf 900827139401121836) (lf 7181131811) (lf 7181131811)) (node (lf 14027399367) (lf 7084324429206577840156) (lf 14027399367) (lf 14027399367)) (node (lf 8255299691) (lf 936852088599216188) (lf 8255299691) (lf 8255299691))) (node (node (lf 7600842271574514024582) (lf 3359079) (lf 8707863092075386617892) (lf 7600842271574514024582)) (node (lf 1466419) (lf 1035935129162006586) (lf 1466419) (lf 1466419)) (node (lf 5839167571) (lf 9150666019036560490540) (lf 5839167571) (lf 5839167571)) (node (lf 70926084186193) (lf 639585914816921608) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 237595) (lf 13423370312) (lf 8707863109667572662340) (lf 237595)) (node (lf 138001394393243) (lf 1117010364661170262) (lf 138001394393243) (lf 138001394393243)) (node (lf 14967070875) (lf 891787497708085256) (lf 14967070875) (lf 14967070875)) (node (lf 8523849851) (lf 8191246156226359771144) (lf 8523849851) (lf 8523849851))) (node (node (lf 55528894308389) (lf 1008913529384468508) (lf 55528894308389) (lf 55528894308389)) (node (lf 12953575583) (lf 102266124582956) (lf 12953575583) (lf 12953575583)) (node (lf 55531981545509) (lf 936826793187762190) (lf 55531981545509) (lf 55531981545509)) (node (lf 116061638510497148122693696) (lf 107760730013708) (lf 116061638510497148122693696) (lf 116061638510497148122693696)))) (node (node (node (lf 1006706695) (lf 3440961) (lf 7674728324857902694426) (lf 1006706695)) (node (lf 59927477723149) (lf 1144008871808360492) (lf 59927477723149) (lf 59927477723149)) (node (lf 745539) (lf 9371846795140289593372) (lf 745539) (lf 745539)) (node (lf 68726792429613) (lf 936856486645727300) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 10182836931263069306884) (lf 3375473) (lf 1062957276011003972) (lf 10182836931263069306884)) (node (lf 846777897163571364) (lf 1008911878976176192) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 134154714497220) (lf 9298113881832055013440) (lf 134154714497220) (lf 134154714497220)) (node (lf 2056437) (lf 7231763262812585050120) (lf 2056437) (lf 2056437))) (node (node (lf 52231030431759) (lf 16644595832) (lf 8707863116264642429008) (lf 52231030431759)) (node (lf 68723570860061) (lf 1144037459110920259) (lf 68723570860061) (lf 68723570860061)) (node (lf 1567320846086340636) (lf 78073311641612) (lf 1567320846086340636) (lf 1567320846086340636)) (node (lf 8389615725) (lf 96766552817676) (lf 8389615725) (lf 8389615725))) (node (node (lf 125906229436549) (lf 864777999202385950) (lf 125906229436549) (lf 125906229436549)) (node (lf 12953559225) (lf 109963242962996) (lf 12953559225) (lf 12953559225)) (node (lf 16443547845) (lf 1071955127940530202) (lf 16443547845) (lf 16443547845)) (node (lf 3227913) (lf 7231817309306648477710) (lf 3227913) (lf 3227913)))) (node (node (node (lf 22541666164743) (lf 3260747) (lf 8781713113267584204826) (lf 22541666164743)) (node (lf 61026049777679) (lf 1116999921649516590) (lf 61026049777679) (lf 61026049777679)) (node (lf 1794187) (lf 9371720695450234617886) (lf 1794187) (lf 1794187)) (node (lf 9298240007368015970476) (lf 999907980940656710) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 14429708439) (lf 3219847) (lf 129754184286316) (lf 14429708439)) (node (lf 1564823) (lf 954873081494143048) (lf 1564823) (lf 1564823)) (node (lf 16711868629) (lf 9372026969911710318676) (lf 16711868629) (lf 16711868629)) (node (lf 8121131061) (lf 693629117995892744) (lf 8121131061) (lf 8121131061))) (node (node (lf 122606218043535) (lf 900803497686532120) (lf 122606218043535) (lf 122606218043535)) (node (lf 103916399665325) (lf 1117024662070427760) (lf 103916399665325) (lf 103916399665325)) (node (lf 140202833862863) (lf 107760126033932) (lf 140202833862863) (lf 140202833862863)) (node (lf 70927023595583) (lf 1062934181702746124) (lf 70927023595583) (lf 70927023595583))) (node (node (lf 8486285992611741450374) (lf 878296496611885096) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 11953940559313576148996) (lf 138551351017536) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 131407143526599) (lf 999897534573559844) (lf 131407143526599) (lf 131407143526599)) (node (lf 3277077) (lf 96766553751566) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1597573) (lf 3457321) (lf 8781587005880947834894) (lf 1597573)) (node (lf 12416589993) (lf 1134999474403246120) (lf 12416589993) (lf 12416589993)) (node (lf 8486466157489704943750) (lf 139654083887216) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16174882985) (lf 130853695766579) (lf 16174882985) (lf 16174882985))) (node (node (lf 147337511141389) (lf 3277149) (lf 8707745998485074772004) (lf 147337511141389)) (node (lf 132503030849705) (lf 1135014320561684532) (lf 132503030849705) (lf 132503030849705)) (node (lf 1513271053890756680) (lf 9371810775139363586092) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 140203773485287) (lf 114361222824016) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 10404369013426501156891) (lf 11678081070) (lf 8781713131959281877052) (lf 10404369013426501156891)) (node (lf 12953526425) (lf 1035944475614822484) (lf 12953526425) (lf 12953526425)) (node (lf 1117015867253227672) (lf 98415417589768) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 2040055) (lf 7674692286165279014920) (lf 2040055) (lf 2040055))) (node (node (lf 2617548835) (lf 878296495806578716) (lf 2617548835) (lf 2617548835)) (node (lf 1564735) (lf 116558702215196) (lf 1564735) (lf 1564735)) (node (lf 1859683) (lf 130849870561292) (lf 1859683) (lf 1859683)) (node (lf 70927023611969) (lf 882808885621522444) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 4630585349) (lf 3473719) (lf 936845489851727898) (lf 4630585349)) (node (lf 1342130966965354530) (lf 1008900880973979692) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 13490512009) (lf 7084360458003596869660) (lf 13490512009) (lf 13490512009)) (node (lf 16040960235) (lf 999902483382517820) (lf 16040960235) (lf 16040960235))) (node (node (lf 10403111059) (lf 3539303) (lf 1062939680603734052) (lf 10403111059)) (node (lf 417811) (lf 1116999922454822970) (lf 417811) (lf 417811)) (node (lf 14430150867) (lf 9372062976718496792620) (lf 14430150867) (lf 14430150867)) (node (lf 132507192107185) (lf 846751500762972168) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 4093878285) (lf 14362894422) (lf 1062957272789778500) (lf 4093878285)) (node (lf 1126003273486450842) (lf 1144031966183538774) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 6510305365) (lf 1112503466297262088) (lf 6510305365) (lf 6510305365)) (node (lf 8255135803) (lf 8191291192222633558024) (lf 8255135803) (lf 8255135803))) (node (node (lf 88255274378863047984037892) (lf 1080971123422527516) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17114325179) (lf 125355869110316) (lf 17114325179) (lf 17114325179)) (node (lf 13134604257418382426180) (lf 999897533097164814) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3252619) (lf 1071965570347876364) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4764852231) (lf 3227973) (lf 882790197950447642) (lf 4764852231)) (node (lf 130304812884133) (lf 878304193596047406) (lf 130304812884133) (lf 130304812884133)) (node (lf 1695949) (lf 9371954881531346681884) (lf 1695949) (lf 1695949)) (node (lf 13429788191944845590572) (lf 1062957276212330564) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10182981059645553180676) (lf 3424627) (lf 999907980739330118) (lf 10182981059645553180676)) (node (lf 1098981675319574692) (lf 1026927930309902400) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 12618104419007622332438) (lf 9371954901322555981888) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2056439) (lf 8707502788712033533960) (lf 2056439) (lf 2056439))) (node (node (lf 12819095707) (lf 17046683715) (lf 1062963869859545168) (lf 12819095707)) (node (lf 35738221912093) (lf 1080989267981631588) (lf 35738221912093) (lf 35738221912093)) (node (lf 69825498701915) (lf 90163376324620) (lf 69825498701915) (lf 69825498701915)) (node (lf 8389566573) (lf 936826793187459084) (lf 8389566573) (lf 8389566573))) (node (node (lf 8412526037914533249156) (lf 963857191004717086) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1597507) (lf 131953475846196) (lf 1597507) (lf 1597507)) (node (lf 134706081079461) (lf 98418103189540) (lf 134706081079461) (lf 134706081079461)) (node (lf 3244301) (lf 7231862345302922264590) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9740205143286557491204) (lf 3211601) (lf 891809494249029668) (lf 9740205143286557491204)) (node (lf 131403519221927) (lf 1144021519413788718) (lf 131403519221927) (lf 131403519221927)) (node (lf 15906513101) (lf 6641611587432091074604) (lf 15906513101) (lf 15906513101)) (node (lf 62129856929895) (lf 1071965570347876403) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 3825410057) (lf 3441023) (lf 8191237177614407335996) (lf 3825410057)) (node (lf 9076653869361316282518) (lf 1008916280780783688) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 15101255833) (lf 9150666047623862812768) (lf 15101255833) (lf 15101255833)) (node (lf 7852564533) (lf 7305649318299359805448) (lf 7852564533) (lf 7852564533))) (node (node (lf 12953313437) (lf 1008889888743620632) (lf 12953313437) (lf 12953313437)) (node (lf 139100906021021) (lf 1144046255204073539) (lf 139100906021021) (lf 139100906021021)) (node (lf 140202699579551) (lf 108859637678092) (lf 140202699579551) (lf 140202699579551)) (node (lf 140204578824383) (lf 846766893925957644) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1333096278779019300) (lf 878300894658461736) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 8412670172896167502018) (lf 125357748158536) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16711999717) (lf 98417297588260) (lf 16711999717) (lf 16711999717)) (node (lf 3490073) (lf 8191201123528620867598) (lf 3490073) (lf 3490073)))))))
set_option maxRecDepth 524288 in
private def p43250 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2cdc1dc87210522255428291fd0f0e1d044a087a712b148063d3849d161547f623b846f0306160a59bc7cb031e2cda8f2c5f305fd2cde3e5818d12aa1424483893914eb034448547cb8e420a44357847908ee11bc01680292432166490f87cb0a2613ec2838ae9131a2cdc26287a906121c740748b830e821e1c3c182ef073e0f0c1df86a70bda29d455e86ed03ce0aec38682e3153220e41a287d10ffb21541e547cb8522484c90c921f0b321abc908872f0a1213f490087fd0f962b243d4920916151ff68fe87210d5e25cc8f287a9055a485c4c847cb8e421abc90d87a912e62b3c569830f0e3a03a425b81010ff21ff43e887cb111a207c26f82030816079c5708a610d420f0c3c4521ba4360ad2908c7210d5e2ba431687a917061d0438487870ece0f0c908521f8a2e255290cd219052148762118d38a437485c4ac5209a42e0ad2900c46f08ce00b401080190a2e142427e92090a26100420c893524023c4478784231e19486649787b31281485e3a0876704ba1daa90acae90f662d32909c2910d5e11bc23391ed889e47b2908c66d077e47de53a91f7149d47964b987a90f3a26444ca874107861e1a8f1c1f705fd0a46237846723ca0a444bbc44f0d9a12b2148d1e50522247c8f189768fff1f343ff497792ee2552906c57f02f547ce16187210e9a1bb24bbc9771229476e7d7824f2261290e21484271f5a093c8944977929e25dc00c80210c36290c048920d08ce00b4308840323e611bc302841b2422108c8ed5211812e3b6413a8f3aa3e7025c76b82751e61290e4bb861b0c0a1844282851123b60084237841b08ce00640168403011e47ca4bbc02108de186c302841b005a18442338019080647f44bb85050a22290c8ed4a8f85de1bb2521c097127a24e44a5894708160fcc8958275200928a651481b503662a3a514ca43036e28a2907cadd036a28c24bbd20112ed0b6616082d885bb0b0416e520d812e3d0c13a8edaa417080c40f87cb0ffa04028f2d1e5129d4826010801923e9481e3a08766a40b16742555203926a480603d8906a3ff1d6486b51fb848e09247cc51f784522af28f5d085049e3df28f2d1e523d547d622a808ea3d747ac8fa846f08ce00b40108019011625544a586110c36100c4a3841b126a3c3c205893d09ee24e41f98f0ca3eb11bc233802d004200644aa86110c3614142888403083647d28f5c46f08ce00b4010801912aa245430886050c36100c4a3894b083624d403d89070a0a144449e893908160fcc8684291852219f48f5894f0d761a6434e91f7122a47ec4aa89070c3647f603d8934a3f7252c4ae847708de119c0168021003247ec20d89550c22141428885170806160449a8947127a24e44a0856108160fcc89351fb8c3625528fbd1f712a947e622a8090a3ef184430d91f7122a251c4a5871b03d245ac45b87d1103247e41878906a3f308040d681b504c624628fbc02108de106c2338019005a100c282851123eb023c49a91f3928e252c49e893907e647c62058f28a3df042404851ed8b3a12a28f5d1e3052147a60da81fea3cf22dc47e8818a3c71b0c4a751df8f3e2b92599c24f164318cc32e429188ee11bc2338097005a008400c91e308420a4439181f5052a0ed41e183c123ca28645ba8ae516fa27a42ff91df08062d745a385170a1213f4048898916422ccc2c5807b07e615a479651e58c0a25528f1c94f12aa476e30d89348523025c147829123b6253a8f0c8fd1119477e3d5879f16f22df41e191dd8e821e128edc61112a90a4621086270c520a6c150894b003200ac0ee84210042023c1488914a3af476412391d6a3b33b1476084231d85475e75d824f1e090a460f4871b08ce108400c802d0806251c4978919061206d40ff8819052216843e8893d116e102c2f5429189ee141449c890707e601ec77e428f851e0bd414851d5834e07da3fbc8d10fed474e0af815b025a0b0c19e86df05fd0b5e16082d68ee31dc436b876ca3a30b0c3a3833ea39f0b0c19d51cd8e161dba8e5c3a3079e0b8c8ce8854a32f1174050919710e1472666f8d030f5e3412684cce11a121e4c68551c787721e1a8e2c4e908312316462885f91ca217a417c2f507b9138638e84e084f709ec171882f238723b441e441b87d6106a8e0cb87169a1e7c5744323863a0c8c0cc51bf812e02ca8dec8f510451efe04e87df0f7e217c1fb51bb8aaa46e63f091b791a2227a8dac3e10b7a0fda415c3e10b7a012c1fb47c38f8620aa8d9c63f08f546c636584ae90c7218c40ac8ab102946be29986eca35b12242458294a3570f0417f482591ee20928d4c0a72307460c41251a7891612b28d2c53708f545fe021917f0139468e110808ea3430c94112488f89ba1b4c447919f91f22372433c8f510cd467647e8838a33709ac35782aea333208c8cbc8f50fb5465602f80a6a327086c047519188fe1af424484aca31f0f143a09176a31b1f6c8c5c8f50fcd462608182fea30f23d44015185900a460e47b87e8a303232445587e2a2ff06fc8bec7df10272394409517b891602ca259c46508da12aa258c4b108be12ca8bcc4b709b945de39085790f0d074624b80b6838b07140e88034a2eb1c84350917383ea17ea8b8c5a10b8145be18082b903720d64167516d843e083417f516b8b4217a2394c7170e5132d638b871b1969) (q (ReplayFast.packedGroup 6 0x26643b685990e821c848e38787073e0efc1e283c30f9225b441c89730f5e26224b6ca030f5e286241cc0e5062620e438487670cda25943d78ab9245229ba4b2caa714c208a451848eb934e0e4454148398e2e23ac3d78aa714c220e456e48eb8e2e2ae45378b5d10730aec0f386f310711f264eb87af13d11db63a087210b32471c3c38783073e0efc1e283c30cfa1a5c5a887c914721db438689db01a627523e4c71712ca25cc4b6897b130e0c440f386f50e5a239c47587d10f9222dc42b916b0796260c1a186650ee11db65a880e514721c343b68a0901a627f23b6c70d0dde0c4c52d89a10eda06441c992411231268615c86ef01321d940a480cf06221c5c4d081e71071296e38b8a5b1502079c1d382bb1071484e47e88e693332664909522984522922909c291133725643d2892e903f236c40f499993322464148899b242640bc48f5213877229e4114892a94f3026450fc2c30e9a0d024ccc90713320e041c389f490730b8c41c87d111ce1cb24fac90b019e24924ccc2910772266418a83dd054e266a4ccc99b054e2664132499b92b21e844a7499980560064153866903be09822cfc9410b3e0a443d687a30f2e26644fa899b248a29e452a8389246927d650f89f514320e24907c66b0ee1266e14887a312b2266414887ad0b3e026401580190e82266c524838924261dc43b58149157219b438689bd03be2d7454a834f036e48ea5a8c70b14731aec3b3499b93320ee439087410f0a167c148899b0e161dac1c489189337266c35d8770933748bc1c48a390a96266a4ccc2910f621e5c3d6859f0e4e2bb45188ae515e619ac3a0876d0ece0e4c385851f241606522cfc291133248fc2cf8a6995e61ec45aa459f8522266457687410b3e283c56b87af168e0c4438b8a6915161c343b5876706860dec3328ab116820e84379924294d30d64913459f85222bb412180990f5a1ec45728a030b3e2a0c9138343069a4744553459f86221d04390871708ee11bc160870d0ece1924332920f15ba1bcc39688e90f8e22cc2e0859f0b421bb457086970f0a1e0c4fcc3c509c6160a4ccc29113f248ac4cc834324522b041b78a68958329e45aa878d16a129e63d18797171529a65008a690f462b04817822914f140be04b82a1247929a604b8ab107b208a491e8a6896f300ac01086970d3a07da500ca01168e1e8c5bc4a018f421eb45a849f9852226641a1838b070a0dd44fc902f1402489c540502f942640bc3cb897f019e2a2a817c995019e2a82509c9b50f2e2722500c72107721d043c2922715161eb49168a9493f30a444cc8375141e1eb43cb8a2307721d044fc4999848602640158019242625043d687a30f2e49248178a1f1402288c3b887410cca1dac0a481dd14261c344cc89fd06a6492e0dc923aa05f090c4a087ad0f461e5c9249213205e2b0456283b9247140be12189410f5a1e8c3cb9249249640bc1dc895924731c843b88741247140be1218099005600644e48b8b06a61dc433281dd16ce06d4817524b81320522924c47908ce2df45bc87710e8219d4384876aa48f2d1c3ca8b54a48b1eb43cb8b7d054e2952917c38b072648ba921c3cb10ae1f24475872c8fff04043ff88f085bf0b0416f5241924a24ac1a69226a47f1e5c3cc8ad6a47b1a7414749f99402286451187210f0a1a7411489f8a42702641619212a4770264817d02f02663dfa91cc6bb0f0948de40f88db11dd48d65be923114a948ce160831505b548c63358264a45f28c43d88a3ca45b1a741148a5aa457283c3d18a1ea453489c54eca8b0f462a72913c3110e2e0ae437b81b3244b1cb41679223a41223a2576caed16a21e9456b4aed8f461ec4576470f8e421c3a910c6e10ecd482e1e2920aa43f1c343b5521b8e821daa90cc3cb0f971f2c080521387660cea908c1ad05b948360728b0aa417026404b80f72419224e44988bd91b622f2904c8f91065480e3a68786a3c71f4441c82e2903b215c476881c966f23f445b47fb805600843c287870d3a1a5c27591e28f971fec476885685230a4448a470f87721d048fe878685230a4438789550f962cda5c1c7b30f362bca59bc92f0f3a25723e5c7cb0a2e25743cd894094eb29a451e822915611f2e4ae89070f3625042848939031a29d2387c2910d5e11e423387cb07722cdc3878b8312aa2504399872f0c2e1e9c1ee895907121d0433a876697071c3c9048b370f960a444aa86af0e66182c30b89410f4e0ee423c846707b22e0c14c86750ee225625c1c72108f211bc01580210d4e07dc3c487851706480637282fe96170c3c905470fa4122cdc3e5921305221c3c4a0873323f20ee404c87a724061d343a0899116164804560807b24323bbc19683d91e3d480e3d3873323f20ee439087870f0a484490d847908de1abc3539203243209fc5c182fea43300ac00c83dd120e256449a8385071201ec49281d9123206cc7804b83805200842758b82a407480c69e5211804211bc016872107721e1c8e287850e5e1ccc8fc8467003217fc2f685f30806484490c921b1ce6395c2128934a437127449a521988ce006401684031a6234e469e84231269484601480210dda0bfc2718b8382ca03e2387d1f90e421abc5a68523131a1494315862d160e1e9c38784bf0b4e127403d8b831a7a1d0437651f9804200648fc52098f96) (ReplayFast.packedGroup 6 0x1d04592847908ce1dac3b38675071e0e4c54c80d5138125fe3a087210f0e1bc417785ed0dd925963a086230e02142427e84c513121d9a2a5c79d0f5e0e7c0c1847908de119c016802100322e1c310860d0a2e142427e861908062c3c20d86a316e226545958b3d16ce1c6c2d086fd096e102c07483f309be44ac44686b10fa222c42df439f8a960e7c4d0802108de060c2a5839f12ca1c7c38086210c1a106c0168479005618642d784670032100c507809712fe1a9c1e181ed0516085411082970cea253c4e289b5147a1ecc51849c595921ecc57e49b5a3ae290c8ed8a09084a0924852439f8a96060c1cf861913ea2dd44e289b493eb060c1cf86190a9627144da89f4938b11e423780970e420ee48ee89c513d307b414e828a873f152c4a7839f07120e141ba83431402280c4aa87ad15622a2c5a082bb0dee27a2507c46f08ce113c2544a099f8a091c8584a03949e1eb451e4a0183060e7c2a5846708f20e2433a838508de18842548019005607844928947123224d40dc86531282127485849fd804200644fcc109011927d65c3879b1699276e15c86f713b527b62748582933704240ca47fb83da0a2a2a5c1830c3a0e7c1a1899b0dde1c2c38687fb07120e2c2a58615124a251c48c82b913d306e44ed47fb830618743fd454b969a2c942a589c093b71c5c18392249337060c30e89db0e42266a4edc1830c3a276c4cdc99b12a9276e01684790056060c30a86090b5e276c4bfc7410f0a25fc54749db8e8228e24bfc74108ee11bc37889f90f0925b61e1869d03da0a521cfc39f03060b0418b896c92b31b8c3b5439f830611e423b846f08ce025c016802b005225641cf861d12fe1c0438f860d0c3a1d043b48989098a138c4eac7870de226f61e186a6873f25544ed8183073e259418e802b003226d44ea83b907ba0a8c0f089bc93b7060c1cf8965063a00ac00c8b75136a0ee41ee82a3137a276c0f0496592ca2d1c5ba87b115c9259690a89650f5a2b5a4dec39f013247440c189bd13b625544eac18308f211bc4da89650f5a1c843a089d515ad276e0c1847908de2d1c5ba87b1136a2b94390874113ab0c741dc878507ba0a744e2c6030d4d26f64e289bd0f5a1ec44ea8ae5063a0f741dc89b4937b119c23c8675157a2a645b08a4f137a2dd24eac9c512ca1eb455c8ae514920a741148a6e938b119c23c867515622a2c5a38b41147a26f60dc834d0ca6424a4b2c7af0f622d1a1cfc09923a2060c1cf8915137a0a7c15291f712ca1ec453a49bd830625641cf8915137a00ac00c89c505ea48c417382250c2a07824e2d239073d1fee4aa87fb128126f6084851f2416066248ac31d0772159615483dc873f25640c1839f0aca062430f85248acb0e7c04c91d10aca24543b8439f873e47024acc099029225624dad2470f5a1e5c5be49a193422b5c4da8b5493432e0c8ef8b7c92ff25044ae879b129d2566385809923a2256490d897e93131c8430e860d0c3216bc33a86ed05de0bc43c286a7052e0a2a4bfc18312fe4704288861d1342262456b89b58f3a2d1a4bfc1830aca144430e89a113122a2c4da80cf12fd268655089c9019e26524c4c79b13122a5406789bc8acb0c7423b846f01322d3455e8a9913822e1c1a7879b16ea0aa41ee83b713da161c2b2810f20992566385895903061dac3b88741122b284c48a8a8b0f2e2a8248ac09923a200ac00c89150f5a1e5c5be8ac505521994335834f246a07849258b66922b02648e8802b00322ac45aa834f0f2a24524c8c6a70c0619d24acd21b073d24565a386650cd607845a0924b147920de38b86f522f21cb4909888c8edb07fc171919d10310a4638682dc8307060c3b6894083070a440c187fb8f6224ba387c15905c6470c407439fa47e29a20c1c39f122a1db4148897b0312060c1a1838912161c3c27c8991106e24920c1c39f0306062408589150eda0a444ac89b514261eb41dc8741137a1fec3b54959873e24543b6829112b21c3e387899b92821e5c4ae4959873e24544bd876d052213e43b8899112b225043d6894e9323283c2a58a0892b300ac00c86650cd6077c5148143247524563b6839f05222bb45008ac1063e1c841dc891512b2264408281830ff6266c17f82c10dd62a7426b89a093371db41488a0115820e7c576831f0772060c3fd891512b240bc390847708de00ac01081f716f21e242c184f90bfa266c54e89a181aa24e24cdc02b003248cc16e838103b926461dc8721063e04144c891fd0f0e1e243728b7905fd2646233802d003213e4281840092b326d43d189c4922b0a443b68aed03120e7a3fdc72108ee11bc36b86dd0f0e1fec2c14837a44e24623ffc3bf14f11f3e3e788368edb0e7c27f85150a160a442cc8185031e266c3b68717122a244449e892f127224d418880ef096e1e6437a895d0e5a1bc447386970fa2252c446840b09bd1db649787af129d1bc639087410f05167e5958799159d0e7e148859f073e1db4378878d12b11bc64c883130e2e288c5c587a50de22bcc4d0850709e62c3c59e807b01d21ffc39649a1831a2cac5c5854f139126464c8878d13291db6483859f0eda26660c6897b13e9260e37a872c92f70b041c2831512db1c3416d48eb8f2a257241cc09901a21f240a489a68f93034406988ea8edb24bc1cf82910f3225721cfc2910b3e))) (q (ReplayFast.packedGroup 6 0x213647b884c9373208c47a884a936b16442aa49b3a37a2302427c8d1109d1f9642987e4913723dc44d49af865a41a24d3c09700c202c24d0c0390139266639287210b152656231845f13231c943908580931b119422f85f10d861a9a25ac13309691cc639886ec930f00e4040480991a220224c1c067086a106a4bfc1ad04c525ce4a5809c92db096415549658ec2095c0a2865d2302027a4aec65d12ab241c450494f858e0b1401a494ba302197249ec5f10866106a49cc1690b051f4602287d0926b058c0b382fe925f07a48b5491f80820284488d1810cb5241e45588c88b13014420245858b1211ac2c2469b88da11d42c146958d361a5423d49058e420efc90147878e421e1a1bbc2c306ee0b6a47ec04f0896101247dc2c106320b6a19dc2c3067523c60d0917e91d71f94319885310f721ec22e48b783ca21fa446c04510bb027442ac4a1108b1f94429888686770ef419d47ff86420ee41ee47d791ca1f5a3f3c8f711851dee30e852286670aec08783328b870aec199459f8a62054c08e44b58176047223bc7cd0139079647b885c80bb079402e891083cb026482280971fee054c0a681511c523e7471284770276242c0c5818d120e24bc18583cf10ae215447688fd107a23ec17181e504da247c147828b0cfa0f0c3bd895c88ef241404c9045012e3fdc0a990f302963e7423b846f096a161c2c187ff1256010404d87e50fb6214c47a887b0fce167c8ca85c28b3f04642cf47fb8d8212a202ec4b50296025c7fb8e291f3a38943fd817d02fe24bc483830b108a3c644fe844b21b6011402e48458ff605f4483817f125e0c2c25a814b012e3fdc7148f9d1c4a00e402ec05d11ea1f6c04d405d8fce017241cc11d1067461c3ed47d18fa2026a3fdc4b512151f461fa87cd8fca214c432405d814a02a402e805b23951f2609d809a8f8f21ac47287ea8b8713a4872459f846a117225ac099208a04ec7ce439f80be027c152d18d014900b647e8844805300b449a81830c3e00a20c2c3c1051500b60c180290c3a25541cf802d06260c34497818f120d00b61cf87cd13321f3425a8029030600b456786f50e2e185456e83f30e5a23a43e388b30c122b842d085bf0c921f243b8402d873e16742cc8185096a0064233802d0842100401481830f321f442cf888d11d21f1c41988b30b8620e4152861516cd0a9637a84210c3a11e4237809707e618245b885a10b7e192415286cf0ff61ab241cc42108de008441c45c38f32108423780210b8620e6304841a8b870bdc17386f50e4a13c436d86e30ece1854324866b16ce29541f9916f0b86484455047d18b321c94210846f00421d043c386f105ee1a5c20d84f10db628e23e6c39f030a13fc4834185830612d4014861d084214841cf818f084212d40c180290c3a148438b839f0fa22b4c56786f50c122b84396840b11e21f3444a8989030a275a3e8c421096a060c014861d0a420e7c3cc88eb11ce1f4445b8839127206144f849398e2e025c3a0896d231e18244e989df0a96279c3b3840b03d61c242f585a113c523ae38b888d0e821cb437786f30dea1d9c3328b18911b1c5c4c18b2a9073223438b8609127224f44a5840b1311152e35d85990de112d60c180290c3a0e7c385850b0a0e13cc30a8467003200b42018955126a24f448389470e2e0c4c07486f30e5a239c3e8888d09ae12d426f840b0c12252a152c2a9054a0854110854b107226d45648799160d20e65188799149d152e41c8b0e8053253c1cf818308f211bc23380970052152c284870b12ca23aa4b7c3b513d12596390874107721dac3b389e923ba0e244c8454b80520e7c2a587210e8216648e3454b8306152c30c88eb91d6255241cc9b514a9152e0c18029073e06342a58795031e2cac4e480d11329152e0c6847908de25cc351883912f6259431084fd12fe25bc58c8b2b15ee152c589497f88de11e4351818d137226ac4e4854b136525be06880d512dd25965928965138125ce0c6860d164a27040c7896581a2263241cc5170a2a188a2a5c46f005a008426c841f08ce0064203818d0842188c28b897b1072102c342854a90732a4c58e80d3130d152e04c8fbf2256419c1f98133135d00a62a5839f030611e42378467005a008400c802913ae463c579879515d21884306850909fa1864564841908022b843518acf15a62b74205868507e644aa014c54b073e060c23c847708de119c04b802d005600a40108019029620e457486210c1a142427e8619159210642008ae1159e2b4c4b28add08162bcc2c583f30ad2449a41cc54b073e060c23c84670f2a2bcc3a088390e16142c3b5876712e616644d086030cea0e3c1c98a83019e269a41cc7410e4211e423b8467005a00a4567883915a61314077897f0ab620dc1838a830e1a1dac3b3838f0cea0b044eac5c50dd925fe5678839005a00a423b84c50e4e26844bf860f0e1a148454180d50316269a41cc4ff107225ca4c4c0ef096e137a2a5c39f03061ebc2a589890c0627524c4c9890c1e27562cc89a18e821c8423c846f13a9262623c847708de119c04b802d005600a401089650c1a26248e285f10de126263a089890db61c2c3868a991342271639085750f0e0bdc27849a1964a148406a818b138126263a0847908ce2624285898d0ed61d9c33a838f07262a6406789c09313) (q (ReplayFast.packedGroup 6 0x27b441f83e121fa286432f9215098e05042ab52158b6221642198017080927b62938529222216644f648c9a2262d843ed91e710ce1f8c48388c9049e1abc1f1805f107e149c2949111222e1d6432f90c70b62166490d85831e3e13641108411242a105290dc05f0fb6219c8c586af16a209ac90d92258b32160a90dce371c76136420884150842179c353862309c61cbc4f451e78926123c8f34b61a2262d8446452158bce1084313521384420aca908c2750475482e09d91130c66470a901c6ad0b0a179c8fec4d9082947de24a849123cf444488388f98a5223e28efc52910f5474e88987db23a6431a8ebc52f023d474e0a5918b1706475c09d904b0c66474a8ebc14b2316475c5c151dd8eb2155a8ebc63323ad2326889824f1192178e0a085cf80820282265c5cf0bc61bb225ec4cf07f102f626584db017a12f2464d113049e18cc4644103820624f22a3c7e710e2151c32e51db91a61a3a8ebc14b2386412c8e9ce371c7605840af815b222224f4294883f07c20f8c87e9107009e019c21a808ea387461c29791c302394746294883ea38f131c2a951c5a30e14bc09091c3802220fa8e0c52f13f9467e2268092a33b179c3b9868ca2f70ca411f4af787a62bda8bccf1f22e700e404d516f850a46fa8b5d16d05654136319883ea05f123c5c5c5f10d4d2e1e298883897073c7c5bec05701492de657b808a96eb093c4d045c98b922dc62f685ae96cf0a1424b80b496c34454358911696bb015c5aac275014d2d4602b80a695db124403680b695a71d341df833c9493054c2cf80090149277e2f8843d083527262f8841a931301b442c493d8416087417f492f892201b4058490380ae1f6c8c580a691f30f8c41f48f7814e002c11d48f580722b4a476c09923a51efe02287be9073010441c48e587c22bb2471c49313bd238638e898891bf1c6c49748dd891a471246dc71b22d517ae38d85ea8bd31c6c2f443f587c20fd21fcc3e107f10fde1f083f689bb1c7426e48cd8e3a45e2395c7170e551cb638b872c89bf1c7426f47798e321de220ac3e30829103e1f1840e88270f8c20942cf85720b3a208c3e3082122be16189c890f312545244859891e24f2410c8591041200642c880090a723b443c483b91da20ea3e2c8530f8920b6429882c902f214c40b480d90a620323f8c8530fe121c647b8870802b23dc00a4895915e225245ac8db116922ce47c88dc915723e445948a59156240a428c8ab10a11ef647287bc90d72394435487591ea21d241fc8f5107d1ee647a87b8911723d4466488991ea2292369c8e30da521e646f86d290ef238436944bd911612f243ac8890979117643b845c90e721d422e487190e61172420c87908b920fe438845c85c72104171483d907e0b8a41dc83d05c51eee41d82e2802b1eec00a47c58f8a00523e0c7c100291ef63de80148f731ee400a4b4d809e100a47ec3e911f92d1e39091dc8b130fa42c44b418e42471a095c0990255049e04c8126825b0264096412f813204ba20fc3eb083d105e1f58416815f025c05741d1812e074205bc097016d1e0e390878286830b0c1a0433f85860cfa3c5c7210f151e1639087848253026409444c587da1312200c3e908011e263908788818b0b1c06242db85820b6a59ec72322e517ee39185fa96571bfc8b7441d87d6107220cc3eb083116be1f785ae87ff0fa41ff440787d2101a202c3e90809100e1f4840283570b140d540b5812e02d2058c09701612c9604b917a89e31c9427840b3892e02ca468c48b134d22a646888a8907304cc05d883901412c760f287d49633057c0ad82fe962712344f64b0f84fa4752583c27d05fd234e45588d28baf171c2eb86ec95fb1dd434841af835e035a3eec8f70fb92bde1ed8adc954f11545534af380be0f8c3ea87e910d201fc04080a5014e104407483ad03ce2b4a576c04504aa16f43df47dd8fba2b92574c7d50fd201fc05280fb0296064a56ec06315b92b96127809c95c30f4c14182b295bb019417f4ad78c621a42569c98700fe1db6187876c959f16c43304ac9a3ce07fa562c8c50cb52b06211804515732ae42514abd80722af23ecc8530fb12af65588ab990fe298404d4ab1884e128a553c109012b0884049c093002e0252550c7610aa92a7602c89869533113c2914a9585c61b4c8cf883a83c7086417f41db83c600740ed40b3812e01ac14380b2952705b417f4a8f801e0482545c22305fd210e17188591085201647b8804950718b431585a70bf52a06380876894f3013410d81e294eb0fa423e84009493025c29b8173149129a63ea8a6191ee1f7252dc597095129561f480510805293e3ac9104913f227c4688860949304a401180b09487051409e8f74947b1d2c3c349f5920a1aa2411c9f5104528e61e1828c9463176c0ef4a2982120662511c7610cb922ee47688ba9433286488948c98fc622ac464865d14331d6488b48dd91ba1b4a509c121001e08fa507c02503b920464578810941316c432d48c3913621fa042c8c311ee21fa041c0850002020a501c04100763b0a500c0dd0feb23943fa49fd81760482401c80313eb23d442d489191da22424f8c1ed05190cf6161833c93d3191c32286ec93cf0fa4027844b0805278e018847a93bf1e042c349d7809a041c10b809493a71c2c37649c98e8e0cf24e0c3ef0dd9) (ReplayFast.packedGroup 6 0x2843f2806d2541479e03691e710b244528f3c8c909023e8c01c863923ce124403691bf04d648cc09888c904b6423c94dc1a125354a5e3ed80a0a3ef02f478f8fa3007248cc09888c91ffa4a9405091150fb6462c94b90c6a3cf098402885e122d710cc2014b838842479a05ed2611e3e3e8c01c92330262232471b8e3b220e01648fb91150c7e02f47fe8497170643f421280a10fb61f7c43387d710be0fdc2d8916b04c22a7403f81f901f61aec95486a70c4e189414482870e661404397893505fe01a407c801b005e0b6c0ef52a98bce104a8b5c8c91c6e38ec35f8b67050a05fc0b3816322d52e0e8fb9115220e02f47fe926117063c7a953c0510bc2101a5c1c097119218fc24b83e9090211ec2938fa3007248cc09880a10fc246dc5c1826100a2178420386bb098e4a6694c867097071f6c43388c90902125c31f80590d7e0a148b786a7002e179c2e984130842100a05ec8c90c7e0f8c78f8fa3007248cc09880a10fb61f7c3f08a610fca462c43387d710be46dc8ca8b831c6a09ac86390fd0d7e0fa424085d30ce21d5405e8f1f00b238dc71d86a70d52179c3a08413084217b48f3d26f07fd02f643388c90c7e04c423792430aae479c2aa863b0c7a02f28fbd0c7026248cc78f8fa3254a3ff4883863900b20f8c93080391192096c84781a101421f8c3ed91f70f861ee441f823f0476046c135904b02ba02d28fbd1f70fb54a9601c8b5d231a028293fc3bf0e9a1e2a930cfa324c243f493f90c693ab17444ea52a18c724a82951c3c30f094a861f583e1087a23748ef9110a50f10f446e48b58b8222d443b527fa46604c478f803901421f941f088c924fe441c9508ffd250e24bc88a816902ba18e4888904b0a6221ea950d27f220e48cc0988f1f007202843ed918b253f23245ae9115252f18fc35f848f0be21a9c949c26b16a149fe91981311e3e00e405087df10be1f5c3ed8867231629844648e371c7610941fb85b11c6a3ff4364929f1c73117c23686749c6b3c7c01c842507ee016471a8e39232a09c493f8a9d00fe104c5c1827504da07f446f80e5107b22f441e5261a18e3e8c9499297211e068478f8039246604c4464926108da18bc31f911525423ff4036892f237e052c0b4815d04d64444825823b0a6202ec41488090239498646484812546445435f9260a5473e8c9499297211e068478f8039246604c49508ffd092201b4058815d02914a8631c8275253702848cc823aa527431c46481312466441c9498ffd1c6e38ec94d846d253f1b2494f821f041a24d405880b500d20a0417f529f856a0abc1e9817f07b609f494ec0b100d20bfa94dd26311914a4e24085d325254a663aa8556a52f014446484810bc24a562248402a5273c7c01c80a10fb6462c8ca8275222a431c948c63f251f1afc33a526b90121172932c63f0d7619d2919d26b1ffa4994919928da18e0134030821323e949969328fa2a46748cc863528b892a161a943cb670d7e0a140bf82b0a46749ac7fe8f1f1f464a1c87e80450486232471b8e3b2466441c036892f092246fc0bf816702c609f417f82110d920ad2919c8c900b2109494588690826179c36482150baa189415a81db0e0e48ca945c1e52513133c1fa52879f46499412190c700a2232424085e1080e38dc71d9285a4c64a06321864124df134c26a86eca4d73e8c93590fd24de091c46482431c6e38ec847928116f2431a941c52f02412de602686bf04260abc57082b504fe46245bc5281826245e45308f1f211e232431f82431c6a38e486386bf24fe441c24785f1042a1754351862503b619cc3a087070ed549fe022842515e549be7d1926f24c949f62948552a313041c8c4527b8fca026a93cc42113f149de433885aa4eb01142128a9d24e706d41fb5271809a17540ee526fa22a028c1218131119209d486392690426013436485d5055e0ad40ee83d3034e0a52936c6c90baa19d2935cfa3119249ac932863f0902090c2f086750d7e431a935d115218e3e8c4648481048604c41238275211e01442f0840724d2084c47dc1dd03b6009438988fb011549a678f890322f1499e385876aa4cb091c847526389021b24930c5d30ce9497e10d808aa2270124889525d886a019c04648c991923e8a92dc0bb026e0472439c5bd01760f8431981a108ba21ec4398809102e217c08e81c101aa0fe2078c0f101ea00d292cd18b0149495e40487ed014949560fc82b2a4a702ac928d1830475493e25e864f0aad4936011808ca497068411d52498be2105a923c85b0a5e20fa922c87b0fd220343e291c10462029a8d2c4932349490e293852908f6124c8885241898e112c200523f80ce00d2504ca09080548f62748416a477164488b52398fd2029a91ac013047548c631981a1245f1f1443d522d8c6621c258ecb1d07ed48ae4338410a453042404948798a5e14a482588792221489e00b80b0a43714a490aca190475482e2638400a3a72b7404551138cb6231425e4b61834216f411d89b39366196a50cc82d10f52326889824f0bc623240a587db23a63ff40ae920b209523265b088c916ce431a464d113049e23242f145c983521722464d1130c66232205ec0570cfa38d471c8493091e44448838563082a07ac2f480bd09a227b645988b891931f848db87e3120e1f6c7fe8b612226093c8f388c9220e)))) (q (q (ReplayFast.packedGroup 6 0x4d2613580b4a68f01643ed87df2316219c3eb8b51014a104403f808104da09c40778563061e1c3a443c7f1110d4d1641f887ca68702ec2979230902f205c46553418fb2221a478c24711e14cfe457812ea67b178412d8407250219d20dfc1a1037d4cee435888085570aac88a5339892a160a155c06b05554cde3f3865aa66b00e4999c65b2663460404e532f908a0272996c52f10e14cae2499224a65305a45b3528b82d24a2a155cb67050a24d41ed821105554c9e44b84dc9047012c41191b4a64b008c04853238c7e1aa2990c7f110f51a7e34f847aa3b7476c420526ba4d6048298fc63310f62034416930a90c7218c0df427b874e09ea0bbc17701614c2e985811c8b9714d429985caa63b14d423d531b809616f41fc531980be029298bc4ed08314c56296852b007e1094208807f01d20fd41fb8411082613342d0888ea627115404951e7889a479a988c4d908314c3e319823aa58704b49618128a61b086c0ef443f80ce0fac21f88dca5eb019c97a530b801e08ea984c5dd10b64c1e8c593048e570c1c395530584ea4652981c82307ed4c0621e89c8a5ff01b4943c3eb250d4bf61e482b2a5f709d48d488c8a51307942eec049251114e629d85390b97172c2ee86eca5f346dc22e52f79192460c8ca52f588822722979c7e501412a2e1078a8aa5e318cc32f44c1a5021302583c0b1160e46fa977c4c50dd94bb60bb817905fd2c1e1e08b06a5d71f545309172a5d31f9404e52e78802100c2e3926ea5cb0b240e052e385fe1ccc31652e1839200d296fc5db0b1106be0d787b8a5bb18e411d52db892e02c2947c06900d60bfa549c481251d05c60b88a92959307a456488dea5b31c1c39982d8a5af00940ef52d5a3c6206410152d393d24692968c6a90bfa1ab2967c633049e08fc8cc809e912f210c44b52cd80e20bfa965c4e309894b26052918d01354b1e05c812ea58b18fc8d2c09923494b0e1de88aea51f178494752c180ae01fa883d10701354afe0228ae49393123c4e452bd8b2215423e0c7c30f8102f62f88626812b02f40848094a5571f3425e529b8fee1f82863c5f50839025605e929b012a431a950c3e125414a7e0a98838a3cf12048f3529b88aa02f292fc04d24bd02a60a980a8a4e30ed41ee521182d212544d3516f892e02cc49a89a6a22b125c8b75111813a441e3e683f6a1fb1904376508f817604cc2cf504b88263e8e1358f1f8bce1a9a71dc7550aa138de12388c893bf2094464c6390342484205ecfa31e3e4a6c4ef80bd218d21e63f2887a817b02f443c9107125e44440ae904b0276243243cce3b1c6e232436492af222a00e41f1908f21fa109443c508f9c7638dc46486c9255e44541f192b72556423a934c5b107ed45e61f4848108f53ff631c887093bf4a6c7d18ffd218e277c8838f1f253e1fa4530814122f138d68c58b5493bf49a484788c91c6a3c7c1f484810ba649c420183ff048e445400c84c7134218fc3f08141236e277a934cf1f119206b495b90fd084a49a295bc481256d4aee1358b8b8c7e123c35d8b8aa57300bc0ee52b78bc2295271ace3521f94ad626c8410a5671f1c8ca529b887a4a6a888c06d0922232471b8e3b0d9245bc49791bf222a059c0b4816302ba09ac13e863922da444482589350a620f6c42082b50f86090c12d823b0342423a958c9a114d2261a956c5390dd94a6e7d18f1f119238dc71d929b1ffa112487e92ad0d76431c957cb67050a02cc0b38163126a45b41ed82b2917316840f485e90dfa22e445585c0a55b441c1f184210072445443cc87910b64a22955c24710f21f6c2f152a9877622ba43cc0bd10f24a9631c883ea51f18fc12d928ea537441c2108fa3089243f49348e359e3e4a6c12389a10fb61f7c53088670fae217c71a52a18282133c3e8529b8fd21fac530929983ca1f5c93ad275134149a6464908f0baa49a41358275222a18fc35d90c704b608540ed926d0ce6117c386876b0e821aa2934cf1f00b200e45a892690fd21fac0f287d707ea034403f528d82a60292938cf1f24c3091c921c9a124671f6c47dd18b16b913061f48403080211ec2e585dd098214d437640bd9f4648cc47d8ffd017a49c449740bd817a23ec7fe8fa3246604c4883924321fa011405087e30fca1f0c9309115092e269c938c14b02d205748888b87209549861f180bd246618e443d926104d608ec0d0928d211d498605e8061237e02bc24a815d222214c4825525d88960232921c0bd009e23ec7fe924180c211344fc48f78fc61f6c3e1918b11ed48ee027810924b9479e2e98b4c91f73e8c05e92330262232471b8e3b218e23ec87e804501421f7c42f91e7222a1afc1108ae124820acc13f91892475490605e81892477024c210928896f3096c5bc51e7a46604c402280a10fc61f0c05e90c7119218e413a923b0476423c0ce825b042649c247dc8c91f4602f447d908f2476445491981311f46232405e88fb211e010c05087e1236e18fc027848107d249040a48099234a490c8f39110a4a31ee494b523b8c7209d491d48fb809e120412d85e1042623ec203523ba46604c4021929aa3ef494405349d387d6120421985d308f6106c20c83ff0ce217bc25f874513a5479e91d855293bf1aec9219298817b498478f8fa3017a47dc248806d23ce43f495089df22294a8691981310072) (q (ReplayFast.packedGroup 6 0x21f4440918b0fae029403e814b01f60642a40c057094651fe9a08080a8fb010ca3dc24701392c960308b24a8f31fa4a3bca61269d51d62ca913e88b3115c008845928de0cb4a39c80b28e31f0c11f546f865a04f4090546d817e056c094546b80da272208ec13b023951a68dc809ea84718e4a1145df8bbe17343765467908a4d3aa32c491110a21f446988890ade15ac0a584d9016e107c13585e70d25518e0c0892ea8c3163c252535988c64d62a2fc04f080951763b086311295516e2ee88b726d1516615d83a91085515e0f494558b4217aaa29c6b30949278e04c853b066e278aa06c6c708fe12b2514c59d1451295623e8a548c6f18c431b88b4a097017c8c588672096029a404c633049a0cb422e884110121f0c090800f27394d262cb940c823f461c8de811f0472052c9a45451810a196aa27c03f08520fd2a26c04507e9512e23e842f07fd5126433918b00be4ed4052944789b24f2aa22c4370955510e02c8412913f0fd444f8550a8831754339543f82ba24ba93dc55524f6228aa1ed2cd28771ccc9a98522a8734f1c050543787d610c446e543580da50ce1f588dca8630f5410882b4a85f4f1c04f427b84f608faa16c43314a950ae07788cca18f01c486352cd80de4b3255cc041157150a61e2812ea84f29243ed5425890a121c27854238eea1a32a10c8f30e59507e09c8a48a6ab4d5403f541d80b2109403f5237a46e1cb2a0dc8830941215642a809aa833168454a541780da124420c5249891e4922a0ac72d115623a2a09c1b5036e0db24f1c9e30259504621484a0a81f005c96b540d890e12aaa05c02f03bd50261a38bd4a80f054c5be540584a20282a01c57927df0f143c447178e2e0c4c072883a998f1adc8674bbd977a12745dd44078996101a619cbdf17e60d145f5440780a2101a1b1c35f06c60d4c663435b86b632246198345186d32261ad8349069e322292cc05724b20202648c0bb00824fbc0904c35a7fe02946aa435b986a321c1ad8c90a8030b346ef53ff9ab636340a98d54a7fb32549fe824b048a3e229fec24d192b4ff464e8c8f068a32529fed3fd19220d4464453fd86960d7464353fb916e12829fcc429007e01fa9fbc045013936d602b80591b694fd601f803d1bd14fce43e84a29493461c8c58a48a7e3015c02f8ec2a20f011488353ef90121f8405053ed84ae095483d53eba1960944842481d8746079c40e47cf8f9e1b4a9f4c1e723954f9e02f80aaa7cb158467853e3a25e054c80353e1916e128a395c6f70e5511de022847707e94f7e23a846b27bb1c8c39086a2a7b7017c02b8f0ea7b3015c04053d780de106a9eac0a90b3f46142cf53d39b82465473e53d195ba02429e7c01b002e03e29e6c631107d0a9602b82a48ae3052c26c8570a797052c2c153c982824d3c9e3d1b90aa54a26944887ea78b14bc2aa53c38a5221c29e0c4f708314efe02f8412a77b0f0414653bb891612aa9dcc7750add252e4a580a0a76f0f6415853b580be10429d9c53702c2160a9d8d1c101ba0d442ab53af8ec2155a92dc52f24b54eb621485dca757203445153a982d606629d3c32d10f620b411e53a587ea4e8e44f8552a74305740584845908a129247ac03900ae2d44052898700fe0eb407281e711e94e7e43e84a0a73b18cc11f534f80824d3a9cdc05908214e6645b83f4a72f04ec9cac0450135493e1f08045099e050404d87db0fbe1f8441f885f236e493a40ec309103919ee30881dc8ce719cc232867aa7271d042ba8b40a72314dc09541ef806a253c0f782fe903b080c1e7c81d079d46ae37286df03ea46aa9c7c7430e8a11ea9c6c017004a07829c5c28902ce02d29c4c52910814e1e21184a08f7f0f8421487bea70b1bdc39653838e7a170a9c0c06d092246fa9bfc3c30d3a2d1a8e6c70b239a120426b537d8d2e1e221e6c3a507991a5634a8784a6f711f45a653798946221c05353778c7e19da9bac7410f0d4dce363937188fe12a24dac529136946d60a9853126420292564c7df14c2217c8da8ac907ed4dbe021825501394db635f84970d4d4dae2c785290ad54d7699d8ab0865f02549ae832ea6d3165435a849ea6cf18bc3aa8676a4fb163c93e5227892a05a491353658b1e165440d48bb907e230432e481b8d7223640d2c8bb112217a436884dc834706840d281a310352b2602c87d510d201fc0408413061e2b224f6c9ed11bd4c5602c852926294d8e40f8834903707fc40d85c0a6c314fc1fa535f82d206629aec42126b54abe36192aea6b74a842ee885f110212842ca8faaa6b311d433a481b9156206a9abc1310aa94d569a084a0a6a7042c08282fea4b349643e9517b904a2984319824f10e20274293800522f604b29a8c82514c218cc1278871013e02740898005047d4d3622e91b70aa14d1e38f8624a1fb19ec33a874321f90cbe19784491e35494612381a124a138c62e99264865f0cbc22490fa9c5b12540b480b0865f00ec04a842108923e7c197934d208e38b47188059269e1f7c53087d710fe01fc25080fb0b1a4d1c0c9815d1ff14d3e0a0809aa69b411c7168e3100b204c404d87db14c2219c43f8411094213642c693470b1e3fe487f933982ba14dc99c432f9c5a38c402c83e3026602ec04d87db0fbe461c43387b90fae10440d081a300fe03a447a832f23814d2e02885db080d) (ReplayFast.packedGroup 6 0x2d329bdc7c329b93926223937a9373387c6cd89b91bf60504a8949b984860aec15e825904b63924753939d13725442a89ce1f1b36090c15d82b9008602843f188512a263a9c12e8e4906d61d7475855138f86090c15d82bd2739544615d82b9028a1d841b5550f80b24fe2a86c4272885542e45b849eaa13051c19a815f024d040ea84808d0206023aa84c06500c6462449e8092aa0f058429b9501828e04a2a76c5292791514645187e5269d48f62f391fd0b051f363e685e2a447462404851a380c227e2867c16715153c9e027844d234513062608f27154e433a88ec063284a148a7d5c423105513062608faaa22f113ca065105a45a21fa260c4c1220a447421491170b3a108491151b188fe46c28cec05715d1448e8b682b4a243131c23b511d89824a84882510f89d210f4924509780da4c024e0c3ed13811fee24487faa0a722042505003a8a22ac2603c48d09d248f48ce858497ff01b4a1b4a558d66128a355c58f0941151e2228a548983112426091211f5600e435580950a8e443c5ff909704aa02743ed918b0fc61f0c13386330342246c11f823b065209ac9c0900300ae029441f87b90296046429380b9025e414a5ffc0390982448457284c12242176c5ff87db14c2462c43f9461223a50dc274806d249253b48014bff8d5e331c3598215017a448a2a3c6ab012a109c7d584c12242151c84b825504ce2eea2a3c42707c6130489085db17fe1dc4603864f0ca2195c2518abd0a8e21fa52ac5db14a91aae22186aaa9fb13cc20c522789e6105a727c5b107fd3936219832e8983174ca8080951c9a130488794fd00b200ec04081f908923eac0a0934f15721f6c35788670c4e179ca214e4da9fa1f4c43384c1221e393489185d32a020254a2187d71102462c24084a11562163c343911d232a1124801922708053936a7e84c1221e540404a87d310ce510c2f387d7110212047278e4d0c7e1284558858f0d5e4474249904b0d46400c3be809722f2172c33884492a0b499c1ff55019f56540488e84872a05533e2408445299d5406a7e84c1221e5404a81c4432819540629483e3091612248019123269e1f6c8c58867107e2d443449442a9fb1304887848107d2393c7268421084e445c2e986c707fe100c263928100323eac33a867104861d5493381410bc64e3c3f08487236e4474a7ac5290aad1306a7a80950982123488e85290b1e53ec7d584c7279113062608faaa99f174c201541b8aa646dca0d44c1a9ea0254a6784c1086253f400b9437223a14a49e494ff898e53eaa7ec48107d2393c7268401098e4a0423d8527279113062408e4f1c9a163c88e8431286e005c2608400a9f7120421894f98ba60ffaa7bc017286d533e04b80210132400c7d5905300ae04ec8b987db231650dca6754f5885e120424290cf0d9612b2953c481254d53ce02784350801218e43183f6a9e3019c4fc54ef884a4ed2a76cb5d224553ae274851ca99f028ca6780a4a9d3121c25754e7a4ae496a355c6ab29cb167425854e38d9a12c2a6bc4470959488e25886ab8d9a433a1bec37d25511a96355846d0d491caea6b92230e5549ae196863924d553862758582a9bf1e2448283b907351f2e2b1942a879b039418587cb079953763f1809ca9b7091c1248fd2840701ec10154d983ce07faa6bc6f7059d535618a94d38e1a0b62a68c3c30f11533e8018153223953361dd86a8a6871c0490b42a5854a45ca547c047268508e68de9187047a08e422d8a8e8153221c054517d910a12923bcd17d03810476297811d1066027a39ec73d0ef14bae01c805725d60202a65c07b1615532621c89c8879f09b418483cf03fd530618d82da81cf039ca6054c782720cb405094c586d6213c3f054c3834206eaa60c0e5014948ce9199172a97f010ca5ec24710b948be116822f245d52ee00680a6a973093c0504941928a250401a54b7886e12c2a5ac7f1115952ce2ca9466a96301b401a54afa31652b643e9460823f14bc196946f001e047aa55c4730d5951fe02c842728fd529e248806d125e10640a584d90ad951fea3f8ab086330c6416b40838106435aa4cc223012551d60d58034810752643669131010644a421388dd954e3cba041c6cd22620faca4c8421010601b446e91370922106c2f386af28ea1b0c89e913f0eea1294a32c06d110a5194469845b0d19020e36691310d5e402c0418f2f0d8651d4a5354a9891a48f2a53d4a7094951d636694752261529e89e8e3580ae38d443e4083a93210840419228a94b019c04754a3865a08faa50c32d0c724712a4cd4991f65527e2ca875d26d252764618554a937064428a8196a9331b3489886af094651dc43f549788e600d2a4ac28527014d169a2849ea9270a049a954919f66092c8804a0f802e283aa47c68f11ab20b446a548d890a10eca45c0670835020e04186cd2261522612394839c6e51168cc85e2841b1214a22408381060884797408385520a7c0fc86af1cbe3984106900b270244a42139483094622043eb80830322058ca43c16722d9020e9c09129084e03ec0415483853e0834805938122521abc0988abd1f65083615481f90d5e015c7d98039041a44fca41813101361f6c3ef8a6123161f5c43f80a500fa12940a5948581f616340cc54839cbe3984a4184a50b1a164c0cd8197226e05ac9a9548380ae))) (q (ReplayFast.packedGroup 6 0x580e24a8169016d58060a38475025557fe07e8842abfb1ccc31555fb8d3a1a8431255f98bce476aafbc6310d1d57d684b8f36ab231accac855f3a512127aaf8c45f126a02c2af7c505033157b60a5892eabd713640a5856cabd3177443095e7a36e579629784cf026e154aabcc6b32af1578e42d85dcabc3551443e55df8e4a1c842c255dd90fe1aaa952c5dd254a216aac2c455234517d6ac284210852108c6b68d691d7a3e4c0308491083624bc2fa816702c6576e5459189012552660849498ab0b3e64ac295d9a512128aa4cd49922dd129e2ca84a68e630bfc0f187310c494d5e3b09356abaf1d8409e8554abab4bfc7e655d38b2a3f4aae8c9e9085d18de39982fe8c6b18d431b55cf8a524414355553587c248b2083c04d020e54d2ae6c20f08aa2a2ca9095cb8e3e148aae4c0610212497aae3c3b50519571631891d0ab87425c852531587c2219c98a883eab8313642c68582ab7f18c4438488f899a132444755bd887a529aaddc3b90f1156e63998624ab6f1acc31885bd04922b129f0d3e1105556d62c79571093d56ce26c939aab6309ac352411f827a047a3a7c4e30dd90cfe3a7833e9173016401f887f10fa22040f288670fae513c1fb944311720202ad7c87f10fa22040f288670fae4c5491655ad8a5248b2ad5c1a90b5d56a6980910aab4f1dd43db55a58c621972ad1c77d0ea5568643885450cb9567e06487b8ab3b17644f4559b917a23ba8b8d17111b62cdc45855998f86560a411c8232b05565e3b986acab2b0e340ef55938a5e4f32abcd579093d49ae298926aab2316f4ac0558f85820b140ef558d83960c5c1c682d6ab17163c2a9558988aa18b210bc4c70262154a103c217040e0bfaac3c26b2b05561635b8f9ca447115491155838c66092492555818c622b12404c52f027a2022abfc429084634eaaacc4912ab154de24a81732a6e04baabec63311f1205e31981bf102e197aabdcf11084a4372abcd3cd10f908c611891c0aaef1d6479e41e38412078aabac0bf025d47562f991d4aae70b4404a53bd925e4ef49c05571a78621fa936c63f24d955be04b8061009a253a970c1d725c155b60ed897b05694ae600d92b8aad70b0416281e0aad3011409d95652acf46e4050417780d205daab2c52f02761552ab1c7210e4a05a42c5556184963c921cec3d90739557e0358b06aabb0a0405a555b80da24bc0b18b06aab31c8c392806d083d555e0ae812aa0a3051409d9050a90f096c36485d5042a4d1c0ed82c1290d4e8e26793a30bb94b3e0228139065a4b3c0505095848e092c84a55558502059c0574ef18a5e14a477848038bba200c92d55538b1e16547a5555187b21302aa7c2471bf9521e71c948704fa0a0494e954d87b6087c15a5487a37e02d41578069290d03d6142952d271618fc24b86bf0d5203d437287868f9b1f342ee554b808a4cbe99784a2aa931c8c20f52dd83424b72a8bc45f2a2d551e298883eaa8b14a495255438d925102aa0c2112a4d54fe297852920d554f62ac83f3094154ee21184a2aa7312540b980b0aa6f008c0585535842e022a956c53b2559542ea8583f4aa6721fca305531a36e26d2a97c845013554b624a8169016954ae00f803303b154a624a80b6aa4f0b440ed552588d604a216cc71105b1548e1cb814706814a7649a929caa431c9407b82fea68f1c8c9a340f5850a125c31f93dd222a1aa415780b501ea0f148b6526d8be249b2a8fc3d50569547612584c0aa37122c229940caa331dd45e454df8eea307aa63c8f910f922de1fb88b70d5552862d887550ce5218e0258862a8df092ca63545d827a52829f4c25728b94b9e18493e8a4a3010c928529f88924b9a644c6f129bd047609d811c86c70d8c6444c918a624a7a395c13319210c1e183872aa6db14bca37445980261162936c28526d921d612d926c8e7b0f9443a44bd809212f21d5c3ab0e794e161839384a7070eac9c1538b892e4e2a965c5332595470609b91c0958b2b141fb54d5870a53522e4c6450b91370e0e08dc2aa2f11b433b4691919e1a42a8ac2bb057a544e31c823eaa235114251547187b20ad2a25c2db03b5511645b83f6a59f1f8c31c9470a557086c04952839182197a2b6c5290ad93ac634180a69d4f091c90a4e978f7a1faa73fc5912771352636094e4937b0afc15d9282885f26f435141c183823a5c2178e6307c2366c02282bf057a4aac9ca87db0f72017c73f848500ae352421d8eb1281a3a9a955c1411b353ac615d82bd259d10be2178d4903823a5c223847d2a22366a217c1c11d2e11f46cd82bf057a0ae402b8039269e05043ed87df0f721fd41f180d701ba39fc07d84c7090a10bca25859d0a4a184425441c19b3607047318a01808a0afc15c934f099e28026fdc04525564d3a0e0c1c11b360afc15c94451bf601049a781410fbe1fd406e84c7254e3ac2a22c1c1048e366a758c24f1d4d07066cd81c114c2178a0e0c87f03823a9c7588e1f8d6e26e62ca84a48383366c15d82bd038218bca22823e8383545470f8d9b1372545c3ed95130381545e2f18d9aaa2b1b2470f55139c3e366c15f82bd0902398c1f080450f72015c5538d4883831f8c40a86750b6207049368dfa83830af415c8043038154460278401057e0ae4263934f008228060a08a010fbd1f461f087d095d3163457454dd886a) (q (ReplayFast.packedGroup 6 0x854361824f0842192402285b107e64d1cb2686270c5a268473985f30e661cbc3f18633120e1f0c428865d12220b6c09f81df00361a7c1e483d306d20bfc97e832920c2056cb16469f842a172421280950d864d1cb2684210c4e17cc31687330e5e1f8c3e189110fc246dc16d81df003e04fc0c183f109061dc44da85590aae450c3d9879b0a4e124c34f8cea922339cc017819d047e0ca41969061163258b2330c1bf042a02ac36196248c9702ac0df824f2c22108402284230852192cb1f8ee31a9e354479e86c3042a51b42f8848f2492593413586a709ca5672325d611084206fcb1f8429084602ac12780450d860854325964d0b622442325c6b71db20274a3687e304d6241c599875b1e3a19161ec8259055906fe0df80ab049e5844324804507e22a9c325866113663d1421289a122921f8c40a86449367584412780ab037e2a9c32592bf0fc6241c31989b28c8b1b0c210961f24921c9424793010be2593431587330e5e179437486450f7f10bc9664661954e06fc055824f2c220f847808425134242943ed910f215e18cc8e8464b8d8610842d885bd1e0237d46f98425214a17c424792492c9a4f5c31184e522da1cbcae841bfac2210a421180ab049e10840228aa70c9602743f187db120e20548c581bf1e7a3bfc35b85bd0eb219820dfc6c30be2443c980848f2492015439284e5014e09ac35386a50c5e191c3c382ef13d21cbc311862b0b6207e432d86b7037e3c22325caa72c2210a421180ab049e0f84b338ed90f7e16f488786b71dba18cc32d8907271102ae1279611084202ac709933322c258fc7a189a10fc6241c3ac92f11c264cccb088421015658fc7a1824f203e458402b8425228e26843ed918b0eb2591435787e1236e0f841f9864b2cf259948c5883f014a149c0a585290ab245642c68b12acf308541ec825925260ab2999c0ab008a584412793331c2658dcb1ed6411db54cce12792432c7a18c4709824f008a40843589332ac7b093c2d892432c221094709804520424044358963d2ceb4fa404a563d9c26408405582152c22096450792872cd2406a709c24f2c2201142148e13154e3d44998c09d0d6e298443f89b89c275844214824f008a58dc70993312c69384e55387591dc502ae1278e13015618cc85985bd22c258f44d9c7590cbd02ae709824f008a0f84b3a967901562a9c3188f451db61ac44d98e36815718c47f190b50d6209d432d88c11196462c8de888b107e1f94987823d15fa02840058329022642bc09880ab2066052c9c85679849e384cb3a85bd154e3c02b3ac631008a59d42de963d0cb61ac49219020acef240c4d05675ac623f8a709c24f2c2201142148e132ce616f45538f51122318cc04e86b71221384e12780451c26584412780452c6e599ab39caa71e0d384e2de8e12a30346044d05671804a0074046445d88ba59be8db8556acdb019c20e566b82be0f1ab34c7590c620f842c8852923a24d3446083f30cb1599e7f18429154e3b42923d2470bb9196631886b10cb1599609f8094acc71c8435256618a521542b2fc5952ac9597613585e72bed596e1bd812cacb31adc7a844a78d6e129a05ec4390179595e35893e8acab08e483856538b3612c2b28c6cd2c9f113ca7252fd81421f8c4288239065a09ac97e8368ac9b10f405e417b878205eaad2c6b12b4956062de86b12b01592e15783d904cd1efe7718fe70b7a1efab24c13f0141591e4d08a69258159164d087e3120e2ccab21c75b0272252ab12c3d92c495906210963f842648a2b1ec045266158ee8e187daac730d745da563784ea51b2b1ac6310d661972b19c6310d66196ab18c27511ef23dc04e562f8b62197ab16d2ad025d51b604e87e30fb61f0c8c5962ca7334e642514341a8da0d02b16d607014d58ae098814b032d529622094a4ac5304ec2979196a5e704ec9795627954e3b6ab12c25905694fa60a293e8ac47163c446562182962c4ab0fc1f9037d58762ec870d03b508e6196813904724a5ab0dc46908c212bab0cc06d083155ee38c871b0d19384e35986312665383e359932e959304ccaa392968beb179c314410780c2041c8b7455f8abe43a42fa824f0abe2b2487485f5008a0f8404e87db212e4bfc87595c521cd2b262af90e90bea093c2af90e90bea2b2484085bd1bf52b262fa8045013a1f7c42f87d70abe43a486e87db2b9255ec7888ac91c1e384cb0c53af899e14a49d7437587660dd445756198c624c52b0bc733064d583e0a087591295567e1c48194a933567c03f53cf8fbe217c25e41a987de06a401a47cf8f9e0b3a94cc72f0dd9444e27593ce8abf17d402283e125321084214842322263c3c78a806d0922106ca1990970bce3c4c78b824f0c621acc04e87e30fb6298446993cd10fe1a342af84a4a2274a6421085f500c2444c2489559087e106427691a30212269c049814b02ce0574b078e1b1515444ea4c9299084610842fa90e121c61acc31891a320fe16f412a9112a933425c94c8423084238347059498ac2b0b441935299a54217d245cc87f11024a6445c5613862a0bfab07ca8b1bbe0954b075611849e1f32b07ce17170e3722b06c7dd10fd464e0269192ac174f7c4cc56098a62476a9dec06d0922106c9c081f52779468e02691a2ac0f002c98756058eaa0e62952c52f07c24a922fac5f51f29) (ReplayFast.packedGroup 6 0x4b72b72c0bb24a143f624085d30d9253e426990fca9f3120422494f8911f0914b7240ed81da223ab72c32d2d815b8e12a8910adc31d6432c56df862207fab6ec70d05bd5b6e2978eeaa483013c920569f848e5a7ab6cc421294d5b5e43f8a6128f55b561f4804f129d5b4e0ae80b12da311ac09756cfaa8a1f6ab66c13928095b2e8e19296a80b010ca024ea78c7206847534103809e112c08156c980862b22456c80d11595b1e027844b2d8d523e31c948f25b95b1e8c4808cad8b09241278f80948b28ac0db8a44ad8709ac96e56c18342544ab5fc25704aa422ab5ec53128e704d419681a10c720914a3989fcad77092c123908aaa3f0974a8f4779827e0b343bc80a0ad730214b194177892a05dab5bc6b71fa956460259590ab6f012cadb56b58d6a1acc7e956b38b6238e26aecd5d1ab60bfa935c0bb026a49aab58c04d2c115abe1228fa0ad5b09146b7530380964c0c96e56ab90be0fe290dc1a10c72486ab54cea91d560bfa999c15d2665256636d8958ad4f091c6fc56a585b2534c33940ad88d602b409756a38d5e4cbab50c12f0252051c19e569f8142466496e4bbd977a2f0ab4ec767072d59e61279678a4031b7c9004845908a0272849c24f21255a6e5d28b9b0f3a2eaa827c1450276413ab4cd5e52571424e1259092acb7076c95c965aabcb084410282fea90b14bc2ab48038bba21848db87f7099e200c05d95e50296521406c556d84b655b2b4bc1b7176907ce061812c83df07bc0f982fead2b16748d856458496591203bc1bb001201dc06b564b8496592aab6c6c9042a1754ab69542ad230ba4b485315a5961bb293ac1db25724d64b2d48b9a822011443f887d110229840f287d724ea22e41fb83f5262a18d637e84c90c695a4e1258094aa031214a80569185ce0a52b47c05716a202940f383ad23c55a36380876aad1710f4a7548ed91da04a2431c5b110c551c611086c904ba51c2a51c1a1294543f612e86730eca43f2b44c44f090e165c9b95687808a0514ab39682ad0b1654771553d8b2a1d74a9e56838eba26d2a75c59929d55a06022809d0fbe217c1fb8a6110fe1f6c433918b08ee4cbc3e584a0ac2318e4b08567f8b2a3d3ab3ec26b249559ee3ae8558acf3091c85447cbab4a1f2ab33c85f1102599625096558b2a1302b25c2471df5424e1239092ac8b091c7ee519b80ae4f6425180a703f2466ab21c6af094558f62ca87e1236e5592b18c6c91c7158be2ca84a0a77314c40a993b8ab6305d447148938bce56c23e5d3bf276a4c648ca81eb11b6224c3e5561f87721aa2b0ccdad232a37baae8c27f2ba1584e391871f0c5558460229630ac130b0416281d8abeb052c98c55d185060bfaa98c069076e54c2ad2d1950d0e4efaaced16d055d54c69a39530aaff1b348f6c48b23d90f561ea82b2a5c745b49715573887212142565541889e594aa98c1df0582584aa80c439095151b647c87daa79f093c70751d580d64752812c83322e52d86943902490271adc77140ab954e59440558b61270258444098e139c2645242128f449c27108c2148f3c96c32a9cb288b61042a02ac142826b2c22204c022824f0c66384c357962509824f3c7a29655084a05744979148a79f10a49bdc6b31ea1384e142826b08420f849bd8f4522c21094709914922b61244497806d083605742f3960920e14dee21083e1084610a479e8f5109224bfc497806d08363d2c0ae85e72c123bda5b0c24f04d658444098b612c9e01149e7937b2b052d8635786cd0c662d849e7cf09085242d29c4c15d2a01484eb259212a6bf05740975333828e0642995c86727354bf629e847aa5e3149c0975181aa8a051494b4b198eb65692409d651154e02ac02296110842460458c92fd084a4bc424890972ab224bc9c096191d3205740b3816304d609f4a90824f20de45b49a983db0e66204c11c9573064d4bf67a18d3d1a7e4aba978d14725cb39d473992ae9027124484b9559125e4e04b0c8e992166059c0b1826b04fa5484ac181a10b7a45b49a983db0e66209c193881325c92c668c0961108422a9c0558045084610a435b8b1925e24cac24890972ab224bc9c0961925fa352c0ae816704fa548410a824f0c663bd49a983db0e66590c19382d11e494cae21484231e7655fc69c92aea5fb02ac1278aa707c2425c49793812ce60574135863303423bd429892149633166458c52f1abea3d2295fc2592a81460612786b10c620114b074e13954e4bfc6eb8e731bb3109469e4dd7aa5a0a042cc81692bbe38b403584951bad2c662148423154e38b497f84952a5a05dc035957f1a720a0417f93531631375e9a9929d16330f6c9af49b38d62537a462c8c50cb125b61ec896c893f164c24f40abaca202aa488d3cf0bc51a7e0b08b128cc3375c6ec82fe8c9754c43f041bf8eb25692055d611084202ac0df864b0cc23a7c750963f1e8a10948a486c3042a1762330d611084206fcb1f864b0156093c02283e10d860854330963d0c6634fc69e869f012a1d6c2ec8f35013a1f8c3ed89072316219c41f962f00be1b0c31385e7082a4c6426c85270296159c9958f3e8d3f0f6412c82ad04d623da330c64b049e198404a875b0d3e18cc8c0865e8f7f1f944d045d98be24c0424792492c9a18ac27285d90e6627a43df469f8c96198404a875b2c2210940df80ab0b92))))) (q (q (q (ReplayFast.packedGroup 6 0x15c530973b1c1621fc1c9842715d2128247dc48100a2013c01b801705e20bbc17282c111f6174c42c92650486097404e822505161f6c5d88bcb179a462c0db961891f70144027803705de0bc414a82e50582174c47d82250a7a2ec45e58bcd11ee06dc31c8dfc91f70b0c160825d07b2498c1ca862f026223dc04d82472a9e1f6c47d8d288fe70cac028804f05860b046ca8d1f1ac2015c68880a70fd2226c41285d329f2131c3f98d9d1192090c6b486c907b219cc1ca8da50eaa04c42ca85589a2309d46ce87f39ad218fc12e926286570cac1fe8d111aaa015c6b78d9505e20bbc17282f31b7e367413a80a70fd2462c44d88050fe6052ca7c84c70286496c6ae816124fa36323f9c0511ac20b3401b82f105de0b9417982c3058e1fcc44c94f9098e050c06e80bb1aba04bc29b85272b1636326dfc0511a2235846b782cd1b2a0b04b5696d30d7e365431f86e50dba34563b5973a9a230cac1fe8051006e0adc6888dad1a2a379409f91730fb629848c58b5104ea37f46df842715e536fe028801710b237ba688c3fd006e0b0c1638247013a1f7c3fa8d111b8236c4166813f29f2131ca7680dd1b7e02ec6d5853700ef0584097400b801601da688c247065600dc00b809d0fc61f6c3e18d111c8a53e42638e3729da380c7258e3f0d9218fc42c84931c66109c8254d11806e02743f18815059a530c0d0832b027e015c01b809d0fb6462c052814b0fc246dc1fe8d111d5a5a0c3ae85952aca5c52688c0370ef216c40fc813f059a015c04e87db231602940a587df0fea1f8c3e18051002e0b0468896d30dca0bbc16386c91d0253ec21984c70c5a037405d972f2d4211ac9e04e818dd20bc42fd96e89a231b9431f86bb2e76499ca7c432b87fa01440278037002e0fa415b8d1f1a86348c6948d111a5e120412882cd027e02743f187db102a1f0c428918b1d0218fcb8e86bf03421de40dd85b10ce21d54a37836b2826349c1958309234a350442c8d39232a4c640f3815525a95c7668f8d291a5e094416096d384c22ed2740cd231c6e352a1fec04f07fa350c02780511a3e005c01b8e811a595aa62408e30ad470b0c163815d2c87051c0934e819a5244546a58e2d1d4a18e41238d411a4e5c7c564825d12350ff6b54801707fa01447408d9d222a35a2740cd61153a3a046b08ea51ab640946b7825d1ad1409616182c12e393a9616182c72da53a0671686e50cfa0bbc3c58d8d17921dd46d24a9d8dca0bbc16182c104865ab46b4911507b236747168395072e18e46c6878b0262051c3aa8d5b1b4a26d43ba889912be551a1fec051002e0ff47168a9d125e052c0ae82471bee371c2988133204a12d254ec3fd002e0144121853d1c5a174c9319631016218bc0ae82471bde37dc6e383e32a8e04cc3ed91728a7b091c6ef43fd953a3a0475294f908920ff4172804f05e201441128037013a298443f84810032005c37286eb05860b1cba396432d4618fc35d849724ca45e4b9d82610a7a0e4c0ae8126ad471ba417885fb2d465ba2b21c6e90b32580c0b4858522ea590cb7457478dd20bc437582f309e213dcb0186290c5a1a642fd4ea585ca013c1788051153a089401b809d14c221fc2188ea49d031084172804f05e2014454e8225006e0274530887f1d023a96a0b94fb002e131c1fe84f729da50cc31686af094a16547524e81884e382a54ec0171c5a2a7421084271d0239dcba1d4f9098e53b62c794ec9d034e04a0b86c90ba653e427b84f30c5a0a5c5de4a9d802e38b488a8a9d270210c45dd9417052e0a6c2e994f909ee18b254ec6e505de1e2c01b86e905e217ec9978a9d2e863a0254ec037265e1abc04e86e905e217ec3ef87d7153a5d160fc97418ba65ba2b54c051006e005c37486e505e20bbc17282f31b2a386c88a96a91c5a3a8c3c597411cfa17ec21396a7265e5d0e2248c0198021a146045741925e5a9c0a5815d170e3752b6ac0972da95cfe9bc8001265d5cf612f8396ae7712042e9867094f3097c2ea8a78ae732a5c1a28abaa307460cac14bd597aa2f8c1a88bf68f831f049ce57378d6e3712b9ac42325415c5616182c71baa5c54751573390fa514ab95c25b2e555cbe17882ef05ca0bcc6d5972f0cc15cc61259610ae5f2d7471b8d271b8e5cb612d96b0ae570b1416085e103c15ca62ff852094630b141608a30ae4f091c4d0519b80721f6c3ef8a6123161f5c43f919aae4b10a495056b184265ac2b91c4c729f15c8635b8da4a43b487469884271ca14876214921cae3f0b0c1608d271a5234bcb8ec2cd065a2f4ab8dc429048e2232b8cc285092e18fc35f86a690ab010442a523f858a0b1c1f5923eae2f220435555378a6e54dab6ac0612da95c5629b812eae274bd4705571197ce2f6c1a28bf0a59f011412580a1259e1f6c007918726d946061259180ae1f097410a85d52a860e440ed547580a651d2b86c00701415c2e46088990cb6154c2d884c708095c2612b8b18ae0f093c4b95705803604bab06d60d28a55c0e4458898ae0300e470756ffab2621f2b7ec0851631400e3189002adf7095470750038d66400ab7cc97b05595bde2c396f589e6162ab55d6ab0fbd5bce35896f18eb22cca534c03900fe29a42f155afab5e2952b77c88115615bb62ed84490c594a1694294f8add74da404281beadd3112431356e78d0e) (q (ReplayFast.packedGroup 6 0x27c003813122f52a765308ae5000e4d4248cc22d12321abc35b8a9d045a0954021809d0fc61f0c0d686492b0609ac5d78d4f17ba0f64133919a97bb08b40218255013a1f8c3e187db2316560c1358649035a2ebc6a7964700ae0294072814b0fbe1f5c9ec81f901560adc156826717ca39b468e8ddb25ce2a3c2248aca975f08849094a9d845a5cdc48cc22d04aa010c997480380da124420d432b817606843de880726d908b6116832b100624647038aa71c0e35d41608d31243a00e46ca8de9048e02743f187db0f86462c5d78e6516ba4b746d9826b27012466401822d1aea200c195822d05860b0448c82430496091c7038e2f1bd25cb41ec8a9d1a620e5c098814700721d54736809b2c7a373248cc22d0656200c48c8dad1c0d2ebe31f86c924da40bc9498db2923337a4021809d14c221fc25085951cd9200e116832b123237545d792a110052ebe4018e4b08522ebc1608d95008a051404d8a6110fe1f848db8bdd2a7a2a9c6a74bdd85860b045d18be917ba0d346e04e4b9006011454e813101361f848db814704ba0b0c16083d9072e1d54a3897251bf3349cb2f8d4e9bab08b41958919100616c46fd4dc18262441c2148baf008a2a9c69481a10ef12ebe5538d2e953b0b0c1608dc090070b0c1608a9d10062ebc6e0c3d904ba0e525d7c5b11b5a2ebc6b08d5b204a35ba5ecc4291a3d200e0988dad0b622ebc6b0804b1ab62f641ec94711a3e10a44014bd9858635bcb56832d176e19b45f6875d1b492ebe6d680771ac23634025858f154e347c214944528212a766d68a9d04ba35845d78d6e80ef14dc03b4baf8dba1bac16084d717b101de16182c700ed2a766d68a9d1ac21b241608baf056a0f64b564bd9899e0b345ec4baf975e5a5c5df4a9d953a07e46d682c3058e35846ce804b0c7e1afc07a93591c7235541108d1f0852015c9ec92590fa6052c8c5904b025e35f48878c34953b2a741108d1e953b07e4364803f085236b46b08a9d0d6a369254ed47f290235f46aa806d153a2f0a6d6c2c11b2b096c10a85d503b5246648c8d949a8710f46a14d959a5a10a471385dd0b2a4fea6a1c5f10c5530060d8949897cf425c145902e934f025c16282c707d652c248cc919002e00dc02689a71b5e35a46008423006e013429e809d0fc61f0c5f34c018a7a350a4d3cea524221ba437282f105de35a470b8dc90a7a2e1c0a58455134e24bc24b8e0b1c421e2c2fd842318024cba48cc9192b0a36ba495c5951b49246619589191ad224ac022853d013a1f8c3e18d4308462f9a6a1c045013a1f8c3e1968117cf377c7058e3725ea3882495c2c114f124661958919058a0b042ea930c92330b041308ddf1c0635a4123940117690cae1958d43154e386a47dcaa70abd0ff616182c107b209641ca432b845a397c195885f110236b4a08432b845a4eb472f422d91f6386c47d89191baa08b41fe832b0a5e04dc6ca934f0fb6461c52484b51d46052c49584c7086216642008463162524ae47d8d9511f624646ea852f1b5a4f22492cbe717b60d446094919845a246447d832b013248fc6a183e9058a0b1c01a8055021a0ff416181311b2a45cc3ed918b014a052c09797150862118c90594ec923323ec195809907d20b14163803500aa0ff416181271b2a052ca3c80a4845b23ec160822d123237546ca892502822e5a492c2c10dca1b740a38e450ede2f843ae8eac923323ec6ca88fb05820b0c1168bd305e20bcc1fe80a306560fa416282c7124a00d403989191bf239f402f83e3008624ac688c7db28f524ae8c580a5021e04549284919ad6209641968e44845b0ff447d8e7d00be0f8c051832b07d20bc416282f3058e08b401a80731232090c49582591b2a37e40d08043013a1f6c8c587b9014a052c5f280bb1ba92f9616182c72c8524ae47d8e4506560b346fc82131461246647d83fd0dca1b7416196b11b2a37e448c82471c8a2edc1a8876f178d246602f83e305860b041ec83950262051cb728dd4845b0ff447d8e7d00be0f8c05182c3013224ac6ca8dd517ca2464114822d27a6010405d8e9697cb23ec6ca8021048634447938d4291f7120419588fa97af02ec9b64ae997ca2f5c1a28bee87fb0ff457447f389021fca574c32b15d2386a6dfd32f08261abc78f4db188924ada688c0391b610ff619583e9058a0b0416383fd012e2a9c01a806d15d2350c73e8d111bf2365401c8db1048608540ec4d1186560fa416282c7012e00d40368ae91cfa2a9c6a1803d1a22090c6ca8db1884e0274530887f094236b62ca8eac9a232a9c1958ae91a8606b41f482c5058e025c01a806d1cfa109c6ca96a708922eea574c48111f7174c94a43fd865637041fe972b1b590ff66aa83e9058a0b1c0218247013a1f848db83fd1b622ba401a91e711f52ba616180991b560cb449548fb89020bc417980730fe7174c8b543fd85860b0447d432b85860b0401b805107fa0cac3f98d551b8236b4123809d0fc246dc6d788fb84ba0f641cb83950eaa051c6e2965f1b551fce02783fd06561fcc47d8d4300ae01446fc8037002e091c0d0809d0fb62984481918b10ce21fc13a80a51d52052c42c8e7d07c6109c9da87b90942158c05d971491f701440278037002e23ec135827515d22f2e3648bb184ba4eda574c5d3090214f47108d2d013a18fc42c86bb24ca) (ReplayFast.packedGroup 6 0x10c48659413002e01b4200900116a209ac4c68fff9ffe447aa09ce471e461fa453093c1828245ca723d10b265648ec8804e459f4e4f04885932b2202391c722934f0fb6462c2188599286e50d4a548055200202940a58b130b4f118c29a84010b4e100a9e0d10b265653dc880510b9f4e050488593c11e462a9c86553c1884e45cc530887f2cc94d061f095e10d5530066008080a6574cac9508fa6a657432c2148aa71e454aae2b1841ca4e7109c29887c910661f6c2b1932aa4bb5884052519b88c6160a88dc49701664e2c94e51198d6657da884c889294d43fe1f193cca1931adcb78502588fa40921e3c78107a60f1a20ec41d154e43227ffc6b509813e96084845525553c8621092288e1f0eb418781e701fa1c3a726c80f02b1390e214827526f136fe25193412581274e323929e883b3c8420e90c91f4a00e44e9911924ba02546df911b0c621acc12793c09b7f3e9401c8e431ffe274c88c805724ba0254232845f1c9a02743ed918b014e09ac6df898d221136fe01c8dbf0139424621495d89c87497404a8e43223642442408fa521fe10a486480392826090c07a50919c86446c232845f24ba025488c8fa50072432488a82851c9a0154036809d221236fe3ed842710ce36fa721c9d32232390c1218fa524ba02543598039265e027421084270fc6442446993812cba200a721cfa524ba02544e991190d6618c401c8ae5049e1f6c530897312364f34720c87f0a82514a71fc0ab0abd274e92e809509023e94b9290fe91af18e478f441d9e42432420e88d71c7e390c121928521fe090c4e992a11f4938f601f87d710be49cc9ec49d3a4ba02547218e3f08524a1487f48d7883a4324790925d012a390c71f8fa5007202743f187c311ae10842138429221243fc36494f90fe64adca009281002e0064848911b13a638dc2488ffe91af497404a8039013a298443f87df0fae1f6c8c587e30f8619248648e3d1c8250847ff8057265e466c05293d92582128412d80e5061e5a3c84888d71c6e165435c5421a4ba025401c809d14c221fc3ed88670fc61f0ca09911b0946508496e956d2121508692e809504d61a1c9c0950d2211504e92e8095013a1f6c433863f222a0a1424b805500da36fc884441da4ba025488c8dc1083939361278fa4883b497404a91191e42393488d841d14aa21fc5308b751f49107688c863124ba0254864941321fe108421391090076508420e8951288a100c2d885db2122511c32d88cb0fca02747d2544784aa3e92a22d25d012a01448488fa526de09544b987db14c220fc43f85410949107688c84c1083a01448488fa504aa583a20ec4c12232497404a8403080217f43b8841d0b2a1d642798c12a843497404a9119002e100c2d884c12dc216548bec90722f9393679090c9282643fc92e80951c9a10842139109091e17c442c86c3002e130420092270b2a303a726d0c9282643fc92e86c31c9a300aa09c0ab1f49500642c80170fe54d562139354a7f710bc14553ed89e6505a9f5c46d0ce14f4e212904aa78325cc3ac84c0a4bb432492e8fa4a40b11f4902525da4ba43fc9dbc59d0886538a92ec0ab22321b2c2ce84b1249b10849504cf9888a1fea67bc4390ff533d6027925c99b31d643b084c099af006c9264cd599aa335c66c87a919f1335e3c7879d19ad335667a8cd50f2633da9d7c52926db133c0a0942e977f2f0c5e38651177d0a46148839aa37705048dd85e2a6c70514a02535d808602729a8c46308be4f9ca2393b4a61b216c43393b4a5af56540ee52a38d3a4a8a910c7092442179293ed3ed27d5192e0a085e30eb2192a936c5bd122149661da83c10331343e6868d0919cf34346874ce399ce34246868ce299cf1e543ce878f19cd343e3d48d0e9a1b1ebc3cc8d0c99c71e543c68ce29a1b1e946864a99808a5aac0504a2984aa41f2468c10908a2024c2ce84b1053e07b4514861d0d82182454c85250526523425f921111a2058c2784a29876a0f04514520588864812909c15324b6461498c520b8b1a4f2245ac3d70335168e2d188b49067010425a88330f9145ee0a193ae9c77131c71d516ba96a15aa2d3c5a724dd441e3e583f69e3f01141f0852f1e3d3ab63f4886910fe3ab2812c44726913c7e41f87db0f913ab6ad284a29d53203443d4ea382e6161a74bc01708011af648d883e895f1af42574e81827645ca682c0612a5131160729459284130fe1679363040127b638d85a113d90d8e861825120f90d6e1ad8363188a30f41a38c3e988b0d641a68c4499bb3a0474b8cdd0f3a341274bc79b0f6633a2740c7af0f5a1e5466f4e7d826e3db2732c6410b5d392e19292cc9bab14349e04dc18d6e13026d9c24f2c2134768df83c1016115de02692d7012115ce2bb857308f5130e248955a81e7130c07980c49427122c257480d901a20b45094bafa6ba543254ec919045a02ac54e8bdd2c8234c401c8baf0fd2298404e917304ae04c41fe8e2e975f2f7411680ab2c82487469886e505de2d441358b5d1cca1b0c2f8910f0f0e1a9254ec22d01562f746d94919923208b405582c71b82128c43f8d1d17d22ebc54e8dc69a3b128c43f822d058e34745d78a9d1b95370611686b71bfe2f747364d1d845a18cc4b24be9845a192437286dd05860b041ec82592d392f76028821514612ebe530824f15ca))) (q (ReplayFast.packedGroup 6 0x584872805f02ea517c201845f09024ecca70858709b213dc20a91930bce2a2c31188e30d9d05d62239045095243cc0b0805d0876436c225804f1c4e38ac2d381750b521f3c3a4926e82eb10ec86d85a707f6111c82284a921e6058429b817500b9169e02e84a921e6111c82281610a6e166421d90db0896042402784010a4a117c30c91930b0d12a67ce805d0876436c1df90ed269e298443f87e1236e1f6c225946f009e14a42c794ed28c215542638401090243dca29864d21f223e497a90e4888f017421d90db24823fdc225852f1f3a01049a788330fb6169c87283e300be442a1dfc447223a3922106d08f230a501a02ec43b21b6243423e859d00ba0834872405d9e3210ec86d890d08fa493c2ce93bb1fee015c01d83e91c4e017471583e31f3a4d3c3ed918b014a052c8859045263a149c29490f3090e161c23d84a90e921a5494f83bf2e094c76927890d0b3a10ec86d847d07c63e749a787db263a131c3fd94f921f24f3487b531da49e24342ce843b21b60f8c7ce934f0fb620fc31787e1236e05042ab875507c611f43fd90f9279a43dc363973aa217461c29780bb2639243678c90ed121a4394213910b21e6163c7ce933982822152885cf19121a439402c90ed084e4d542cc94351fee4ce47ce84d90282442c8b95435a1da4d5429b85991e32243487284271f3a05048b987db14c25124756849321f124369aa890d21e61a7e2cc85370d3d24369aa90ed0b1e14a478c843b21b63e740a0917329da519c3ed87e1098e46dc2aa94fb21ee1d8432684c1107e051c4865355a08a43b4927935521ca51147fb9435282e43cc26c858f2bda22b692d88ad0ad951169278f1900ae539c2d3c43b21b6389c715814b02a643cc2cc9433162652a400b85a6a6ab411478c805907c602ec297803b1f3a3a043ed9187263b1ee441f823723814c3623e844326914bb6b5c9452a49f10ec22490daa49b01649aa51fda892389623a904a99870924464473d8bde399221dcf9d249a10ea257c47f095d10ee21d8e251e3110ee661843b21da1cf4950443b88764d2239ec4230e7938967ce83e1269e4a843ed84250852439487684850b3a4dcc71290f6a11314a49274e258b3a0834b27843b0d8243ccae290f8998743cc2948f9d099e53b49e490ed0b1a12c4363924f21ed2a6612a8a98902f1b1cb274175a3ce013c22483e900ba2d3423d84010b62176c2438493092a4224367804702ea16640fc90f721f243b435986cf087e43941f190f90c623fdc1478249034209d440b8cc30a8248520bac43f009e11247138e2b232605d471282e927a2142c27c85848f9f11b423284750b16161c279840082eb464c21f90e523ce43dc02784490f9e11b42328475169a10042ed90892dee0b9c17a83e31c4e38ac97681751fee4114714c05f151d1f3e0278e2700ba38ac3e7846b1a0b118c4eb47cf85ea464c21f87cf23ce013c22483e900ba34145a6847b0802171c24385fb0d9e18ac28484f702d61612682c2f523261f3c87c843f23ce1124715845f08fa1b3c5418d050782162c27e85869a0b10fc8728e291fee05e468251938f9e43e421f90e523260f141e18d051fee38a67ce82751c51464e02784491c4e38ac8c94e25a3122a0c39993d08f9f10fc872804f0892389c02e8e2b0926274c4eb8e251f3a1df43c0934f0fb6462c43391fd2312488c9e8802500aa01843998ff7232a166413585250f9e0fec93786970b5d47f67158e2705d204249e851938126023c03291889c4b3e7423291931c4a51dc4345193887e43947138e2b04d638a47fb806105120a1cb634e29a8f24652712c43f21ca124c22a86a90d5a18142f39211021216647fb852300be47f24ebc3e9263a4a7a4e9c46513a51f3e249804f08aa1aa4353877d0f02179c2f985ed082a462493784d92e52101239ec43f21c910ee0a0846308fa166c23f90db099e1cf482281610876511478c87cd084a2c4c872473d88fa436c23f90f70b3638a4712824f017614bc26781410082118c22f85e315321cac41c87db0fbe1f842dc85bd0b66052c3fa91b70b06036406e855709b20d4418287570e7a1f3a21dd2111fee166c2438e271c56058429b85870b06136421d934908fe43dca228a990b7a42248c989d700462b741df812e8877108421d944d261a439288ec04f14ea134c2ce8109240a024c67a86192239074614481d0a8df05047ce432b808e0caaa23c7c90276509aa22c24f21ed50c62c185850a6a4a8a8f4c1e723d147ee18b94d2a3d7072c96c4d0da3f647aa684cb0f1a12343467250939c8a424c1248f7e99c749f47c74b0f8ee6338a257c489095d08161028b0ea3ab08248ea40bd8d8202f2a10c3e32a8d504e12c9430898755642614ffd87c63ff2518c05114614f56249960aa67b114c8d1532b892a558a915c25b2a853a4e1168e92835f011c0d752038926480a439c04910e5447e240933ca21748ac3ed50018e9211ea722ce45012a113c80050cb8212523404986090961400680090caa2031f6c9ca50019c8a02542ce94e29fff02ec09b93d49f4f0f4c0cc4e459c8a3e9a791d40702a61fa4402925a9c8f5b643554e459c8e3c8c722841d221610240a0917314c221fca3090012b523ffa800ce471e46391420e932b220205048b98a6110fe51842c785290fc246dc2a984c72216) (q (ReplayFast.packedGroup 6 0x18c499b54ab8d8e51ba504c62f1411526627c84009833388413a8dae979b2c847108b2128de182430a86c7179a151c60bcdaf1c0e58446b44bcd85e20b941128e4905de1b943c282931c42377c7038e1b0b7a305c5e6868b1831525e335878d15e151ee026958ea8df2c84708822d0c921b3aa2fcddf0b7a381aa26c961288b1e644ab543d845a3842a1acaa711f538a61f18e2891f723ecb6a8e06a77700e4b074bed884e00e49974b218d821aec36186af1d26017470887590b2a129443f87e716412f865f0834517d94e962ca805ca6b715fc1e280f70f0e1b8c27852fd90b2005c219924908ca191c2008403097e175a8f4c429007e015c32984a326f236fca40887d03ce0c3c8c592fd23d14c4e21380571f560fdc32984a326f236fca3f887d03ce0c3c8c581ff25fb029440c83ad01ca478a96dc825034248b400a811b27394ad62148dbe8af715ec51e527382823af2936c24f1f21493e1f683e909ad48de3a989c0a4170c4439647298dea1ca28d9d0b3048e3f1a3a5c74b235d46c609b8f6e9f3b3e743ac8f98a33f04dc7b550cd8082433223cc479292d461631686290bda1b3a8bec2fd2abd19e623084730cf145c603580b0a23b42ec85c909d28b642ba866c141269e4a6c06f49bb8852552a199c3a90665251e4dd8947006926ae4d589ad0069431e23494aaa18b01840574c698f461e44634507b812a3c6c21390faa04b050c04a4fe988be118c2c34a43948610727c7c28b25b60a322d5c5ab087a17ea11cc24b047131ae3cb8c6a834f069c0ee4e7d8282050c73e4f0b83ce5b7c18886f5246d381638f87230c51380e8b6862c9b8339146e080949a9317543164ce38eb23912659c75d149e39125dec24d1f3d29d62a7854d162d1b9e035827d015d1a1e18888368d071a1c8b84269a4e64bf2043cf8f04d210740438f0b02821b9c8628683012a163c97e468387c609a420e85290d06430c90284430b3a122425890cd269e1f6c9e691848dcf1a0c86186e7012a27e624292048dcf3e3c134841d0d06430c2c7946729da131ca7c93a48d071a0c37380948d0709a420e80871e161a0c2108425218a167424294b7281a1b048d9468384d210742ce84c10b22113c5fe426984d2025434190c30dcf021c78584cf0dcd1a0e2cc8e051c061a0c86294370862005c86384630a6a4a7a341c4491f1e021c7858269012a109c1f1859914ea3fa402b934f13f21f6c530849310fe1a0a53ac59904d2025497f90c51c5a0154043911d2186125478584491f1e27e6213814122e62e743ed814910ce4ad49d94269890e45f413492a11f1d09a60438f0b084a46c48624087810e16644fc88e50896409404a8a750436479c1348ce3177929d64fc844b11ca021c2cc81090c3a148c7c7808713f2409404a844b11ca185430488fd27762d324fcc0870b32042486189f9012a114425888170126391410d86150ee2336483d826919c616f465949f9a186021c21f90c508464d6a472c109233d021e043808982124c4a043c21b08aa021c044804f13f102260448095083a430c7c784d38a52163c78c43258a52163c9274089877e430c7c7907b102e3914671926c810f10740338063010e02241928a7509b213c425f86e309a602542ce88e50a49134e866841d09a6430c8f384c10f0609a4671951894eb43347c7907b008629d404a84c10d6a164c663d6d7094929d62ce852311cb1874258432580c23fa403390c50112021c03180171f1e41ec021841d1c0a380c19290c314ea352404a943521da2394a2683f71c8a131c2d896810c7e148435d8a8b0486183471c842e94eb0c948618089083a13642698d490129134e0308fe900ce431400b9435276a21acb8b43258112018c0338017083a14a419284f1097e517c53a8401012a1204722826919c618546638bc2864b02240438f8f1c0a380ca1e84c7064a482c291432589aa134c4f48089010e1424192861915ba2d3492c861d0c1a117c353543d8112021ca2f86190a4150d6210842329e24312a19c64708f54eee1fd84f70c461abcb2a9466a74b331c72253558eb226d2863c4e92866431c589531d82a620ca97ec42710a9493e0a08041084648a626793a4a36713047229669219946c621b93490b3a121427484372866381470184630b06431e0b590c6a327462c41f80a50a4e4f2a8c2c6c71c8945f690290c2a23b4474785467f8cfe510a88ec0952caa444e212910ba5124e1a87cd2890d5543de21793748c0318fc14297190c0202d4354918f0ce143ce24591b0a18f431ca1e50ed90b6217c8c588671102439698c93b50ac6128286dc1cb23f51d263a48782a08b45f432e4a998b7a2a627fbc3e12a893c6626793c89c5716449e44e278d6e017249ec097092e46ca373c4292cce513a341c4a10b1a128c433918b1fd2029c052814b219a569434190c5107e149c589420b821248a410e820b0dce05ac0b295212b9624f2373d2290212577c0cc8af707a60234889893c838700f403e41bd838600140de45ad8d8e55ca0d5c03303561b9c37085ad25f924362058f3a8f9f20344654695a632221c9c345a98d82593a2d3c16502d6081a254c63f092645e2223c7e50f9110ee9e6973282eb113c8c8405d9f3a10ec86d805d009e389c7158447208a112c9208ff7077e4d3c3ed8867095243cc2cc843f0a6e) (ReplayFast.packedGroup 6 0x479c131445388a61fec5d98e210a7a090c5908e1b2a36305a229c7fb01c6114c5928e11091211f4a6b44539ad2010c3fd853d0486381c2298e11152a08b43ef885f1f565c4a229c0e3091216b423f84ad08a61fee3fd8bb39c222c961168b218c9216b254ac09d1ad11fee17881ad05ca0894696853d01c61ba422785ad08fe2a542e98b2529f218b428495010ff617ea54ac47f01c6381cab986e505de5a248c8878b1c42385c07186e905e2382c2fd84250c4e19b402e877519e633c43d3859d19dd25fe5878d0f19d516b64bf853d835a16b429e8d688b5b2a540d08d69008616b46968b21152a06846b485ad1a5a19241168e1108fe038c710926123da36ba2d6c649045a384423f85ad1c160f8c17882ef0dd60bcc229951b232250346d7828b1c423064a12848700be18e492992151902159c70b4b25888a174c3134b218c9208b4708847f01c60bc41778e310c7e499470385b1013a1f7c42f83f7084a2f9c7054a959ad2386c3668e1104aa010c04e87e3120e2a545908e2716652c862d880e30eaa2efa54ac6331c4e196a366c0e32c9d0c1e0c380b081c70c1c3668e1b01c6093c6b446cd860e1924363943c860f1b343648306918b093c6b043079d260c1c0718243118a232a4efcdf304aa3612465c8cb04aa095c6f248cb9ac2094c6b748c587b2232a183c0e304860b1416096b10d861b245ee82151d2607640ed80370b620c1c68f80ab1a610c1e1838be913be36746ba8da51ade10a41fb875b1189277e055824f1ae90c1e1278d8481c72c943668b2501c61b2474940e3964a2a9c72486af0c622a544ef83071642038c69c8bb31af9038e59286490dba1b9418383430ed2038c54a82c305824e04150829b27f92ece01e93e8964334a46ff8d610eb621e601c8972860f277c54a8b2501c619241838def1bca4e041ec829b11950c1e4ef8e49060e108407186af10f238cc9c0880304d6257e2f3948e90f3277c5928e4901c60bbc3728b210f0a18c432483d92d46232c14d93812a5a3a246be8dcf1cee1dd4298936f12be21e24efcb251c92038c54a830713be18c43248aa70d5e0f8c2138d1f1a52010c9f48d2f07b25a8c465829b2a5a2eca4efcb2501c62a9c3668d3d152a37cc01e8e490c6219243578c07012a0f64b5188cb1b0a374414d93812a5a39cc74783e313bd301e5538d3d007a4fa46c24307964a39243668c071b0a2c9455386cd0d5e392454a8c071a7a37cc01e9675164a038c55386cd0d5e392454a8307180e34f46f9803d1ce60f8c318864907b25a8c6e888cb053654b474789dfaa8e23043ed89de91971b9436e82c305825a72183c8cb164a038c17786e516421e1416182c108664e04401829f05420a6c30285fd18f6324c6458c971952329c65181b7068a1e641834c07954e5bac6a797011b492ece68f8d291a825b2469348cb952a2c943668aa71c922ecc60388cb154e32542118dd8992b2a9c64a8d3d1d3e37cc9fa9580992b5644b758dfe980f39cc7288def243a56425d9ca95164a038c3668649154e1b9436e82c305824e0413582a105365a7432486e50dba0b0c1608769192a02546978de51c5e10a44114a95964a392407186cd154e0b045ee8215152a2ecc9c0829b03b62f662fe861310052ece46580ab1af92a5659286cd17ba392407182150c622a9c35782c10812232c0558d851a3e487401f8ac50b62076c6d2829b12da54b46c68d6f2dfa127a465ce57243a35d4b808d3081c72c9436680e2836309d46e240e381c636140718db90362392459286af04ea232c6f98e370f861f8c54a936f1d252a563648b2493bf0b0c160864929722ccc13381312c09232e31c972d04265ac4749947b04b216c404a865b118246f411d800527d106c60718e491b9236e469e8d85036249846f941b1964a39240718dc91b72361469e803903622c8417882ef052a09d45d941b184b658dc74940e38d5e2c9492180e3045a39244ef81b12c66232c48387e5110a4d742518bd91ae906c692180e31c9208b459286af13be16f40d88d7493bf08b499a80ab1a3e355439cc0571c85038e9218e49045a18c459286af01c62f746ff8d2927763582071ce4901c606c6116935d0fc61f0c48388c9037e3712071c6af1c92490c071822d0c62347c6aa8057086636944ef87e910fe233c0529453029616342c98c071b19038e11682b71a3e35546898d7d200600f46da8ab1175e0f8ca3f84270b7616d443f81e903fa06c49bc8dbf0fce56fc00a827901c658d439c84bb15294cd66ba8a9d1bd1490e5538b249c932c9459092431a96088472452439642372474c86af1b3a2684530887f094a16547594f21934e4e04028826b2b0637f2724cb211b923a641168649164a50d46ce8f21123137263668b24979b0a34a964b2596422f345928d68979b18e47104b25979a51bc59082f105de37241468b249b933724a3786af1a5a1b1c99a8e1a9b9351bc6e486c71c3537265e6946f1b925b5499e945e9b93017435793bb1a592f365908e211b5e2f3469692431ad12f365908c1916423884a558e1b0c6236bc5e6946f0d5e3724705948d0bce17f4347947b1c92233c6ef8e070b7a4cda6e4ce1b0c6252c47038dc91182196c2d885bd28f6377a6e4c3e305860b1c8c593cd27ce149c0a5812f0a5e3722a58c05f1c3639242d89239266f)))) (q (q (ReplayFast.packedGroup 6 0xf8c213883f2736157442e41af97ba37cc10b8d3d007206bc6e8813b01c6091c05087e30fb61f0c165809507b210ac74c828526524e041588e8f1ce60974a1086331d2510ae96e863904d64e04a968e7328423a3a165d187023e0cb424b96c11d3106be161943f2a6e05747398e8f16ce091c1f185e32d9e3a62066c293042e038c0d78077085634f46dc8e8f0072015c5ee85291be60b2c7498481048e49840d089a11d321f8c3ed87e112065004718863f10a246dc739825d2e760f8c47c80950eaa1ee411a81450aae03341b542cb9be600e437286dd058219244ef809d0fb6462c5be814b17ca02543b78761059510ae10b8a9d123214f40a0822d01361f8c48382c305820b1c215812d0a4e16b41ec83990eaa49ec24e8b328b5b08b432480e30dca1b743b78cd918c6127493d442b845a192403b86e50dba0b040a388cb0ede33640d88df7083a0b2e1668267191d06c6294858f24f506be1498217035e050414982cb042e2a7429e822d01361f8c3e187db085606c46918d271a52292471b8e291a82352c8878d38836308b43ac82171232109c744821712320b0c16083d90eaa0e5c121822d0eb2298443f87db23161f8c483842101c616b424e8541036227246e2801716a209ac817898d141106c63ed822d01c60bc41778633052a20fc53881b11d6516b610b89192316108411694531bb637142978b51285e09ac2638eb31392263474b442b842e2a7429e822d01361f848db87db1112462c3f189071232108407182f105de0b94179842b084e16b46e78dc71b5609545a8963504d6198492485f1221e13643528dd30ee64daa2d6c2172aca127410b8b33045910ae29e809b0fc246dc6fc42cb842e2a7429e8217045a2a7446586e50dba19243b789190596372c3b08267029230ea165c52f0dca1b7411686490ede038c66c927b093a30720d7c21701c61b9436e8d3d1b72374401c87c90fb6462c0d7848116ba3a64718863f04ba34520d7c21717ba3a4c4ef813b00721f243ed8a491d1e1f848db87df0fea1f5c8c3852f1be6015c68d83f101761cac92d814d035e03ec1658557098e5a2c7148e7285971d6474f41af8072035c0e18a69059607ec0d7945907c621bc215453d8072010c69444ad848e59da237cffd10d1114e16182c726bd085e10b8d850886085c6c280e329c910062ce84430961085e229822d1afa085c4d3806d222a4e040288d9d04d6358435984330492257c401421788a635f491d8d1f1aaa015c10b84010fd221fc61a892b08a635f41169453221e3672200c92b05ca0bbc17982f11aaa085c6ae852f08024ffc2298d7d045a038c2cc910f1b3a1acc3188b4910e1100602b822d014a462c43e97210949085e02b822d00ee36342c7846f11362094200814b014a462c43e86ab28a6085c6ce440180ee3634294858f045a0b0c1638be5024e4d5c6b7421780ee3634294858f08a635f411680e305860b1c21089c917ba005c6b0958304d640bc4c684750802085c096446f80ee36342c7805708a635f411680e305860b1c3f4887f014e0294a29826b029636740978475205d114e11683e308a6013c68f842708de356c03b95cf1b1911be229846f1aaa013c68f805900a2358401b83e3045a02ec23cc249034248c496d87bd0fd2209c0528119273911be229804f1a3e109c00b83e3045a038c37282f105de0b9417991151d4a38b46ce878b1aba363435986310a6221c49a2886908924f949cd445387c608b41f482c317ba114c04b8aa7129e01546b08d1f084e11bc6ad953702ba36345b3858f0a5255e46ce446f87c62a3c116445388120bc41798453154e01ca229cd5500be2f746b083e3045a0fa417882ef05ca0bcc4a780991aba09247938d1f08a600f421384a325b621fa229d72104590b1610988e4852735a42298ddf0d9a3844116864908de36bc2af8e0700a20a4c69682c51c16109c02c853c88df1b3470882c51c160a4c696822d08a6377c68b82b708de014423c446f858a0a4c3668e111a5a382c11684531a2e0adc23784799c0e35a401f84272d022bcc0f2931288df0b1414986cd1c2234b4705842700b2114c6ef853d1ad10b161498d2d0d9a38442298ddf08de36bc02b82c5084210a470380510bb6100c2c48d6908c6131c9a794ed0fb6385c8c5859924b911be3668e11045a19242298ddf0abe269c0288e06858b35a41498d2d08a6377c2d682c500a212b2162c0a301c60b14163846f08f22d44135902f183116b61498d2d00ae35a42298ddf002e12b429ec2c5058228c42ed81f903c2090c958446f80ae1fa43f58a610fae26844c3824303f25822149c46f052614f4220948a85271b34708822d0c9223ec6d784531bbe179c1498e0b043651ec51885b11c0e108c9df886903ca01241fb42938be21b34708822d0c9223ec2298ddf009a038c37482f105de388414985fb0d6648fc60c8a6e88df16b43668e11045a038c17882ef08de382c248848f1c420a4c3598c19179d11be69686cd1c2208b432480e3084e11bc2af84971c0e38843598449180511be69686cd1c22109c204846f08d2114c6ef82f105e601cc4a78051095a35a22d6c46f08a6377c026923f0a7b382c3668e1108a6377c10d8a311c0e108c162804d05820764121822d0c9223ec6d796811ad112b69508e0688a706b429e87fb08a6) (q (ReplayFast.packedGroup 6 0x32b261dcf671f823b3495994ee986b1e6c3d68cbe985332dc65d87971955309e58e848108053066219924897833aec0558f0495031d045404b258282467a56ec385062a0a849384a7b94f61e9453b48f38a6e125475148d18dea1cb23fcc0e5074a478a341c1eb0d050a7614e8930871f0e3c86d477b863a0a8c1ee474f8e3a0b8c44a84e08ddf05047bd46db8b22163c83845af821e170a2b2ca8b23a512fe94780b682030c1408044b381aa03444b844ab8dfe06dc61f4451862a0e041ee43bf8e4607d417f43b18d4607d435443af8902178433a43738746079c18492d4864718fc35d86a281ef149428e872f0e9d038641f852f2081023622881090b3a305c04984b101c603dc0cc832305520dcc60c8add011a013436386c11a1a03821b9c59d08a2432a070c59d08a212c4084809301ee06641548c170646038c60c8add011a013413184b309562344304837301c21dec2758a8a86e71144084859d096203dc0cc809306461592070c109012606640c980e32ce2305c03a837307060e2c3bd87890ea6185430e8a8b0b5e32d407084e70dda1bbc1d78bc107620efc63f8c87191a30a40f5831318890ec61d883ad19090efe5c782b9060a04043fc880123c623cc0f5872d19050ebe6368c7118e631dc63a8c2718de0ebc42482bb03d60c1441e40f78b3a1144258810901261dec2ce84510212305c04984b101c60efc36d80f7151603dc0b584f10c1252321dfc59d08a212c40848093077e187429284bf09ad2c865928b209833167425584b105ee06641dc877b183212fc30e8524983313c4a128586982f1c94ae544ab88d6118c25540a981525182606c04310b9301e35a805c97d302245f3c163219d22d694e935311692f963928723082d2f3e0558e44977f1b1c242843926e12ece35f9376964b2c9464e878d19352c963cc879319792c866608c9f0f4a32fa58ec5cb09512b8618a831d03bd2b5e54a8676958b2a5412f8678953b2a543648676952b1d8c3b289c094e314a43ac92bc9117222c56b4a6f8e1a0b6a3fbc0bb0a5e133c2ee885b10c2461c3fb91b7276121260f5868b11b5170e1d485c302b2204442446938eea2bf4349845b0bce15ac26c966c94d314a49a64a5b88fa0ffa518c89b10e24d9c2aa420b889616641054a238b1e14a4a0d4a09a36e220c35549df84ea092497b49b98926216c7128926841f1b0c1108ae1041d23de318824f04ea23dc002800123524c3a4d3c4c71c9d26362c794668883019c220809092bf21f43554931863a07b4112492b8bb611242c449278846216c42f9449110216349c3491988864ada47dc42900ae38f43f580a6919700fc58e93d88bf301c42fc841a839b073431148c58916445a42bc633049a288a413c5b12605180624486cb08fe43cc30091a68ff71d8c376478b817e5a62375c28523aa125c3618215222a02d41598017004a54c2374c6f5096e22ca372c31b0e0e512c96c46dd8a6a1602366c391243d1a3e38394c08cc31c1c18d82dc8b770e141ee45ad8e921bc433b453d8d6a26e21cbc01b0251083e107806500c6576a107c08d011e083c8c44331819a0b2c3668e570a7a397c1988d3105260b0c16085ad07b235d401c85bb072e090c3198e6d0d6e583a2ddc53d0dca1b743b345ad819a0b2c71782cb019a14f472f87610d9a395c1988d310076050c6ba917303621f6c72d918700ee2f5c6e6455d8eaa49ea29ec0cd05960a4c07182f105de19241168e570a7a09741ec82b1235a5a5229ec0cd05960a4c160853d1b2a37a229ec2cb019a35d4717813f05860b040d682cd0a7a37341968149187914f616580cd052619241168e5708fe0cc407186e905e20bcc16380990b3a55cc879961b00e651d2229c425254110ae31c887a85970b2c11686cd1d260a4c1608d951be63614123845308560cc40668053134e39cc21287cc88a70b2c11686cd1d260a4c2158d851b720b046ca8df32542091c93084251342240c74c92bb1ce510ae165822d0662038cb278d3c85971b3416543fd8c6221ea165c2cb052602ac2158d610c660cc468f842907fa35bc32480cd0dca1b74375876f0ec2135c2678c0c87fb0f8417882ef05ca0bcc1fe8147248e3572215c293015618cc1988d1f085200fc2de82492e422b121e5c3e1248d0e9e123961086632a9c14942cb819a0a4c72b80ab1b090ade319824f159103361498aa7019a038c20041af890e296a089c59b29d1033614980cd035e08b410b8bdd0226095446241138526085c5ee853d019a06bc11681131a5202743f188d3059637bc21382b71c1e371c6fe815d16cd0b2e5ee822d00da12449c08433222a106c135811b1bf90ade116809d0fb618cca1084271bee383c9948dfc82270a4c10b80cd035e2f7429e822d08560b2c04e87e30f86234c08982b700da12449c08433222a106c1358f21023718cc2f386b30d1d044e11682170fc61f0c08995872a59044e3f187c30fb60f8c11681a10c664e74aa3883f1a82046c089805924a10ade149822d01c60adc1608d1903422b9431987e30fb61f0cac1939d04d60e9c19683312a5a38cc73b83d92a8e0acc49883e707ca249c0fc8301079645fc42b85bb10a510ae16182c708a605742358127016a04c413580a12b321f8a165c22d1a4e02743f187db0f86219c319958304d654b49c08dd31b9e) (ReplayFast.packedGroup 6 0x16e4583867112a60fa41f58fad003e009c6468ca70c2e18640478ec1084e24da646c3e90d6a3ed4239846905321a9c2ff8712960f0fa419783eb02c616e47d68f9f08e6118443a8f8106621b24234866d0b2a2c1c35a8fb5191a0a641518ca326461a9c7ad92170bce1c043168421277e21ac8294c8d87d23e7c7c08c9b059a323264dc163243e4b64649c741104532360b18c8d15092c1e121816316be2c1c5738c9b16ee1e645c0874115a6487c6498a9699374b643808a9713821d1c6494b078546535450d81b7152d16e619886c908e6118443a83ed0cea19dc4ea87470b722c1c5268abb068e0d3457394d5152d2c1e23984610d9219dc1f6867513aa1d0443a83e908d21ad458383230bfe32b41228f80960f0fa47da45b987d23e7a197c3e92ca20cc4364847308c221d40b183ed08d22c1c04a832f0cea19dc4ea8cb50e82293465686b50bfe1a8c881432f812a0fa41f590fb08e6118443a908b008611c401380310486068419787550b7202842ca87e30fc21f0c8db89b50aaa559420e845b208e08fca9c83291ff204bc02f814b25910cbe1f48243012a0fac239846110ea422c02186c9154e41ec1978c9b19392c1e1f4965108e6118443a8163160e426c239846110ea0fa41f590990b2a32d45538efd007232aa65ac3e92d7532b6239846107da19d454e874113a932ae213885c994f1ca45bd8b770f4a2b9a651c02708d20a648df4c9f993e2d3c5a987a116952c1e0b18b070eba256a64fcc9f16f61eb45c24c9f8f4e1e8c5bb4c9d95fe2c343d38b049937163442e4c9596222c343c78b04960f0944021965108c211cc2dc80a10fc621443aa8875160e0ca4166836a960f094402183e90b7202843f091b70fc621443aa8163160e05244d2832d20ae26d42ca90590b3226da649c163068a28bc55d879d0f5e2b1c9a18abe991b1e743d78aa526862a6a645c7411877208c5c0879916ed2c1e2dc875504a2058c2388031258604bc0c0815f02c24dd4166836d2dba2b5e546879f15492a7652c8a4d0f2a2942411c8230f3a1ebc5c44927924e1e743d48b8c924f2e043c98b7a90472bd43ca8aea8fbb01ec4c947298e522bc43d08aea8e531ebc3d48b848e27255c3d0895a8dd3559c2aa45b988e20fa40188131028a4b0c09d90468b67193447c4411a316219cad24327929a1a144b0429f8a9e2b420e9c1d3146a0d3454241d3868e0d14515400f801e06ea0b1cc8508e611841f4802700ba058c89a8c8b03a63ccc7db8039053e428c43a913f064e403c88a93cf22810c9e1f4816308e6321489a8c8b03a63ccc7db846100ba0a7c8518875227e00e41f5912d1cde39ac3ee8af2853f32141f48163226a322c0e98f331f6e39c41f5912d066201742398469053e44fc364826909824d8c3ed918b064e403c5ae904b22810c9e64283e902c644d464583eb225a074c79980591f6e0174198829f227e39c4364826909824d8c3ed8867082200e4128885d004e11a47168d1d222a44ec3c4856112c10a7e64283e902c644d464581d31e663edc01c83eb225a0174239802708d25bec12a935d22821f6c36191152096403a0e9caa700b9058e54e8c8b00ba11cc23081632542074c43a8f671f1a012c267829f07e909a6239846104ba2b5a0e9c05d153a322c0b192a106623f4c55383eb00ba4a847e08f6700be36a4019801f1d9a00fc49b829f07ea3eac1fb82691f1a16c439a821503be27040e98916853f0fac7e0847108d243b44938fce84d301742de8f8d042a245c2dc85b31b460fac13489570a02182c30d893f129a254c25b86b313d909a66d18da70e523c2c47486e91875074e38687130e0e256c49d89570ca23c2c9bc4163953a322c02e8c8507d200cc00f802708d246fc553826b04d2058c357829b053e074c0ee8613126d074e19381d329b642fa193c0ab10463e320b1c269004e11a48df826b00ba02c40b18a9d19160cc41938c8d160e3abc4118e00960f009c23491bf04fa0fbc1f591150bf63474583916d2b7132360138469237e09f41f783eb222a17ec019801f042a4d1c0ef862506362c1a193c269066201741f783e9064e17946468da901563aba646c02708d202c410a91bf04fa058c68e8b0707b655340ea8711a6a6585a193c02708d246fc13e80b102c6347436a87110e062c1c8b683db26a60c9a134c05d004e44541f58e2d08d202c40ae8163154e2a74645833108e6118443a8269009632342d88c9307ee3dec7e08fcf1faa216c31c94209927012c1239110991b1b240138469237e09f41f783eb222a17ec23984610cea0a5c9a386250e662c1a134d0ad20723e3478490bb008205041344a9d990a01747e483eb02822a7448781472a3a32343e64a9d990a0fac02e9071153a13043fb8c8d954e384a54ecc851f920174055915f1d420cc4239846104ba2a72645cc8507d20fac6458e13225a109c7994c8b803e009c93c4c87a31a26823fbc1350fed3216b28805c990746e42ab47f780921fda640c495012e14d4a1941d39fa644fc8af89bb1e9d071e0e381d3006931fe09b8f7298f71adc35a90f498ef051c0b0939098eb1654b3d4c73807e10a445b4c718efe4c8a163c2c70186177a637c15b2ae931b62948c34913f14a42c8889e988b050493d4c3f828206c261ed4510aad30d62c8927a985330a461a8cb10f2a))) (q (q (ReplayFast.packedGroup 6 0x183428c90c283db08944e781ed14161874310860d16462be458f87b308162c5c27e8b14844b1c0438f82c1152a270496c87410baa08943728a250cd61e7450d4225a3d6291a0f6c71f0e661c041f4846909fe1874310860d148e0df40f68e0713821d0419190c307d211a4a0690d321b21ad4b9c41ed83da19241f48a9504be0bbc67782252a360a2a28cc345139e2aac55b840b155d13fe4ff838f1422145c0698966871f1ecc3cf8a1b26fe289217ac2e109c2074c324816308e611841f783eb0a320bd49bf9175078619d4312862326ea0e3c2ad84ff061a1ec43d78b4b231e15d44f58b3501de20dc2838b2289ff156c5b18b7716da2a6c3d985a10dfe2d3c2df918f0aea22c44f78b3923c2141ca158b2685eb146417084e103a60bd4134864902c60fbc1f483eb104616e407186bb0d8e19ac59e8685143a29445b68b890c3e1e7c5848b4f0de62a544e7840b167213fc279898f164e034c54d921f23f61d1c10d89f1157d1bce1f483eb0e4a39542058b388d0b0c343cc8b6916e61bcc2d094150b7d16e623984610cea1a2c5bb451985c2138417a81630cca30ec27081d30c920fa41f6872107861d049ba851913a90b8627081d305ea09a40b1847308c20fa41f68a050b72291c170872126fe1d0433a8e0713a90b86575864910462bd457387970cca187c3048adb15be2b3457186f30b4216fc45888ab166e23a4379872d05c20c4ca2a8975081613fc56a45b985ea2814270816307d211a41f5866b15ce16e44118af50c4218343cd8acd06462b8c56d868509fa44ac2058ad48b730bd42708a05071e2a143368adf0dfe074c32483ef07d20fac390917507861d0457193750b4216fc45588e9270a2bac38089c10a335a2467744e183a60bd432481630a32345c4988ca70d76185430f8609065e16e43948aeb14c62b7c57889a329a21be42d087a313b2156c2df8adb116215d48f08ad5081603bc270472982c60bd428c89310e52345c4fd868b141b2e243c98b8493f709a40e9851902c60bd44988ca70d7632d24e7c3e907d6434228cc1d305ea19240b183ef07d62814510851919561ea43d591751436284450b86bb0c361844a0194d1140e28544e7855b0aea1be42d08a0d0b7e102c07788b123c213820e9c2f504d2058c1f4802708d2074c50289fb14fe288465587a90f56286c50886bb280629ea53fc16304d20bd40e98a0514fe1c7c1f48701153a286c3ce8a251c0e327254ec16304d20bd40e98a0514fe1c7c1f480e30cd6199454a89f70dca430c1ac89fe94ff27ec50283e9004e11a428c8a1d0f621e643d78a11144a286c8c786bb14f702dc1614a778e8e5a32531caeb10462bd4a4b8ae68d171e943cc8b8d0cd62e020e9c2f502c6074c3458a6314ee24c453d4a7782c62a7453f872108e611a454a82ef01c62d1c53986a70f5e183453b4a9d8f3a1e64539861d14ed1a2e0e982f504d2058c1f48a9d19821a2c38f8cea998309a41f4872119d51a2e1f4882319822b9c57a80e30d76182454a8ae30d1639a2660c3e9104633043cc8d1516ed33061f48d1517012a7617a826902c60fa401384691a3224c416180b713462a745c287b10f322d4ca018b8c953b058c65f87a50f26500c5c449a382c62bc4575878d0f462bd4a018ada926311cc230861d0c3219c2161d0d904ea3faa0e9c16304d20bd416183e904c20d8c5238d17146a29448fd879914b22b4c51781d321850b0e17a89a30baa058c239846112622b4c16181630066007c457874705f2270490f870103c219ac66049a385ea09a40b189a30baa11cc2308a9d0cea436c68d4a5f9fd6436481d8275065a297a68dc3e9126624b44948cf3868a430a54ec21b07d20fac363866b0c3e24cc48e892d126e27c61a3907a934717542398461126319c430e8c8c85eb09a40b1847308e211841f483ed07d6245c18e82f51a2e24c41ee82f905de0ee41d9875313aa19c4363861f0c3a2a74130821b039641ec4ad892d06a224a2498c91705ea345c13483e904be41f46798031122e0bd468b837108e20e1c096825f048609a41f483eb1c0e434481d81a11262346486c89a3196e3faa4d1c63900be09d49298a5f021e268a498c31d076a07b4145893122de27c268cc47308c211a435d86a70c0619c2679c26919e5345e23984610cee185433c42f5922e0c7413482f51a1e0f7268ac0e31a27382454a4d0f87d233ac679c3e91c11291e23984610c3a186433a42f584d20fbc1f4846907d60bd41da83b90766291c99185fb12a60c9c86c4cc192a6255c3ca8960948f0fa435d866b0c1233cc5238a591982289a679c923045224b2677c22d1cad33ae7038a9499b316649ba4cc18d16436265fc7a50f562d3a65ec98f0f4a25d265bc02708d246fa65ac3c313e120be174882e995728843c98a2499471c8464ec74113810d8e1b18f90991b256c4ab87a512652a765848b0d0f1a2c4253dca7b14c5146654e8a20811714640454b078c3207622dcc5b916dd2a7650287a5143916e65b687a515c50cbe5668b090f4a2c32134c16308e6118443a86c9065e16e419882688b7309741f4871f0e4237b454e83e9048e35e2197c6c902c611cc23883e908d25944197871f0e4239649ee8e690d6a2e045bb87750f2e1e6472e8b4b15ce061c4cc432f87d259441978faf065e1b24239846102c6) (ReplayFast.packedGroup 6 0x42740be85828dff0fa41f686ff0e0a135a37fc99301a62ca228cc3ef07d2146230bc16307de0fa400f83ed004e1bfc0ea86190e062a7c51086110c2e249c5bd91f30f662b0c5a983450a2e0e3c0488f1b04b23c3237fc033003e194c54f81df0dfe1ca65a9850916521c4e28b80d313251bfe0b187b30c3a2dea329c38d0d1d0c0601680b707d200cc00f8a5306021bfc5b281dd0c3a08545bd865321ad1bfe0d6816307de0fb430c85ff0e0618445108b6f124e2dec18481e90e3647cc3d981ff15862d4c40c82bb0742145c27e91e3132603a459d45198e061792180c02d14a602dc3ee402d921e02dc0b183e907da1dc438087670e8e0e441c987130e5214640168a911686145c4c284d701a62c6a016c391072600cc00f87010e5207841f4802d0a9628aa016c79d07220e4c019801f0e021ca40f0834306021bfc34c87dd149a28bc30e89f703660b3c31988310cba00b44639383236e4f123eec3e90a951a661f48083213e06e45264519921e02dc3b88391072600cc00f87010e5207843b3874107d22964552869916d2194c28c472987de0fa42f286192a551a6638080b70ece1d0448787710726296401983e9003e1a62389c701016e1d9c019877107261d040b183e9003e1ecc3cf8a590d332e04041861d0cf65b12345c701240d0dc63ac8082860f0dc405b8771060e06340188471030e04a41b880b702c60fa46598e7d138d0c1e34c868b06e20c1c05b816307d21dc46598b7b16a61e6c5c64699860e0dc405b81630ee2327a345c371016e2a040b183e91966256a1b8c0b702c611c401883d90d160e1c1b88389025a1a62379c705249d1a661f482e123fe271a345c3d9016e24741f48685a4da435a336c3e905c1152eb62854a8cd711cc23485bf876a587a28cc1b9213d0c1e05b85bf0a320f6448e83e9060d14662df80b707d214622dfc2a70b7e02dc13245bf816e0fa4041816307121d644ad45798af224122a5cfb3048e427a28cc91d09ff52441278bbc860f49b404142e1828246c2134c02708d20c1a0f6c70b09ad074e1f783eb0d322cf205bc1ed04d2058c239846107d2152c17086790ce21abc36390d3016e2bc40e9875d2185074e12184fe816f0fa413484730a96118417086710d8e434c35786790486058c27f83e904d211cc2a5846105c219c435d84710062430c05b83b5076e0ecc65b85be816f152c170867904d20fa423984610ce202dc0e986bb08a20f74174828d196e0b0c53681b714b902de1f4826908e6152c23082e10ce21b1c86986bb0d5e19e412181d303f200cc00f802708d241f412f81df1f2219ac57084510a3249c41db80b71fd60b0cb9f466b84d20fa483e83e904d2058c2a582e10cf2097c86181ed0eba2bc2170c54b07d209a47048e0703da074c0fc81630066007c54a82e115be19b43358ae70d0a41f40ef921f0e821a3c5314685835a06dc64d8a848cdb2b7c0fc83e90066007c0ee8a35036a41f2170c54b03a607e413483e90066007c170866b03ba41f4a6a81b3948a06cc0da8a9085c30fa41348e071c122a54861846108e6152c0f681d303f219d412182e107ba0ee41d9866c85c30fa43aa83eb21a200cc00f832115c21894316907d0bce0b842278f0d21a654340a182cd10d221341b6466d87d2430c2398471004e11a401883dd24e20edc35480b70b7f04bc52f454b87d209a47048e0703a607e40b185d520fa152c54a86650cda430c1228cad0c2e146451b454b8b7e152a334caf102c6329c57385ff0f4e2b8c2e8cadb081613f456a45bf84d2074c0fc85188a970fa413485d520fa17440f681d302c60cbc2df854b0cd228dc0d98a87062a0b722a5c16303da09a41f4832f0b7e11cc2308033003e009c0188677160a32542a587ff070e3e440a089aa8b7f0fa413483ed0ba2058c239846107de185c30986770a962ddc5bd878d17020ee48f9845115762a5c1a890c3070e3e440a089be8a971c4c0b1432f959a0cbc30b8ca683db074c0fc826902c60f240f6854b0a320cbc2dc8ca70f52185c586451987d211a42108519281a434a28cc3e907d6434421385188b730cbc653861716090cbe3098611065d152e1f483eb04d243440f6847308c219e433882430d5e1b1c8698f9117da074c0fc83e904d214661708f0c89ff0fa47048e07158a3e4483e859509c3010c422438f8fba2c3217ac2f5171a1e7c5a942f58f561e4c5ac4225997e2e143d88b5283db09a40b183e903da0894160870d05ea38244e087410e8e0e3c8618347157e1e64563438f8792208c1c78a510cd62dda1c7c7990d16296217ac2c107d2344a112c2691a1e09a41f4822521850b8600f802723e908960e981f9044a07b4134816307d241f41668a9b0f621e643d78a8d154a152c54b41ed8e3e07b41608a950d1d07b6380871f03a607e4134864902c60fa411281ed0a26113c6778a951382430c3a08ad7059a41f20f6c1d303f20894134871f139e0fa400f802703da145c04882e119d6430a170c3e908d250348698f0d20fa109c1668a86844b00cc00f85d503bd07b6380871f04d219240b183e908d24dcc6778a95138229dc3a08ad703da33cc55941ed87d21e7c6798ac683a709a4324816307d211a40e984e105c20bd438f8701044a07b428484f70a1a4dcc6778a95138229dc3a08ad709fe0e3c50844ff87d2)) (q (ReplayFast.packedGroup 6 0xc2438d81e9166a2aec25b80e905760e84171889509be102c2dc41b38cf6058c3d4802d0602079c28481b3053e249c289861104050a7e0b187a9005a11cc23484fd0af2500c14f87350a2e144c1b985ff0c221a9a1b9c67d06e62c145038af916022bec55586970df612dc15d89ed16050dce0678697071a0fcc5368a1516b62614598837315690e365338a0b163e25f458a8aad06e71c6c03d80e906e506ce289861d03662c12101cb1116d20fcc59641e782c61eac1f582f50ba229ac9ad8b2f0c3a058c2e88a110612079c30286110c362d145a18aff044a102c2889455130222fc4108202860319ec0b187ab0602174453589e10c3a28440b185d105ea0fbc1f686050c362d1457f871b044a1444382898123e6039403d8ab306e70aec1b94301860219ec0b187a907de0fb44938a7313d6142427e83a316462cd438e838d16be18643818a1b0a2e47cc18481e713162aec15d834b07331fe43fe438d82c61ea401683f306e3144c5824301816e19ec0168033003e009c0188513060226b4308894707e614244d8430793ca0fcc4ee43019246244c33d8513031624dc48480e50c3a151448b429f878a45da112c02d02c6174458b861107e62d0a0d9c02d0c321874067cb5f07e62c8a05bc0b70cf61bcc53a8461026211cc234868f0e3e0b0438389c113c60504330802d07d2009c1f585170a26167492f8c7f019e034457c842923b1033e267897c816f058c3d580cf0de602dc28b8a8d01aa2c5a067c7a50792089454d80cf01aa32f42858b26816f12cc54480cf12f900b60b183e9016e0a7c1808371124e020c0168759171900b60b1830106e200b40d98793153e0c1c0678992860f0e340b1829f06020c1c28b836086e30c0414f8307016e058c1f48af515e21e3c1b88ae686c30bd457a8af10f222b6a180c38d0e0200b409880b708e6118423487710ece278c33641b3805a04c405b847107d200c41b0830103650d861b08163053e0e641c689270c3a32ac302861b07d2007c01383eb171a2c345b7879f16a6145c27e8091071e47c459d4361816e0fa40b1829f0732249c041847308e20e3438f82c10e0e27043a9802d06c2293c19b851887330e3438f82c10e0e270414f802d02620c1c05b816308e611841f4846915ea2bc43c78ae70a32020c4f1875b149d0a7e1c6802d026211c41f783ed00620a7c38391f3025a146214fc3070c2e153c578838d005a04c405b816307de0fa41f68cb3073247cc382829e8c2f0e3405b868a8a9f0e3401680b702c60fa433485110c2e1ea434c80830a9e2c8a30bc02d0c2e0e343348511153e035459446698cd200b430b80b702c60fa43d4869901062a5c067898a8d331d640b14669805a185c4c980cf153d185e1c6802d026211c41f783e907da00c438391f3036517462e88b7b0f662d4a2e8c7a90f562d2a2a2c1e729951466336802c881b1c3465143df8a9e24ea1c6c163059e0c1c646432f941a1e943cc8b8c859f0b3c1978031005a04c423880b7060204b433643798e421d0407189c0865f00b418383e907da0cbc54280d503da2b42197c16307d20fb43cc81ed005a02dc3b8832f005a04c423880310cda04b4a838904865f2cb406a8aa486031c343a3837b0ed10b3e1f483ed03da00b41808747059d0c0659380b7005a1d9c38680d515350b3e1f4813108e200c40d9c12d05c101e6019801f160e0782016c90f060e02dc0b18033003e00b403c8af10ee20e441c981b303b2078438486150c321d9c6498ae683670c1c03c8af1016e1dc41c987dd146901e61f48163016e01e434c861719660c1c0d9851915be0c0450281b7036a0b3a180c61d0c1a18845738ae3159a1e9c2e842cf946a0e34542407982c602dc1f48755060e0b3c0b180b707d201e4659817d8066007c308861d25ad01e60b180b70c2e0fa46598755060e0f7c1f6802715ce1e9c56d84fd15aa05f41c682d506f2145c51a84d71552144c4ba925f0caa2b445668f2f081a01e42a280c9245d05f618381630066007c0be832f159a18840ef417d8066007c334840b03be1834571402d921e02dc0b183e9005a32cc0be838d0cf60c0412c91fe8cf7058c3d2895686030fa40b180b70d32185c3d587a90a320c045a58b5f152e13f459a81b70cf6286a34cc759213d19ee289860d160a102c5b5461787d20fac3ac912882fb058c3d480b702fa06cc30b861d0a3229345af86610cae1a6454b4617816e14641f48301143629345af8657036a427a180c0b702c60fa41b841b382c61d5418380b707d20b3a0bec3e902c602dc65987ab0f521d541838033003e05f496b85b903660b3e1b88ca6836700cc00f83e9004e0fac33d85ff14362d2c5b5851709fa262c92f8b3500f647c20bec3e902c602dc10a91fe805b243c18380b702c600cc00f802d12b61dc41c8839302fa06cc0f087090c2a322c3b341b3816e1dc41c9839102c60fa42a58a5114561ec43cc8a4114b2481c3858a3b01a6062c4b5417d92b6243c05b8771072600cc1c88343005a058c1f4801f03b248840be8033003e07643ee417d94a228ac4fb830d0f321ebc37b81b314b22934167937f106a289c40f94d8805b243c01683010c2e05f41c692d882fb185c0b18a9f02fa18745bd87b30e5105f654f80b70a322d9451081b70dfe058c23883e908d2145c5a985050b22) (ReplayFast.packedGroup 6 0x244c9c9893f01de0ee49ba855b0e821c8413483ef07da080437687010d0e255a100c2cb0059022e016816304d207e4263847308d20fac4b082a9128a08044a9879512ae145c045851309fa242405b8937127e01ec2ff86a3129a0c9c4864201898e0aa44a2826900f20fbc1f482cf12ae0c4418987090cca179430985fd035a24dc4a6835703d223bc40f820100f610aa189c4c7055225140168949016e0e2c49183131092181c4a64313898e0b3c4ab8b3711ce0c4c215c18f12110e2e03c8add031e24a40698908859f00b43088513016d0aa601681630f2e1e6c4ab89530c22186c05b4269898e01e448b8269065e2584154895302c600b43ca89570c42186405b42a98c2a00b430f80b684d3245c03c82cf01c6182430e816312ae09a41548ca284d32584863879712de09a44a242cf922e131c03c847308d20e2c351860d0c06183c05b82ce871719ac03c8473004e11a49ba802d1c5a25bc35386030c1e02da1c4d095048a3e2a154c0790e1a1c2436a82a901c600cc00f891507160e2454a81e11a1a28ac06a899e8817222c46043a9884a0ea21efc541107d0ece3598f9a8753108c78843a184ea3fba047d0d30b7a43a2045c01f004e022c047438f8ec23e7a153c047054d08966d68224871b00fca0e4387877216ea1c1c3e308550dce390874a83bf1e740ef43718082595a1b7c04507ed0d961c9920e86270c4c46843618bb650b21abc6f5241507c60f885aa840b122c9d0406b80d60812143c28723a90cce24785f8865f0ee45a34309884622e2183c03915e50c0e11195cc801700040054301ac26176217ac0411591047e8c3811e85bb092443942a784a21de214fc0412c1d0896028911e83ef584c54141df8d5e339a0e9c139259d06ce02196fa82fb0f8cadf40cfae5a2de203cc07912b502de4a4893707e624ea03cc0b7126606cc03c818d0a120f7c48740798366033c23883ed08d20fac03c82f705de0ee41db83b302fa0f445ac8ac713e6161c38384f1154a2cfc1a892aa80f3077c0d9832107ba07dc03c838703661bcc0e9854d0a9226c203cc1b303be184433c8225070601e46868a410de6152451d42258366077c30886790066007c30e81dd1a1a29042a6899e83ef077c0d9832107ba08940b1829f08e6118433b8d0d00f20e0c0fb429f94821e9c526422583be06cc19083dd070e07de379816303ee29d44df41f78f4e29d44db41df82c6033c0ef82a7005a0b2c1ec83d303660c8438f829f0f0a1e2416e916d2402089423984610066009c33b8671053217fc0fb42dd88e211a415cc16529c10a7e0ef81b308e61184234829f05321a9c2ff867107b2089214fc1df07b20a7a153cb810f4e2d6214fc47308c219dc112c16303cf1d7467141df87b206cc06784710066007c0188611054e0aa433c81dd0dca077c0bf81e715a604bc0a441e794b22a941b2909283bf077c5698a59139a0d9c84941df88e200c409681df212639f44cf41df83be267c1ab8a2e83bf0d9c1aa89a4836702dc499816312ae1e8c0678033003e009c018894102c61e8c0ef813108e200c40c3818f0252244c4b0890903ce06cc49641e781ca0ee40b187a112a60aec39d835707520ccc2d788470ab61c5cadd937d0d3a25340f5892283bf074c0c6890e83a700cc00f8027006225020d9c3b9143d033e0b180cf12b61e344ab417d88e611c417c83b3246d033e3b98163019e05f40e9850903be06cc0f38713153d06ce16081b283cf058c3c7817d03a614240ef8a970a2e034c4c541df96521e3c59141d383a61e3c3c88b4a83a72dec3cd8b5282fb186c308817d16ca1dcc0168471003e009c23483eb161a0fcc59481df0c0a187428884f716a62dbc5108091071e2cec2c0856108163cda0bec61101c6033c3b981630f2205f45a181b30a2e184454885091636034c4c2417d8c36058c3c887730e3211c400f802708d20fac0be81d303be2c5c28884f71302187459785810c0a284404880e9168a01ec187840b03d2515c69b8f37117e1ddc42141df81c6033c3b981b30a2e142454481df036e079a0efc50909fa2c5430881df03cf187450541df92fa00cc00f802707d607e403d81df01223bfc2058605163d074e57f850915f105f60b1879101c6033c1908773005a0fcc57f86050c3a2c0c50381b3150e05f427e8afa82fb06dc18181e9005a0fcc37c8737096e05f441081fe83671c7c23984710e0e27043a9836f0d1d05f62d08719117e1b4c42482b9057629945438aab05420dbc93840cf8ee602dc016816315e20d843c7850915ce2b44308851315be0fcc56640b7805a058c1e480b70ee61e4c1b0832f124e144c2848611161a2ca41f98b64816f256c0b183ef07d61eac05b867b0366033c4db82f50ba245d49518611168a1b5c3a68b430c3a2acc508834b061207a430d8aff044a14444c0807b09562a3418d82db02fa0b72067c1b30cf600b428481e7019e144c0e9820309fa0f0c34e92a328061e2439a874d0ab6145c30e829f060e0e941b88a0b163e25f458a830115590dc61f98a1516b626145988ab506030c240f480e908160aec3a7429f940e2be4580897915f62aac581830903d21bec074871d096e0aec1d09418819f079c0b187a9005a033c1b841e782c61ea41e483ef07da186438185ff0a2e18444938b231436262c5b584fd23e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x69698c9195277e4ed41d681eb01de05640d2880e8f1f0f8c7d5878da09a216a3c3c85b10ce543401f805910ca1f6404081e927f24e6c074841110351e1609a80bb03420cb43de880713f91de63f4886910fe1f2ca9d459f80be167a3bbd67d2a591a0e01f887f10fa142c0f2918b10ce0de4a2783f7232a4efc26686828edb1cb43b547698c661d3ea6386aa8e5b124c396474b8a6a11ea39dc58d23391cde63d805c8a3304f428c473588463e42396c5350c8e11ea38cc7191ec51ca63b986a48e3b129435b8fb68e0f1c1c77e4031807e00c21d4c04b08460ea4211804b2a21196646a8afc8bff1d640da86588aeb460c8ca4521a4de23f424986a725a217cc2ff8781231214842ba85248e334c148c5887d0a7a3f4a38bc0851ecd1c4e35b8f668e1b3e2caa28f868e131adc7664707954e41f2382c42327c11c0e15f827a881f1c6c38e840e85770aec11f46ffa7361f1c98c46fb89264f7c4c846f78c7a21c237ac01b26491bce29e8fb68dcb14f479946a38926186c34b469d859a036a34cc5ed1cc91a5e24993dd235e11ea2d1c3f707ea1bf426485a28d17124c04e885d0fb616348fe46878d6e1a1a2e1cba92dba2e5a075c0eb0b851a1e2ca952e8cf7462c43e853c8cf3389c422466d829609ac90141c7a6de298443f93a51c4e129200fc01f038d19ae00f8c8081e3007c07841ef803e07ba334c01f1279198600f92c48ae7007c2b9465b803e4b8230fc01f2add187600f894e8c37007c9c74619803e4b4a30bc01f2349071600f81c488f7007c23d4035803e00d2309c6310d66010c12a936f12e61f6c5308e4121fd02160df80850a79184622592b68c0f097ca2046058182177a2fcc26b0471179612288c88bb3412c2e8c59510fa4e1a2e0c59503d916ee35b85952689167e2cf928c8b735bfc52a45b7a60a221c52a45b5894e01722d7c4231f5616f402589b90d5e54422d5c53d00b9154e26785528b4b292443e45a18a7a1d742ca949c8af3495c8eb45618a52163c2aa454f88b220222a6c4212e150f5610f83d48a8b43dc19145198c7214bc196880d070503b60d0803d00b20f8c43f887d03ca3ff400a886707ee0fd4296939b0b6e03b228ac4270d6e129c3ac947f175e21fc0fc85e70fce2b3cb74450b807a01641f1887d057e21f425588670e36543226fc7232cc512ee01e887f10fa22040f287d707ee30041fa44b7848a4bea259c563273511ce01e842707c621fc43e918b10ce10448ca93192a1a4e6ca3f82770d1209e407781fd10e2474423944ab807a016421383e310fe21f4440918b10ce1f5c8ca93192a1a4e6c04081eb075a03bc0fe883b1086203c45f85e90b4a21c49e1852f02b111ce41d852f1c9911c61dc937488d3163c99c446180760c4a215c0592316219c05388932a19104e12d8d9524561b2410a82852df110360ac852b101e224426e438b807e109c98283130fd20e2ca0843ef807a109c1f6c247265d09ee0d082490c6609ecac143eb86262ac21f4c42707c656ba1dad3a509410ea61fb841110b50e3612192fa871707949b08ffc86f300fc1b2c42706af133c9cc434fa74a444a018c4272a7654449cc8baf10fa220437e85a110ce1f5c2e0939b071a22c40748030865f051455043278f7e228a18bc057007a52046df84a326f207ec0fe887f10fa1f9c412918b014a03941d687bb03420924319939d0cba196c39d86f90b6a22cc1f28015097648b2189c05710fa22048c587d7014e02949ec92c104e209b4072876c857f0af415f87b88623054c09d92c881bf0ea486e84291e1d036e06f800301b50bbe5f58ba5069e2f7a167c3b505d20c5418e940f1f1d0aa600f8a3d20021e1a08dc06d27021244135811b083d080e21391d8840351249f941eda70e4cec2094163807e4ad205bc885114a1eda045d2a11f0901e61168df2806700cc21184291e6d00ce0459142805b00b421284231e8100b679c84292289009e174831703ed007e01381ed005a007c49d802701c601e43858ca3055251340b1402d8a120b3a00fc4c7005a007c0f680330a2e080405b4033803e07b401984fd05de080426382a9005a058c4a4820307e61e6458442ef83da01e41f683eb0e822712100c2a902c6511401380790e120802019c01f098e009c0f682cf0a41007e15481ed0a26145400f830b061a263a00fc079003e00cc384894880670aa4013816300661e643098b628067009c07180791946184c5b4401f8dfa0aa40138079003e03540698963131e0d94396896b11d24824595401f8b62009c03c8033003e0bbc54d898f0e1a03444e18365072229bc16f831703b90bbe15481630f320c440b182a90f320bba188c02701c601e44b8840d132d0bbe03c80d112c2243c49487410d99009e0b181ed004e01e4499895306221ebc4ab870119460bbc66c431182c6009c49989530f3a2582134c7412d1907b60b1802704d224cc0f6894484d301e4380826912890aa6013893284d3009c49980790f661e7c4a9820186f225820f6c7b112ad009e013893b00f20fa41f681ec8117109479f4031a3c22332013c26900f20fbc019801f07da009c018816301161c843a0832f05522504188895304021eb4376870112ad0c4633e80790e821c841f783ed01c61a5c376894d0e121c04386894912ae24a446f959b27090aa603c808b231e) (q (ReplayFast.packedGroup 6 0x261c2f3974490274d3c2138a6110fe12842ca902b0c2640b2381c1b3038e1124066804307c62a9c38185d329f212042638403002e204c6eb9115048e02743ed8a6110fe206c40ed4ed1e91206eaa2853d1e95204e22485d30902100c00c94f909aa131c3648aa7019a010c69290fd2502091c0d0934f028253b476a973b0fc61f8476e82cd0eaa20543e18851236e1db40dd836d18ea3b8440e92dc8e072a9c06687031bae206c40988738d86221a40dc043048e02743ed83e30c2655147a348139e9a15947a44703954e3b7c9b78a6110fe2a9cb428813094906ce0e381b3048e0f8c3818059084e1924021809d10ba4ac499787e30fb61f7c0fd87c310ce1f5ca21939b00fe03a4b7393648e072a9c19880431dae34d46eb92af1e5a3cc412396cf013906ce2a58aa710360164213833100860f8c04e87e30fb61f7c53087c310ce1f5c43f92b128864e6c03f81fd03f61c6c07481b32016375c35591368367010c0d9870290370cc476b8f2f1a6a184c439427b84f6206a1fdcaa710ba02743ed918b2632219c9da8563265e10441fd8f3081b70b3409f80da8443017c02183e3013a217499787db0822462c4339319276a158c42181a4841f1b0c1988221009e584c1074887850a137c9574873a55e3cc20e3c1c708460174423c595221519fe1f1867e904356cc9d943ed884643b44dc8fce876b157c7b141c7876a20840e38f7d07da3af47cd88471f32301ca7c884d1f2e166424084490ba6100c00b803d1ad6359c5588baf28fe11cc2f381f91eae5d043149603092a05a427b9430909b109c41b4847807a109c7cd83b314aa51fc43f87e700ba17fcb7543ed9f36479c7cc8f7d2482277c7ab41c790420ed41f681c7109a3c5a0e3d08723ce071c87a43ed908e0fb44268ef887db211c0218873180e010c1f64873884e49cc2d5809a909b109c9d29338908f208442391e7210a490447b8fda90934744a564847904249048f3861329123fca421c1412dc919fe41f88670cfd20de31c874e904341f41da882121b120d61f1954490433e44a3e85ab94c221fc2d544a98a7a428a1dac4a910420ed441a82931c12088c7f548359e1a41f4213803900ba1654a5e44a990420ed441a84a923ce49047f944a9845a112441b84a90c7e1aeca7c84810ba65cec26a84030032007434c86a31fe2386424b861b24dd12a611688370952010c78a84271a1a4e9442e44a9889242147ed8de30952420a41bc4490b1e14a441b8043108618fc35d96a9101e090c97488a2908711a478a48379df211a621384688953025c2548b1d184e18fc35d94f9090214d400e84d50d321a5a41ac8352482071c7ed4835838e3be401c883182821f721efc63307be2cca410c3b510423e42111d16f04460222410c44905263d5c6b68097092e20c47cc863f0d7653e424085d32e76186c201882124dd20c69208ebd084e112432488231f2e16646868263274a3282411c4270ed1208600e86988b6b479c9208f628b673e2431f91e70d7614a42c78ebb101e109c50445219ec2490476343fb8d163cb21dac3fb076a16cc290907d21aa124c704829300be11540e390d70c7e1aec9a787db2316219c053931904d6052c35486a70f02179c2f685f32312105426c85990f4d1486226804f23ce0a4c02f85b51c3a43bc4e9849300ba16549a787db14c2462c43f80a7094a09ac35786a90d4e1df42f685208e4f1f6c9a74679865202e497845b580ba1adca5945b387f60ed42c785b320fa010c2da90d70d76344402e805f00860c4481d855b07c6462c053931904d6052ca3e87e1236e171c043814703421ee405c85f5824e04a4482846b2645171e0a296828b6b41f40218a290cf116ce02f83e30aca4d3c3ed810923ce421402182631a1a06843dc94ed01922e3a2b2c58f0a5201040a0934f28ce49ec2d987da87f70ed47c883fb1f2e149624991e71f3211340278d6d0526126c08489d30b323e7402e86b70b2a1294442887d114a462c33693190ee61e043be814b0f6a16d43fe872729c2171c545918487f7479c7cc83e30a52017435b910528c10c0e249844d009e017c084859913ae1ff4231877d1fd216040a5816502d60c0c26c856526321ccc3f5852510d60fec2fa84148ff313643d3c5830a461cbc1b9472990d2229c394466d80be462c43380a70cda4c62394c4150ad6179c39445b588c614cc2eb89e6876b16d411683b50ff23c3477c8f150f4e1204b5480430c7e1aec3388243013a1d543f091b7089253e49398403098e156400c8808903f18fc24085d32e760ffc3aa84c702821562407c4810ba65cec71d83fe90131aec31f84810ba65cec1ff84030e16007434c86a32aa51fe61da8ebc8e7749bca7c43b58e7619f421383b50072109c02f83e310fa2204285918b057e1f5c6f088f48e77109c33e8f7d1ace35ac25583b48b6b1cec09885b51d7a1fe477c47fda4de03da2dac1310b6a389c55e473b8e763af477c92730ff3010c3eec68700b91cee213803b0b6a1f7412a873b26dd1f766f08ddd0f974d3c53083068b6b109c33e85b51ef91cee42e8a610e751f1e2c990d48f7f1e0435447bb8b2a3cca3d5c5290b1e5274a3047a78ba63c522dac50b0b691e8e18986aa8f27462c43381a4836b02040da92fa8f23017c1954047808e1e122d2c5a50d5511e602f83e308f1) (ReplayFast.packedGroup 6 0x45e06881b3084e071c06d811703d70cc46eb85991ab23d6c22494f921fa13547ac82df059a33240d2c5951ecd045e01e84270662375c7b186b314aa51fc43f87e70a4103b6076803d084e20ac42d918b10ce4c640d2878f022e11e2076c03d00b2109c1f190ed07ee03b48c58867057e12cc8ca931928864e6c9c3815702aa1c6c0f5856710fe220443887d70d12020446d81fd107903b6213895e81a303440d9842701b603b4382850b094216547e747059b1e362c239872881db06cc07684270a161aaa2b1c50b15610e361c6928481db109c076841112bd12ce8c5886709664c62076c42707c62ebc558887d2316219c8ca931927361a242b18567268903460d9842701b6071c068870501da43e434540ed884e1c4c6c58d8f01da1ca629e8fce8e27109c9a04705884e43e47b045ff9b324aba2fac7130e0903460d9842701b6071c06885f50bfe3ec434586c908923f3c35a8c028bff109c42687030902174c36485ff0b2653e42248c0308062ff400b85092aaa445460287890e131e54604470386621c222fac6c907c63d6c7b086ab0b1e14a443f887d113620fc224862f101d03460d98427038e036c19880d11ec636647e592af106e3f42068c1b3007a109c0e380db066217d406887030bfe1adc60184490e1335e49578fb48d170cc43454703884e0f8cae78f6081a31abc3618ab11f9a3f5443f858f0eb214a444d924d0f5603442a8468b9b224abc7e645ff86623f546d492ae8beb06cc06d842714aa21fc3f3803d0d6651fc2ff85f51f9d17fe318874e8beb17fc0df45219ece17fc04241b381b6071c0d98515954e3aea0d9c5150846036c0e381b30bea148476486c90b5e3adc3458ecb0c7e176624985d91d991a2e211863ba8b63b322d7c3311bad14862fa8d2108460cc4adb8ecb0b5e14822fac4231d8e17d475b8613a1da17722facec71a42108c19892af106e3b2a290d2af1d6d14560e380db07c614543098aa7066234849578ecb1d823b2424085d30d92028c2fa83ff1bae1484940954511320fea309c51501b6071c19885f5154e3b047648d211d6e1b242e98481250a43f402f94f90806090c26a928125f6006c00c801d2e763b2c34c876d24de3b1c3a383fb2426226475c918b2bea58b22fac449154e3b0228ac1c701b62a9c12486331d9a165426dc6b70eb24112234c70910910c1e0a0939481b75cd406d4221848e4fda08ccaa71e05036e06d81190442071c198846909b6109c9a7803900be0f8c3ed8a6110ce0afca21871b060d136e2248aa71e0634ac26d8f050d92174ca7c848121fa135494084032e7600649a7876d0fb64c1c78344db849e010455393311e1111a60e384690aca2a9cba18f04844304640e3833101b6088428a8aa709b6109c2fa86c911164d3a2facfe51bae42da28acaa709b6093c01c8427265e1adc7f38dd72175136e7818dd71da1088619883e308d22a9c6958ed1255e163c2948f0708763c1402090fd23023bea08cc0db038e379c6f5811903663bf421387ca83672a9c0e341199bda0cc43838fdf084e4abc850811904865b1484f86c92d7618e41ec874f05620ad484e828102ee45b208cc039084e0cc442e858f1bae427208ac1a10c66494408a823e8207033408140db8366088412380da81ef4d4c07b411586524b1a06dc1b3008602743ed918b2632052c8ca87e1236e1f7c3fa87e3102a04540e380cd00be2a9c08c86c929f2131c26d85150b32577c87e948301b63c9228ad2fb1039136e22485d30902100c00c8809103d0fee2c78529101d04660e38aa7008602743ed805f07c6046497d81a11e9a1ee436180b907f616647a7859509a2541c05d8ef289a3391413387710eba32ba1fdc7db23164c6405c8f4d1a8a052c8ca826b14c221fc3f091b700be0f8c15f8f470622163c29488f928c23bcc394862f0c7a18ec26d84d111b21ae42e38e45028e049c094890508d61aa208cc043013a1f6c8c593190fc61f0c02f83e30c260fec1a1957d034218cc9ce87b9107e1cfc08c80ea87f74cc404e87e3120e099c1fd86c30a2a1a2c2cc877109821d8442b849d195d145628a8aa7083a05143438f4a8a2b298443f87e1236e126c2c7852928c20cbc6e043fb954e3c940a286871ea1036e0d0826d059a036c90681ba87df48f4353411583660454110c427048e088208ac1c7036604541f782470a2a18fc021809d0fb6462c98c814b232a09ac3f091b710ce2984364833100be0f8c55383fb1a6a10840d087b90bea3cb42cc84930cda1a9c3c085e70bda17cc20a93530ff117d68c59319017234cc33e814b232a09ac43f805f07c60afc2ad83110b1e14a447c94611dd61ca431d863d09b6134446c86b90b8e3c6c0a385f489a3214c26894ec8a2b010c04e87e30f862a9c71b8f3087df237408ad36f0fb6462c98c814b0fc61f0c12a805f00860f8c55381a10c664e743dc883f065202e408a8527025e3baa13dc7c91de506ce0e381b30e06109c13d8891019a0fbc357888707de1abc0668dd70a2a5c9c2138a6110fe1284355859522c91456213804304aa184c28a885d0b1e459a13dc89307de204cb93867d00b2109c02183e30fc61f6c3ef8a610f86219c15f87d710fe510c9cd898700fe1284355871b03d203a40fe859504f5224e21388918d925c9c445c0590fb61f7c43387d72886))) (q (ReplayFast.packedGroup 6 0x129c34a937910fe21f41d6886701de4ed20dac0c90102017c00a80d11f323af47c885d50d76086c22a84230c4e06d402e40c98102034449584c7002a032475e85251f2e017435b8a7111865182064c0d11f32184475e40819eae0204324849b0abe3e4404080c90892034402885db0806118c49580150b920a4c6b6882324de080c7cb40819eae0324213801501a2126c1bc83b5002a109c33e80810b2a128443e886728861c6c6b3806b1f21020600a80d10d76175424b822d00b2109c2e481ad07c60fa435584a11f6e163401f81c70faa21a404041c79b46369c0e343e9802a109c33e887d10ce510c38d8fb71b4601aa1dac3b51f650206a21939b0102179c26c81f9064618947e7872f02d20dcc2c14379845a17240288db10bb6112449584031b32131c937846304063f2c5118131026e050c7bb8e45066e555a064c0c91ead06d62f385c081930054068849b036a192406492411d79080e2cc877d251506d600a849701a2126c11681b5019218fc35d93dd020e3af20dacdb10b6a3b22064c55f1aea35e40838ec080d700fc02c842701a206b41f1887f110207940da81c70fae513c1fb81ed0102133426489ec802b01ac00a8fd12d6e01ac1f180151fa20de45538ecb084e03247b2805915624de443f887d2316219c98c8203273503266ce8dd7019257747e6438b8a5e575a1bcc06b1f35080e1d680ef81de18cc916932d10921032064cd9d1bae56b47e6406b802a0324198806b0e322a9c1bc820314aa21fc0f285b70bba3d6a1bccaa701a208541bc84271d6e3b3433d930486f303442ed80510892100c22f892b0c621acc1f18a5510fe21f4402886706f201645d7939b0bce13643148509106a0e2c01891932766052c92d8f52871716dc7b043798b6e3ada035c3790d6618c41c58a55110a234cabd887d00d62a9c1f18dd7076611347d88d8b07d1113631886b310910ece7608ff71d8d0e2e55383e3084e375c4248ec680d718c43598a5510fe03442ed8051154e08541f184491256375c2018e0508be0e2c5d785e700d618a428487330a224a7449a8fa687174f0c7634379954e3b2415fc4270c721d3c6eb8fca8193005406442038936102410140c98192108c7c880c9084e3e6406885db1d7a086c084925f141e090c042805c819303247cc85b71ead032606880c90842109c8d18ebc8193126c2af8f9101a2032406885db00a23e6452a887d10ce18c41d983e31d7a4e6c26c85b91ed6057422484031092117c0188f968347051c19b812a819311348d14031889216648cd8402802b00540188f651b3e366c32480d1035a0f8c0648aa71d96109c6d88fb5007e1a0c1bc93870d5616540e387870fd221a4883944e81933e6c00ac0d10baa00c432483e309720afc21380590716096c364963126b2142c23c8521007e543c1b28081061e104442d887d289e0fdc25086fd0ef2068c06480148a43109c1f193050c721fa43f5918b0e9e4cb4435887d1f623dbc9cd84a102c25702285c031057e12e47ad83790d6a3d9a1c5c031057e12e406881ad1eae359c6b5838b1f210afe25c80d1093610242858aa71d823adc15f93088a171cd47ab93091f2112e66d880d089571754507447394de0b8e00d940a806300c406894871f35071e01f81e5036a513c2d1853f10e100c60e382e300610ea6321874a862f1904ad5403181a2521c32481ad062e301c018431781a236c4a438f9085c721340e342bf88424adc8ec41c7838e572406841c781a2521c75e41b58a5a1bda0d9c7e910d221fc87241598902185a08bcaa726523d2a076c14b01cb14bc41940db878a0742068c1b301b6034407291130b2a3e32072c1c701b6034408b8f8b0d8603b47c080e50366109c1988599003209e47c68f8910fa129a08bc1b301b603440768f811abe358c21384490b6e3e242e98481080600dc18993691f1903b607280d1038e036c1988dd71ea9039606d80d11abe358c0d984271f0e039401f80ed0f463d52076c0d101b63e1c0d980e51aca071c19892af0e263e2a072c0d101b63e1c0d984271f0203947c5874f089218cc2d940e58cfa034406d8f870366109c1f186ab0e1a21f2068c1b301b6071c06880e501da045c0ac86c9084e0afc4dc85dc822f056402c83a9084e00f408b41598662375c0d2911281db05640da80ed2ba6444a0dac3311bae17d47b14159884e56dc01e80590662375c7b183a9022f11e40da40e581a206cc06d81c7022e03940ac82e30d920cc415f80198ba612042248403003a0064a7c84d50c7e1a64351973a857f109c6cd8d9f057e3f52171c4271aee35cc25584a10b2a3eda0acc0e5022e03440d980db0ac6109c0ac8d931b2e3f4c15fc4ab2c5d05662cc86af007a016421386b71faa124c13c87d300fe02040fd857504e2369c6d1855b084e03fc07e8e291ef60b8c9d9881109b2056437f4279892647f20f5d6b7062d039608b80d10366071c06d80e503d611242cc803d00b2109c198847900fe03ec60b838c83d735dc6b984730de503962ad803d00b2109c1f1847900fe02040fe81fb2d6a2ac45d7887f10fa1c6c8c58867057e465498c939b04f21a2407281eb10e111e621387d30fae1044b7741eb89724c9a08bc0d10366109c0e380db022e11e41988dd70b3207ac2248f631eca1b0c7b385950d6e33b223cc7031eb5) (q (ReplayFast.packedGroup 6 0x45c0748201002a034411784a30d5e4d3c3ed84111a9a08947a6427985aa0054184830f0942163425186af022e08043ed82792aa50c3e16a801510fe2984184c04115c90b56068822b01d22a4c100801528ee21fcb3f84a0858f097c9324117858e03a411580cd040208bc2518a550d6e0c0c08b86ab05a90c0e1008ee2822f0b1c11784a30d6e08ac3558116845f08bc43f42dba69e0052163c0e904560334100822f10fe0b1c76f86ab06050b1e07480d109461abc115825b075e4a9c25080cd040216546a89280845f51dc00a4121900a298409d852f265a1f2404f822f00060482115c22b14c221fc2518e2704023c540688db101d108ae115820124e508ae00a82138082026a0ffc2152c4907a613581b3842a1b0c322407f842601fa074c01501d208040d981e91e5e08040d980150282093c04f87e3120e432479941e9840207a40d98f0d01a200540a0825b03fe108410a86c91b2a48ac2ea961d1a924d643998f330b2a1d5416d80410722596cb6d927a83ff08040d9801503fe3cc4a3b8eac83ff08040d98f0d0c7e1afc0ff87bb094107fe10081b3002a050443f887d14c2462c825809f232a124c11588f91e5907a600a82c701d3050403fc0150072016421380d1035a45cc55e87db0fbe298443387d710fe4e6ca21898700fe1aac0f4830f01d207fc40c8b3723c21374368852b0cfe17a2163c1b3058e0cc410083e31dae34d41848f2f1bae4abc796844d1e610c260d982c704023b5ca4380d08607375c7a342d59bae3d22163c01505aa09c400a82c700721f741168015058e109c8b98a6110fe12842c680590fbe1f5c4c381f90fb6219ca2185e72736136455e86af06061aac2ca913f01a2403c2ea83170c4a1cbc89d8169092a160c1b98584858f0b1c181c30305aa09c400a4303802a2b04713801508460f8c9ca87db0fa2298443f93870a7e20fc0228867081e1f7c42f80d1035a280431e85a285ab00540a0801505aa06cc16380390fb90b5610982d483df07bc25f41ed80b2005421181ed0e360c2216ac1b3002a0344163842722e62af43ed8a610d5e219c43f939b09421aac26c858d0b2a44fc12f85d5201e44ec9ac8e3912710b1e7868201954e0802107c21b0212083c37a9508857b086c084925f0a4615dc50786530d1e0e044cd42018426080400a82bb80821f72100caa7040200542d5934e84e30514043421382820052100caa70402084c87a82710402084c70e822d01a2013400a85db0b9224ac4e989e7098e119ca76830321dd09c611682010426034487a8ff31c3a041a109c61101a1083e10d804d08aa042492f93d100ca0f5c1688710840306cc86b81b301a2086c11680150baa436470486bb040210840488627010e179c0a2824b00ba027c2ca875d0fb61f848c58867236e5a0c2aa90d50a4e124c0838feb00be4c6420a814b09b24892100ce09041e08047f5420f820e0342048c21b0d7635242e485d51c0a013412f8a790c0e283c95c935905aa1d8c04886ed0a0a14442624201802a05049a7885515721f6c2c6858f0d5e09e486a41b3ae6a00520d2c2bd057503d63bf86ac81034adc28392a680d709c41e7401581ea0694213806b01020cc400a80d107c606cc1008ab109421abc35b858d1f9e124c13c821510b6083c3f48869232a4c649da93bf04d6052c26c85e70d361a9a107c5c9092636a42c68633245a4cb4293853f1ef6513c0b093b31f6e161c27196ed0efa4a62100c1b301ea0694213806b002a19f431983e310fe21f49968792836703d40d2842700d6020400a83e30c6606cc7b084930b323d9c35b8595094e4d1443e852f10ce20847a941b38cfa4ca434540f5834a109c07a41a581020cc400a840901a2126c0d281b3084258fc8ec8d211d8e24ac24985990b921b0c10a81c7adda13dc0dad26f0efa1b720d9c081154e06940d9806b002a0f8c7638ecd0c66124c2cc86b70b76149c10041b3834a020400a81b3154e02020d9ceb726523b1a0d2c0d1010203d4210806b07c658fc319846881eb1da403540cf8892083a035c0cf034a005433e80f51b26365c03595d3270d03d6068808104b6005431f80cf034a00fc1b286af01ea06cc2ea8e3927a617420d9c015019e069401f83650d5e108c07a83ed0bb9033e0d28423019e211c7e940cf834a108c07a8081002a034431f86bf019e06cc2ec8ec6819f096c35f863f019e084c36a86df27ba58943b59516836703d40d284230c2506960688015010206cc21381a4836703d40da81b31f66366407a8331002a03440e38fcb092616647e98595094221f44339449277e118c23a85350a66179c20384cb2b5649ba0e3c0d11b2e364c07a81ad08c21aaa0d9c081002a0344549863f0d7e096c0d98fb11f6e124c2ca904b273d06ce6bc863f00be03441f181b30b1e14a4355887d231610ac8259319251a117c23595171c72052c7b78a310e820b1c0988128836b020400a80d1034b06d45498d79034906d67d982c51d91069654980cf1d8103d606880150102071c0da825b01ea35640678eb71aa6355c33e806b034a4e1a0e3c081066200542ff8f62836b2a4c12d80f51eb503be9968f528193163cb304081810203241a78f908103020406480d11b62109c06881ad1ace35ac7cc803b1c4e0faa064c0c90102017c1f181b51f22108c02e85950d6e) (ReplayFast.packedGroup 6 0x72292c58f1159148e357946083570024964402b805606aa290c0471f25129e7d69127225a010c25340e9899e03a46fd450b848e3e4a26ec4dd1f06092c84644dd848e5aba109d2f50425133629485911e31132602e968721cd12fe2948f18897304eca13939689672984a9990d4894f1d740d84469848e3f6a230c1452a5d084e0238aa704264372226c2610ce5084e02391e7154e3e4c868805d0426165481e93972bce1f82109ce0d0c9208b410984cf0829003e166813f001d1056a7690de882304ec81e4121824221fa206c1491cfa242a167c2cf03310fa62c8852927450f3e43f889b0191031637180c4875b548c1ce40f181e20bfa1a7c25f2a4d0c0e1d68f5e855346e42b042798a5e04eca1c422b8ce64d6499f400f801e0372109c455079d024622a8090808f084c0234223855204ba109d56d0445056e02f801502b6415c795834f225d056e02f80150812011422692a1062200ca074d4a10ab1011e111863f0d7e011c00a825d2d5203a47d7833128e211e47628f5f084a09e2074c223008e03a431f86bf04ba5aa4198801528e211e41d6821302b6010c20a8d108427426c2298f0082b7017c0a382230d7e51c412e96a9002a0f8c02182131e56091c0d0809d0fb6240c8c587b904d64c6405c814b02b5084e021805f04461afc0a383e3048e06849fb87db23161ee498c91950172052c135815baa1204a42358a3d264503a6111863f0d7e011c12e96a906620054a388479075a03a420a87db045600e43e4846881d30054111863f0d7e0974b549471066211e402f836528fa1f6c8c593190606017c00a8409089a4a849468032808f088c1988015008e084c6c48f8501d2007631f86bf2e76174c224801d02b6057c8b68e0306f25d02074c0151f5e005431f82230d7e0cc423c8f5f00962a9c762840d07d23f0c24980e8881b005481243e9802a18fc11186bf066211e47af8aa71d8a02541f4889908210fa62948425096648a2109c213008e005404a822306621afc31f84791fc60514a0287e1236e10341d6d00725421094b134213808e005404a82132d26051404f863f04461afcb9d83310fb6462c98c9195029609ac26f801d8ba61204a7c84490806006c00e869907031c2c93787472c59084e00a8095028a0e0420a87db04250e0600a8223012a0514b49801508c21f848db8381154e102495080332d0e384a023c015012a011c7b99033028a51f43f091b704460cc435f80150c7e113482b973b0eaa0064a9f83e8808f39f40238015012a088c99483ad2d26173c3ed918717ad1056433918b04461afc31f849327ba0cc402f904b26324654210814b04d61a9c99185e70be617b43c0841509b216649a987a6808f088c19886bf0c7e011c23cc49727ba4aba230d3f70142010c84d43ad87c63e143c88f5e808f005404a83ad002a02541f1805f008e017c00a809507c604e4b4984612dca42ba234c44d20ad11862cf8a4900064a5a226d2a1084a2a9c77743ad9ebe5a4c7af901b0a620eb2023cf851f8614c4023442b827a3dca208d6831f910fb63d68c4e87d70104b2443ad865a1caa1c0d12f2d0644d21b9c16b11c50c3e030821b009a0a1c911422386e61aec31f801507c6088c1c08141269e1f6c3f0918b236e4654869830f09025cec81f86610eaa0fb487343818446017c1b98015081201141498141269e4a846fd84cf25921f6c21080df0b62052c8c5919504d60e0487385292792164402e438182121aec31f849327aa16649918381075a19d4112867084470dcc35d863f002a05049a787e1236e3fbc04b849704460fac8694223802a3fbc70a829306e61024950822301bd103e3aa83e8881b1204b9d86610eaa406c1f6c52907d10faeb9d91790eaa149c1f4d7230aad0f3e330859902c20e021dac72d0d2d03a621280e8875b124c23d88e329c22a2c8fc438189261aec2318fe911c6160ca70877d09c62a2c4ea86270c5a0de62f9863686e700547ca43659e0240cc857834f80720c42187d1870a5e470411a883e86074f8c82b42db865a0b560a9857885532b4c991427984ba1afc31f80151f5e012426780e90926545c7e18755113e3f22117c315032908ae77793971e5508963c082018e8215ec2be820104d2499c28f42018726567a08bc573055103a682595e281a34fec353407f813214e423d401580fe03441008225002a0f8c18487e30fb6241c02081410d0e4dec13c40d1844a0b5435b80d1040203a408b84210bb6162411586c3042a18b427b80510806118c22f822f00be005428480410282159496493cb1e950b5616d87e30fb6241c16a42db844a0c2400a42d5802a08941f1827987be519a117c225002a09e418487db14c221fc02081410d0e0c0c11780d101d22f7410083e31ea2375c40d4279845e0804112801507c60b6c530887f0fc6241c3ed8f170d660f7ca29422f802a0344115822501d201040a086870606176c375422b802a0104418822581a203a408b8421256e080400a934f0fb6462c1128f4d260a0344074811708424adc10080151256131ca768f47045a3b7c6eb8f14844b080406880e9022e108495b80150bb64d3c3ed892b098e53b47a3804102820144201846508c6117c6a3822d0b9249bc3be82031dbe017c964866d02965bd208bc22f022e09e410084a314aa596208bc2790456)))) (q (q (ReplayFast.packedGroup 6 0x10441b244ad8d7e123c142852b15da4c8c14ec3c526e9022e14b8019003a011c852808b08420a72045c01d0032022a14bc01d00323e1404a814504263c0401c809b0fb6462c02390a5052e3f8c9498b8a852f006400e80472b85007600c8047052e43740238019052e3ee435d82131e6a12b4808801d04ba5aa489283e1018f015c01e81a1048e26843f187db0fbe240c40a87b90fae09ac06381f907b20ab2063c247034200f40dd80c7038500760238fb9012a4d8c3ed91870aba44940238095003a2f5c830401d808e39d4739801c8abb011c79a855d254201ec6fd81b707e643322aec1a126c61f8c40a8251007a0b340dd44ad852e006402392e4852f425c35d848f0c7e17c42178b8b0aba0a5c00c8d850d76123c31f85f1085e4f740fd4297a12e0a5c00c8213095a1aec247863f0be210bc5c5855d851601c498044ad971609aca00829d08424a8479584ad200d0a7619886bb091e18fc2f8842f27ba27249eb92cd22da547a14bc019012a2e2c1358213212e0a5c9b187db23163c445a88fee852f006404a82510d76123c31f85f1085e0c8c9ee8b8b04260cc45698297087a2724315873325990a5e10f8297053a5a9429fcbb5176e0d145dc4521a3725012074ca612e4d006610980e90032011c77f852128023bf2290cebb09a6443c781401981d2011c00c8f830a4214fca008f808a7f163c214853e8a43011c7c1910f1f0d006607480470a42006483f4159a36e0fea00cc0e9008e14846f880390c9208b435f81591fc2015cb9290990032429c188801d206114860749725212e1574294858f091e2e2ca0085f104d63f7c191852116a11576a00910f213914ae35f848f050a19a4576857d264507f6775826b04723c6a074c52b0aba03a410981fd1da6123c2bd858f0a522e2c2f8826b06461dcc980843d00aa1594924457ba21e3c4a295c52b01d2123c2bd858f0a5217c41918773048e52fc4d087db084222242b992488af714ac2ae80e90af62e2ca00826b0b46167c5a888fb190d168e2d185b3a8f22d422d1d10f2011167e8878ff08b130154980457b8a5603a42bd85952e4a5004887913a8af703a4247863f0d7e4f742958649045a2e2c2f88283297e10844e493d7259a45b4afe4579981e1e846084575827641022b9c4d90ad514ae295855da12e03a2295c0e9091e1924116863f03fa15cc2ba86bb280217c4295842f0aba17c46ac8c730b624c0421e964d1c96188a2bac575221e3e5a2bad4010a721aec2954573842603a42478eb7171617c413583230ee6443c980843d1d8e0154924858f0a52159605384d922d507f60fe80e88abb443c7b041fd891e18fc35f93dd0c9208b481785f1260210f40fe41fba60201bc0fd452b9eb614ac8878fb08a57015c247863f0b1e14a481785f104d60c8c05385218ee61fb48c588a910fa15ac35584d90842492223cc1432d051046a1b8431002e008461341fd85064f5c0fdd2cd22da1ccc6a140e9842607ec074815908f25c9407481fb02b214849d28043092e025c02386bb0c7e434486f848103fa1984208452183f603a40ac8043092e025c023863f0b1e1aec868814103f912862ca8f3c88f3011c787440f8982528c83441fda2f25cec293855c83f703a429081598c7e1afc324822d08f103de44d83fa80331924116801881d3084c023852b01d203dc0a8d2a108523bb42978f3d0b2a3c6207bc213008e14ac07481590c9208b40a881fb008e1924116863f0d7e07f42b98e81027614bc3f091b7081e03dc00c900481ef124c74087e1236e1f6c8c5852f02761afc2108649045a011c31f8b5104d6137c35386a90f021df4250912d0be617b42ca91c701ed128631f86bf09261aa43be848124c65cec2e9825d2a09103e893840f2e7507f6324822d1e6e006479441518c9208b42b2815103f7434486f86bb00310546324822d0d7e054480280192025054635f80430c9208b433e80570aea3a0409d87db14c24bac964918710fe07f40fd814d02a226f425084a30b2a1ae446c883b1ca6006473c45758d7e19241168573a0aa006483145658c9208b479b8f291e1e1afc00c4159808e05640219725094d0566023804302b2108425385651fda40f49ed83108acb14a42c7863f0d7e1594740813b0fb61f8452491b7101e40122b2d05524c65cec12185638eaa46ea253ceed288e3b620acc58f0d56217443f824314c21f24b54905481d3056407480df254103a602192a1048e10a4023809d14c221fc3f091b70d7e3cf42ca81411bf603a4a9e825d1e390566023863f094e158c868815921bd158e02380430ac640147948247224e02743ed87e114c2462c8db887f16a209ac8968595094210842b2825d028216640a38c388acb18fc24986bf0d521df43c086a70bda17cc72a8649045a44b487d814518ea131c07bc59901ed158e324822d0902198473d801c894f011c021863f094e43442c785290d76158a253c55b008e010c2c785290aca091c42e8845028246ec89684a70f5241ec1ec814704ba30da2b2c5290b1e1afc021863f0ac7158c42e809d08421f848db880e8ac7090cb54452b9f263b0c2958fad08523f042ca853fa512504225dc5950976504229cc42907c2015c25d86aa8a573d7402b86bf0c9208b431f852b1ee2498c12e8fa1065a04f416a80191f7514ae6c08649045a) (q (ReplayFast.packedGroup 6 0x21c0bf86bb00ba0f1c4828741053a487c1a48ae9293604c41f443498c6e14fa0e5c02f02fe1aec2d1805c82ff00642ea863f0d76011c30b802f01e605fc1a482090c1a034422f8671039618841218269010e1a941be8ae90a7f021c02e851721a10d2600c802f01e6175435d872f069209a43b587450e8e021c287805c879f0f3c5f745178dbe00ccb438fb88a1f1a3c1718c3306ca04b409781812e221ecc3cd8bf886cb39f40a4969a8693006401780f3010e18fc35d87330baa19c422f83490d1e0d721a4c3490af60bdc2cf417f8032175435d8617008e510471c82690646182c31b817f177503ce35d801904be17242ea8649008e185c3518e390bea18fc9ee935901e6138c2c583650a1e08240f1859926a605940cc450f8d76175412f860703b64ae431683912596141c287819a86cb18fc35d80190baa097c71c802f06ca082430680d086cb1aec00c85d504be38e42e48649008e185c35185f501e6181c0ed92b907224b2c2888509033505fe06f90d081e71aec00c825f0b92175432480470c2e1a8c71c85f50c0e00bc0bf805d078e4dd414e81ad01e6030ca8440f38eaa0d940cb858d01e6129e0a0864486cb1d541a181310722075c2c680f3867a3ee4892953f01e50cf6868804905b63b0c21485a485b706c493d852f20c505fe35d80190c0e175412f8e39032218340bf41918d7618fc2a2417f8d7600642ea825f1c7218fc30381db0722054414e853e82a3064428b8196805f011c30b80190c7e21d412d86bb042a0ab42ea833d2bf618b42108151005e16647f4816102fe1a641f6827f9f824a84896402f808e185c00c85d504b658c432486a3005e39f416d4151808e185c00c82150baa1aec19e862d08421b6412d82ad2bf64d1c32486a32c620d9413f9353141e4ae4915875526b21724b8792bf0bea596c17f84e7098a03e4263850702ca054414b8049224d0cf600c863f10ea096c35d82150baa283c95c84671b2a1ccc253833c8d331a640a286d085b70b6c7dc91432292449436ec6dd01290b6e16d86df2542169236fc0331c2610a47618f1d0dbb092cb4342dba00a415487d8f29224e015c16d44a78032175435d8215268e096cb1883650c92011c30b86a3055a09fc39982ff26a6283c95c935924561724b8785f52cb6139c26280f9098e14240b2829d1406054630b8047094e054436ccfb9254244920a8c01924561d5414b8150894f006412d86bb042a0ab413580470c2e129c8a190111ffe4182253c01924561d54023861702a21b6417086450852129a0a8c617008e449c0a88fba8db3163c0d887ab18be312c3ce8fc08da304f47b846bf8a5201142c786b9828a49ea34ac1090d291ab636c86e10ed507660ec805c8b4f124c2d3859929c2238c10346a1ac061a8433f43bb920a0eec35246a998a231243ce8c568d4708b473946999f4204ec824469782d2489234ac5990b4e0662345c04d141e47ba344c5951f711a0e06080f88cff166494546619f424a8487d41a983524bba32dc4e701f116967dd8fb91eba16947b843e9a1a20fa486f427184e23e4a329c1451f59191609b8f70882b437420a8f928c7b0114a974637810e092c7c9462b9f76164c7dc46178c2e443c35d848f0c7e17c42a246178d7618fc00c85d52456123c2f8909701a20824b2646138b7e0f12308cbf118221ebc60745f58c7e4f7433987650ff5162e1dc87810b15168e2d185f50f521ebc61045f597ea1e845fb45b7863a0d3a0ebc1d7181e306c3d88bf283af16dc0e4c7b30f5a2fd2078c2d10392075c07843ed87da17d22ffcf731ffe3d7a1f6c3ed18c21ec462643ed8f660fb22facc5b18b21ebc62545e98bd2050463f45e98b2a04dc37745df82ba04a22ecc58f1f9d17462c8859521cd173e5f88c0f0f3a30522e0c7ad0f36308a1d6c3d9075916ee966931705fd16de60889db17b515e62bc8c1286b70d6c04a4353978e2ed41a88bb686932b4c1e24347868e0d241af835317c50d265db834917710d1e5cc8b93068e2e6a1e3c3c70b6e1ebc3ce8c228b6f306c3cc8c1e8b6b2ee4b1c8bc68b47307460d87a517e5103604c840c8b3f084c3a683390762480229fc3b1030a1aa21acc3590a7d15f60a28f908acb15947ca40f3808a49ea01ac0f3006915ee56994cd239d159626490d28abb107c27d841a8a5731a46358c66895b14d4ad1442b8e4a5522208c7c700b90d661ac834d28110d665e9835917c50f3e601879d18110f1e5f98bf50f2a2fe21e2c3b105161aa21aecbd517c20d2c1ae8bd28447088c04a43b9878a0f04354417f82fe0ad2111c14508550786141816b078d07666288c490f5e314a0e7ccdd239233fc3cc8cda805f18fc35f93dd005e073c0ec41df961e25fc68481df0f4233a20e7c25b0d7e0b9c1b28a6f039e19ca0ecc25b0ce64d644bd81d9056900be017863f0d7e4f7412d867326b2076c0ec828302be088a0ecd5e5115e31ba017c63f0d7e4f7412d801b005e02fc06181d903c2177c10895e52ba231c21b2c6bf05064c8c1dc82ac867b196c5378672852f0f3c355421395a6533419e408b80da200c27d841e80ff05ac3c0858480f301c4068400b902a1fd4005401d8862505a00cc019003a420414b801d00323e141098f01008e42942478df50c9201e431f825d0116426c2409291176601fc2568fe300ae) (ReplayFast.packedGroup 6 0x5a1c8ac4107810e159408381170d6a1d7460e41179f365a1c8784107851e0b0c3ae8bd0812313f4af7404789fa144c20c402f88be4faa00cc17f0c7e185c32480470d46024401780970d7600642e481710cde0ed4380849727ba041c33592670cd2045c0b48413050e17542cc93530402147c99184eb059e0bfa0bfc02f012218fc35d81170032125c30b8649008e1a8c9ee85d50ce2118c0b48287092e17242cc820301b65384376873105fe078c169940f0d4105c601780910032185c32480470d46041c31f86bb022e125c9ee85d528824d640b484970b32080ca70921f03c6076a08bc49705121efa083c019058e118c2ea85c90c2e192402386a30d76097c01784970bea024406dc4e306b9024635d863f005e125c04885bf0032104c2ea80db07ba0c7418a8321281e46fcafd80db0d7618fc0178497012216fc00c8617008e104c1ee83150baa0c741908d49084218dc6d8940f02e202c40c380f281b7185c32480470d4600642ea8091005e1aec31f84970b7e17249ee828704be181c2db85f5070a0bfc49a938d018303049a9865a812300bc35d863f092e4f7400c8107022e00bc00c8617008e36c4209817f01b618dc0488171030a4e2c9ba41858d760f1a06dc17f022e00bc24b81910032185c02386bb1b62104c2ea825f0ec606143aa937501b6008c507938d2a12183c366818f094e07620c7c4a702ca060c0c791251f5a449c02081b0831f00cc0248529136a49ec44e8ec31f72217c9d64185803217542e486170c92011c35186bb04be00bc24b85f5022e064431f93dd050e4c8c14485d526a6061410c81e3126a01a42738682830b4d4c12f834f2572283c1df89350cb505fe08b802f092e064400c8617008e025c35d8db108261c04305817f0c6e09a43b580910c3605c43378ca519521e7464b417f822e00bc24b81910c1a185c32480470d461aec31f93dd0032104c14385c90baa0b1c12f85f5069e118c95c8a0f02fe0bfc1dc81d082ff139c26284c70829045e00c802f0d76045c24b863f0c2e192402386a327ba05fc03080db061d05fe00c802f0d76181c31f94410486185c32480470d4636c4048817102fe168a0c1c5950b22450a0bfc49727ba1ccc88d4171a2923f048969623229d02460b280910a2e1b7c04a411780321aeca208243005e125c31f86170c92011c35193dd1b624c8c144811703be45247e0912d229e163c446830f1c25045e01784970646183435d9323051218fc00c85d50ce2118ca2086070c2e192402386a327ba36c4209830f092e0a1c2e487330e5e045c37182130309045e24b93dd04861bb43a98377067e0b8c0b881290262135c08b83e900b9045e08b81659c2644b208bccd5099e024687d875d012100be0bf802e81e703cc2e08c1b0f2e307a079cc1518221e54607402f8d7618fc079849327ba00bc2df8019008e185c0e486490d4617242ea86130efa045c31b87ff07ba0c7418a831f1a92076c0b2866f092610342cc822508f50596171842100ba43442cc85790d1211dc26387152629045e35d863f09264f742df85c90baa0b1c12f86070bea118c17e81db271a078c27780c102ca160c0c780f881e7006435d80f3043609c422a8d4881e700bc0e584710eaa011c00c86170392175435d828b0c6e0244043805d0a2e03cc4b786a50c1a183c6018709180903ce30b80190d7609c42ea8047039200bc0e5828b0c6e1d54048808700ba145c1ba81830c921a8c31f861308d638e408b82e7076e17440798473025d045e4ac882f06ea18dc228935307ba0b8c175811709e2147c26381d6867f0cfc2bd431b86860e22013c31b004d0d7624a8696858f175416342038a6a080a18bc42911950a76178829c820f187c08343018c8e12b2045c49101150bf618a838685f7173418b42f98c923432154c43d06010a7617d917c84e300bc0e480190d7617540e5828b12b2011c30b87550c6e02441e483210ffe0f7493882f7076e1a94278860b053a04242bb82c91f26021c9fb87e310a209c41b6429d8c6e021c02e8517175a30245fd856921bd0a2e31f825f0ec638e45a086128397072401780190baa1aec02386170c7e181ca20867108be118c30985bf0395075e86884771f25072e56987ff048611441ee877b16820b8c175831f0c5a1b8c21084f1022e1084043805d21a2249428f91210c55045e2c6818d025a045a0e4c02f003248ac4bd8d9483070bf40e5402f805e05fe6d88018822f4344079c6371f264fdc44687db228640448308223149102468928fad21f6449c32982a9013d00be00c85d50d7600bc10d95890032175432480470c2e1a8c017809108aa086c084868f0aed00be079817f008e185c00c802f0926060c02e81c90efa1aec14585a324ce1924351863f27ba1e040f182090c6e034430781d70cde00a427581170a35075e5dc8bc30f5e2f120e4c6bb064618341e3418382fe124c0798019008e185c2ea86bb035a18fc0c187810efa0a2c316842115a609fc2d180290ed6487cb0e866f022e07240eb428b808e185c1348ad3030b1a3c1ae809521f63c742148660830700bc35d8183078e01720c1c17f09261aec991863f076203cc00c802f0baa0f140c2828b0ce21c043b6818300b90a2e24984631fd213f42c541c98c22072461941cb85f20a2c26f417f8396011c30b802f01e6))) (q (q (ReplayFast.packedGroup 6 0x6f60ec80b7003243aa0cfc63904ea19642f240e78eba18e42678a6881af0b3409f93630fbe1fd43ed918b0fc6205402580bb01ae037407383f3037a0a9c0cf8b0a83b319241168029016e00640ec81f121e2420c02586b50ba2331c7cb41f5861648620f8c0b703b207c40e5c6b507c2072a0f9c4bf1ef907c600c81dd9f36076e2c984be83b302dc86a8595003202dc86c86b5094a221446980b700320b0c31c8afc83af3d2483a84290fed072602b84b683531d7435c40b7954e02da0c4c59508c1060e850910302b74d8c8dc85c682af4f0c34840b782ae0f8405b8331005200640ad80950312060c7af8fc71f8614a40c24195a3163ac441f4185834218e413a82452429060e9b182510fc246dc0c196871e7d060e00c825102e2171c930901a82b7055c1f080b70032060c7628f5f1f8e056c7e1418380320cc401480b702ae060c0c28f43074e3b6a0c2c157016e006412e83310052060c1f08185018e406a0c7d407296a4ee20c2c01904ba0cc40148183030a012c7fb8d10830b0f84063901e83070f848598f01215e3f8c0adc5290c724c845ae4157816e0cc40148019030502de19880290032055c1e483d9030a056c0e481d70d6a0764aa98ebf1d8e12943ae8775016d06162ca818f0d6a129443f8885113622940c281951f3e3ec43ae95a682af0cc4014801902ae06a40ad81c90d6a075c0ec8ebf1d8e1d740a187aa83b310a49b4887d11023fdc0ec41d78d6a5c94aa984a510fe2984b2593f683930724b928f251e920746128968682b70f840ad86b503a23aec7c38d631abe00fc2148849273218d4a8841d1808a5c9477d955308c106a60ab8331005209740d486b503a2075c0ed9553094a0ecc43e41db80961ad400a801908524da4a8888810b6219cc37881db1ec23eec71e843d1949076e214936911021ad400a877519e232ec71e843d1eb907662148f6100ae38f497d41d78d6a5c94aa984a510fe298411041d18d6a07447aa8ebb1f0e358c6af803f08520c4ca3041d187c25c9478181cb8c7221220d4c331005200640ad81a903933d9476585391f9906a600c97252aa612fc7a4415b9f165c947834157802a0cc401480190b2a056c0c786b5094a21fc442887d113622948c58889030a06547cf8ec11eb635dc7d88d730eba14a402b877516fa03243da87b7014e15ac0ab815511c20c3413b8896832b129443f8a6100865aec04e418fa272440c7988fb521421d740a2803d0361056e00c8595031e129443e918b02b63b047ad8b5d1f69056e00c8331005216540c784a510fe298443e918b28fa056a0c7c25d00320cc401486b5227240347988fb5214200f402b831120ba051c64480c7048e28cc3ce8a5683133c048578f85007e05143ae8c6c830b422c84e85c71f01060e7d78f2b2136401c930913282f744e48068f31280e41720add0a11fbe2d7477e412da54e0ebc3a1926680533e94014410799ba073c08387b10f3e342a083c1cf19ba33943cb8ce0808f173c28983ce8053041c023825f0cde090c2ea8029003236c402e86f1025a03cc1e3818d12f60dd40c29025010e0bbc2be86b5022d04b62068959051e1bc4380868f0ed6135c3a387450c3612640ad8321087a0f741db812d025606340c485d11722302c0698bda825b0a3c0a48e7d172a2e8c5cf812d1739056e38f836518de59ac0f1817a808f36c4023412d87e60b0a023c02900ba175471c93590052006408386f10eaa011c1e380f312f60dd40c6818703b64e340958219041204b40ad83d11cfa0612096c12d21a63e540c192a082b710f421585ba808f175471c93590052041c38f87010e66011c4bd837503b64e3410486210c1a106c17d815b12b20f7426b82f709e2063c00a9025012a06540c681890a3906565cb8b99069a2e4a0c7c3490c6e2eea0adc3750eaa1d8c1e886ed05fe056c0608187025a17440c18bfc825b00542ca84a70679011e08387010052011c347876b0e8e0d6404340478baa041c39987010e3e38e49ac802900321bc43aa8763008e0824310860d079e0bec376812d02a2056c0c780150307037c869415b828e07ca0a8c4e5082d04b638f837f02a20ef41a082fe808f1c040ed92b9141e17440ad8391025a173cb4d8513008e0b8406f83ce82f7143c0434165828e04aa014cdb10051056e3a3837b0ed500a6083825b042a17546ca801903060ab4b488a6f020e096c2ea8183005208541568a0f2c624d64553970f2cb6056c0b2817b087a35220adc01502b63f220bdc43d08320654276817a82cb059413f4183842a58741ec83db289500a6083825b042a58742ea8019055a5a44014944a82ff05fc01c80451e363bc42d08f3082ff16540d8927b2a5e14bc35a90748053085412d82ad04d61754b18935900322a9c08387550ec65c3cb2d80290c4a35240bf81f1084210f42c681dd006e06a40c1815b0db106a600a84a705b61692014c215055a09ac50792b92c3a00a40c1815b0392108421e86d882b7056c18141838bfe3f0a014c029042a4d1c3aa80150392108421e850d0a02060c25385a5035200dc16d41c98de21d5431381f5052a0f040ca818f094e1aa20cac047083214140ca419184963f320c2cba7174a1e545d5417f8ec6006437881db25720dec366812d039e17a41f641079b62510400c922b0486181c083805c82e3) (ReplayFast.packedGroup 6 0x46420e801903a6456208ccfc3008a3f0c09d90e71f8600648ac8e911d1e2ec4060826b2d3e42ba070c019008e038420e815702fe071435a8595003210740e28f751f2e14bc08c41c5a1e22a9c0eb417fa272165482c875d0a5e04f42aa945d1131055e521841d02ae05fc35a804507c2092c31c80a113761f6c41f81d31de22a9c820417fa0ea16543ae81912ad1055e521841d21aa2a9c3ae817e81c3011c00c80e11eea3ec47e685950a5e1ad47cb811987c22a9c763863908524d12070c1570116011c00c8639038a07441f0804503ca09741ec80e1023207620f2d0832082091cb1441198f3e050431e40e181c2046464c825d0ae904661238f1f2069038602283e1003204641238c990142097407087da8233420c88e84290231074686a909d04ba091c5e141c5808e074486a8f1f2081055e0238019227243c455381d10b2a3d24b8d90b8811719241168047016e006435a913921e2521c553818d0b2a42e401994be808f055c0458047038a0254812968303b73fdc44c41c5838a055c0238331011602dc0ed8d891f2a3ee40608aa704ba2ec47c28ec52a9a09f4140803d1fee109494e885b24d238e20edc0b7038a055c198808b008e076c29485d11fee22640a0855283b72ec4140827d04d60974aa69487154e14a41f08ff71d4e216c78090a51bea109494e96b306dd07160e2815707c2011c198808b016e076c7ca84c3290e4e04aa6826b0486486c7c241db81161b740ab41c5816e0714198818d0ba107160ab80b7008e124403687750a520f8431c8871114e15ac21e9310831b130c12e954c82af0cc40458047016e434c5538f2b290e426c01e852902ae44941f1818d012a46047d7418d97623ebc0b3c26b1d4d055e5538f2b290e426c01e84c3287e4e0410f905704d6547c04a82391f5d053e248806d0d6a164c3ba888510fa519446988890bce2bf420f845b0ae5022e04581cb008d039e211850b275d024e553943f03fa4e02045c08b0126011c35a85930eea02dc00c80e71e1a07c46818f911e1a0424616814118ca053c04385210b8d053e1a181470302063481d8c7919ca0e940a781f481cf1ad43ba8aa701ce0f8c5bf8f2929a24e02073c5290c721ad42c9877502ae56d49e1826b114e233c9c0856b23e2508a045c093008e1ad42c98775016e006401e80e7011610a424f887f03ca0fdc2d88c1f0f121bc4a6881670ce62bb4121801503063e4a045c0b7008e1dd42c986b501ce0064045878929a2059c5768171802a4342045cd03002a129486894650bce022a073c093007a011c35a8775016e00641008019016e011c3ba85930d6a039c0f68649045a006460f87210f1249fcadd878329a2059caaa86d70dc20ac49c0802304863eb4b168f9f0a323dba073c0470d6a1dd400c81c48127011c2c9809303b605c4101870707c214540738086840705c404980470d6a1dd405b8019290e3af40f88c1e840310a424f887f03ca0fdc2d88c1f0f121bc4a688167005e02d20edc093008e02dc00c817103b614547be41db8d6a1dd412f94871d7a018460f87890de2545c68e41718126011c35a81711f020f8421495e1093d05c602381d11f2210a4a2d409383b6006405b80470eea164c35a817103da1924116820101262a9cb2596871df5080610080870406090cb434203808e02dc00c82030de25102101d5c90d6a164c3ba8d030b8e05148db8c651106518c06f93688403011c35a87750032096c0ec41f18f1253440b390c483db00e4252952f10fe221453088a5013a090c0ec808703bb0d9c1af87b683b705c402386b50b261dd400c81db0e0e006405b80470eea164c35a81db03ba572478641dd954e096c78d8639049614a42e38a4b25f1076e01c84a52a5e21fc530809d048607642be808683b3307cadd94d10561024e77c81091bc6516c192842120fe024c5f3892e82e3076c02386b50eea00640b8907d038b2ec4a688c1e82e3097c02386b50b2619241168775016e00640b895c91e1a34d40604171807254bc0988c89183d011e00c8331008e44cc87581c5012a0744859824502e23f1a0e8d487016d071600c80b7154e3d0c8998e9d04ba0f645d882b504fa0a040fc80c1216646cc0d0954d09864a748a38e39084a218a060cbb1050209f412e83d9056a025ca0995e5253a01a471c9517038a1d8c3024047816e011c06041bd97d224ba0c1c429111904d61be802e80170b3412285310f0a0cb409a89fd1016002c40340c1803206f40d681830182021c0e88f9a81832a9c0608ecb0182012c2148fa90eba133c44f40c1954e164c06081d11e49060e0c18fb4837b00640de81d9010e3e6c3ae86be83b307c4553859301823c94ab09686818310a400a9411111a21fc530917320a250fc125910c808f02dc2c98331003207640ee80471f3614a40a083252746154c871842122122262023c01904ba0f645d882b504fa0a04a6880471b4255348b68935253a01a4a8b8e390ec603044ea4047856a07e455380471a9a0684123954d09864a7479d8e390846218a023c429008e0f1a0eed0d91f6a09741ec8bb129a2091c5dc8bc90f3a2f0a0ecc0b7066200640ec81dd0b2600640f681f1a90e3e2a0f6c25d0c922804a43967303da553426190aa83b300640ded0d9290e428205bc0b703b20cc401490811f2a3fbc0de83a721a5)) (q (ReplayFast.packedGroup 6 0x176210cc595002a011431b8844837b4bd4367410780c6038c0de4063820e479c0314107820e018c02e843f008d084e43f853c820f018c8f3806300320174083801521c63e4c103c6b52965041e031805d008e434c86e80632422006487583a11fde017c7ca80a70fd2298418340659fde00641d390ea80c7018c083806480c7018c0328f99210a010c02e90e90b2a0912032c21900c70174031813f04260194084804f03e9019600a86b729663e4a031cf95027e084c116805d0eb249047f78e15089604241498cf511ca335c0328063040e0504132811d2a121a5481f90e7136a4eac847426582821d643b8824f1856318c65c81ab2b1a034c668422d9c2a112c0848293009e017435890eb0b92274c92f821b0bb624ac03196ed169a5ba427b926f0a121ccc22f82bd23560732109c13f042610d402e822d0d6e013c21f94a50ba209947cb8759094a21fc44d80c9098e23f4a79845f0c06522a132c6b728cd084e1168213045a082402e822d04aa010c998422d80ba099411686b125ea43aa132d0dd027e49047f7805f0896042402e87591f2a420412a8e150526013c9b787e30fb6241c8c581bf014e43ac13589d304ca1664249866d0d4e1df42f687fc84cb439c2e88529237508b68408f9526de1f8c48396f100b904fe09f822d21ae099400a810721c10996842801521c23e64022805d087e43bc2c98245a5ea31ec663422d845a04fc02e86b71f220054868843f0822129443f8a6124da178a116c245045a013409f810903ea0822130c0151fd909161228f9120fa010c514813f00ba1adc4228015082210fc8684245827e01741168f7d0b7a00547c9843f25ea3e5c7cd859305f24bb2116c13f00ba0114112c6b70b2a093c42240e181c2129209fd0e921a63e5409f8e15052605042678a9921021154107c20f207e18cc78f41ab82821d642f1829f0fc2116cb37413f80ba43a48698f95049e02541f587e1236e1f7c42f837121d604fc3ad8e15052613243e684cf1222155c210931b0b62149c84085a704ca1a2a08ec3d707a20bfa001c13b023a000c0d5422182c2065e0a38196837b55640de4219a1d200548704213802a41fa0ecc63303b22b92104c0151f25080e475934e840314a42c7816483fb556472a41f584361102039c2f305e201cc30e41f1a80e416a0f6c633269907963ed87e1107e46dc32794f481e703cca7641d9800e21220ebd4172bd62bb20e9c631109105960a29469065d057e0af833502c907461ca835a839f10cc9de41cd8d4e0ee48f241c588be37520dcc43d0be2350c31181f90b620c5a0dbd13b08523d2a0abc5f1087a07346a14107809a086ca5240f3898e24aa04ec59101e61d5404e80370a52041c12191bb1f29041e0238037013a385406685d3090202dc33a40f3808e5cec04e8037019a385405bc6410c861cea04ec591008e00dc04e8775003203cc2e991e7016e33f45ab815704ba096c04a81070546535463e8ccf036e3e14780819180724602083c10719be1c0496c876b199e1d1c1a28cd282af00dc02385d3003203cc05b809d0eea120493181570c8636c42e98cfd0312487cb498ccf03723e120c4c0cd0ba643f422481878e461c7c311409d819a006474e809d250902de339825d012a02743ba875d1a0d027600c8fc70032097412d809502b642ca01bc0b700321bc401b94df002a011c05b81890ba600643788755006e0274324822d21c653e422487f30a12188c0e2801b0e4617bc1c08187078d062601b8593181d060e85582cd221902de023973b006e192411681832e7618bc2c98b49109100de04e804700321ad42c980b70eaa005487187f31f3600dc61f40b78ba6192411684812e7619cc32186410312064405b848106c209820c8c2430c0e3e6c60690868313388c5c1409d813a1dd435a8019008e03cc60f400b807a002a0c1c5d329f2112428492810e46188a0acc6ad0bf504b618d90951f5102760968183008e00642e980f3013a53e422485090c5a0a8c1e340f38e921bc4b9d409d84b6090c079859325b21c7c8f380150c9208b4a7c84490e66131c94084f72e761d5404e8f8b1d963ea47df80c9059a130c44c8ccf199a3d948c5856916f902762e98481080600dc04e81590fc104b6023812d002a19241168019031104b60238481003216b40c1801524c6174c321867324ce1dac09694fb0e02137461441838322011c00c8183090209742d694de838b04dc3d54191808e006400a86b504ba19241169263250a11242368be51d09060e0238481003209742d68649045a060c00a8189a4c64a14a7c844908da1c8c9138e8483070f642c98182826f050409b8f788307192411681cf0e3e43f206bc25101ad055e2d68cb08233556474240e1910a21f446988890d2502de00a90e28117124403687750b2621f40a79465111209ac2f38aed0ae2107a023c047016e0384045912f0232439c20e8fc3154e50fc019824b0f9904667488e8f02ae439a045c0b701c2011c00c811901163e5c00c8fcd154e50fc019945a82af05741ec8bb10dce524c999408b803202dc02380e10232022c20e8595008a055c0bfc6b50311055e00c90f1154e06440c18f488117006405b804701c2022c08c81410b2a18f208ccfb122721ad40a090d51f622a9ca1f8f2d157a449a070c047016e0384897906b1f86) (ReplayFast.packedGroup 6 0x2bb49b78a6110fe51ac36185f108421a9420f86ab0afe3cb2035c04f00d6031c04440e9a4c2403a063c0c724c2045c074887e822f14f480740c79fbe38d4254408980720054027849b018e426489580192252095404440c780d6013c24d8331022e006412e8e671cc6403485083d90d92015c1a180c7048e28cc4d0890307461f6c3ef826b04da462c3eb82ad014a07e40e1830b0731045e2a589a10fb6462c08b913d20163984041848f0be2015c980910f03f610bc0528023226e0eec23a814b025e07c208bc19f1342298443f87db23161f8c3e18e1f2b0609ac08b86c3205e137c23a900f221e07ec89d815f280e417a08bc9a114c221fc08b419f9342298443f909f1c3e428a035c04f066201ac00a819f04ba063484c80150c72091c4d0891b0fc61f6caa287c30eee449a0c6c6c90319067e00a819f213244a412a80852259067e2a589a114c221fc29e913f1342298443f853d0c721f8c3e181a511a6241c3ed86b32e0258ccb1a945328c255ec21086f90eae0f7c401801307ce0f942f3823f10a61a3447f83aa80d70cc400a81fd255e01aa060c6310d662592049c53d09810226998912c80c700540fe8039255e44ac881806d092250fc8df85f920b9013e027833100c603047da8f9f028600547d6843d011200547d68f9f1f660e3c35987ab1f6212342cc84e927663dbc29785a11f6d022636480e080c7013c198809300c602249a7817b94c221fc3724089828200548b987db231602245ae9004811305ec04440638936018c798804100323cbc27f80e7a6623cca031c141002a126c8b98a6110fe018c895801901ce44a2031c06302f71b2421e80e080c70854031813f828245cc530887f022e44f2049c04f0125038610a8d490d1e3652049c01501c23ca4020809281c303840a0801522e6298443f853d225a05048b98a6110fe14f4248806d287e521c8df814909fe2e4c14d8ba50d6644fa070c01500d60384a4a8f2881c30a1424d80190282005401c91730fb62984444887f01c2163c0d886ab196610840eb912c81c35254994912680d7005403580e0822f387c8a041078d92011c7db40e79c3e44b2027c331009e3b040608fb50c72039c076cf5b00ae09d4053918b10fa1bca073c0151f5a130c03684911bae504c95f8fb10d5e17f42c788490aba250a060c0151f5a019e10a80638d860aa2027c331009e018c0338089002a4d3c530887f0a7a44b4060905e80cf0964033801503fa0aac070c01522564174060c0ed125d019e027804100ce44f412793312281018e198804f002a09640318089028e50fc894808f849e05045c9408981124d3c3ed8a61231621fc29e8b5d201d022676b88f71e5d018e0a0801500d60cc4027806280d750fc0ae8b672255018e0a383d9042a09640d6833100c6019e9a787db23161f8c3e18215002a1b0c0d9826b00ce3b5c79780a7049e581a033cb5105524012031d34f0fb6462c020913d1e624034127868716a230dc0358c2e809f013c0a3825924561b242ea821524e9013e170804f0c720964031934f0fb6462c044852f00ce20fcb87899c81133bac5ae8fd680cf14bc31c934f0fb629848c591c5107e21fc114800d0a7a029c807406387b2005412c809703fa030435782450986124417382d1257e199c33286632e7a0eb43a8847a809f126c00c801504b23cc4895905d22e614bc3ed88332316461c0a591c1125e40340bd805716a212342cc84e9046a08a48c98a3f0b2a4502026c04f009a08247ca404d822e01348f380630d5e43a4319824f053e0172032c5950b1e453a030d04d0fb652e2027c04d009e018ca5286090c2a260c22f94dc809b019c09f804d1f22484400c90d921aa3824030806301c6042403290d10a520f8c92f808920fa2f9c0b390c480cf019c026921100c61abc032805d0ba20824084806124be57cc908842320fe039c86f40679f2a0174026921121ce0184084925f0ba24204294824726d90196083804d809a3e44869806500ce018c357819f04ca41f2033c04d011e434403190d30d5e3e440338109087e497c208907d06c61382047c04d002a434a032c04d21a6018c00a81bd21a10136026808f00ca1154031805d00321abc0f980151f2610fc7cb8f571f3609d407041f3833e018c02e8019008a07d421f85d103e61abc66341f584c2005487183a720fd019604780650099074e297813b278e4e5a032cf95033e0194840419f88aa097c10d408f811e0f8403186af033e3e6400a81d2833f023c08bc0630d5e52cc02e408f88aa43a47ca8e1500c60134071808f041e4202047d0e9011e5b8a026c26903ea018c026805d0032021c35782690846045c7ab8f9b1f260424033843f24be3e5c0cf8f7c822f09a4026810900c6017400c86af0432019c21f85d1022e497c0f9c1f32105045e043824726c6045c530821284d33e540268fef010e0064b9890ea809b013413481f580c61abcaec404d84d2108c1f080630d5e01347cc81d39f264bd421f8f9b03a63e5a026c10908460114138804d03ea09de41890e084e3011421180630d5e49f49fb8a6110fe09c4998805c84e34384a30843f21dd09a603180871f2a43a412780450d5e05143b080a112961f8422d91b7099e155a132c01521a210fc259947c8437086c2ea868a848b0054a59912c81c3164c070422d8b2a))))) (q (q (q (ReplayFast.packedGroup 6 0x3b607980ed00da124497f892f086610640a584d902321f6c444813f029b039483a413f8b1e15b208cce811342091c81b40ed802a04648a880ed025b375c8a640f3802a046404b943f02ba454424080ed229a1254a9c952d075214dc01182812d4103b600a90ab048e2684530887f0fc246dc36486ab084202dc1fd40d390ae3db203ec33110e500c602780ed01a6370c079812d1f1600c402b8331002a3efc6d0892b098e3f542ca86b7094a21fc43e889b231629c4052807d1f9904b60798031066200547df8da100ae04b4246859909d200849d9814b29ce3de2096cfcd0b1e3f543ac86b7094a21fc3f381b481e700c4079803900ae0cc400a84490bb608544958e05098e0504a7692c90d0e459c0a5802122a903ce0188331007203cc218803900ae0504964814b025a12345f28020825b00e40a0868721824d3c3ed918b16a2298443f80390282015c12a92c90d0e459c75a812d0a520804a3081b102aa554426086510c9a051c41f81a5135104b68b3831120f103ce00a90ab04aa4cc48aa403180623f4400a8fbf09361b243f98017250e3f3401b8fd480630cc40188db10072015c00a91511d5624ac263814129da4b248b1807d82960082018c0f3066201f401886c9031204b2018c43100ae26843ed87e1231646dc052814b027e12342cc943709d22c4c5f280170b9600c209fc6c929f60624263812b028a31d4a7691668257126c2608037083901f607990bd048e3aac02b833113421f6c8c580a5029600848b1807d22d100862468599286e13a4589801700421a6c682407d8072165442286af00ae26843ed918b16a209ac03e40f3802a454400a8e831d0a0cc436494f9016e4a1487e84c72e76090c0c1910d02824d3c3aa90cd0fc61f8448180ff01fa21448db826d06da31d48e540d382f603cc095849b0032005402b81172152454c361967913421f6c8c58b5104d6034c8a5807d82b639141ec81a124aa01f2069c49b002a006401c81172cf226843f091b722a6165442290a90b3213442cc8595002a015c1ec80d320ca04ecab287a915b25b92069c3d90b32088203ec9a10fbe1f5c3f18815007201f40dd80d329d904ae079817b022e126c00c8331027e00e400a80572cf206cc4d09331062208043f187db215a3a3483484c10f86462c0d08147014a4e740a583290256049c231853b00364a7a09fc5990926045c01c849b0032005402b83312cf2268499886c308921f8c3ed87e114c242b47468e871d161f0c8c591b710fe18cc0d09583014a4e74135814b065207840cf9069081e14bc0a683d9209a04fc0de849d12a106f6252956515b219440d2d2e711e1067e2cc853718ee5384133959c827f2b2c97392b081e705ec24d8019002a0cc40d2819f027e03cc8a541a58072069409f80151256131ca7681b3844a453a0d2c331033f166424986c3042a172449586fb038d05ee24d8019002a0cc40cf817b034a0cc411680150c66041c7c18fc10492136a0d2c015034a1adc0d941a5802a18cc09f8fbb0d860854495858f10922d2428496ec833f126c00c8015066206947de8d99033d069602b8331034906ce09f8fc0834b00542cc81b30b2a1d6435b84a510fe21f43f3918b034a02940a595df033e3e0c0dac633049219720d2c01503661adc2cc849b003200540d985950eb206943b886c31a0106ce7e08da9033d06962ca84a510fa462c0f480a68187068c06184cb04b214dc0af878b2a0d03b6027849b066200540d280ed020e3d9481487f329f6005c26394ed16c106960d28f6500720504343902c82cb095c0b241a5834a00e408b8141002a1a1c80c41a5802a0cc40838f5c833f10c4199848f0b3213a4a54807f0bee4d4c0da94ea82f7041c7de413f8d8610cc2f885db042a189a08bc331020f123c2188be50d8617c497e842f03f503b680b80192029022e887808a81cf213c1b540c78a5e51ca045c48f011210f45f240898d8617c4247930103f6008c14183bb085e1a9423a942880d7443c8944063849a153a027c0631d82013c07680151f5a4bfc7d8849b0de601ac0838fb280d700547d686b301163eda027c0631d82013c24d8fb500323ecc0358f5b01ce3ec42c7808910fe226c0638f9f071e03a60a1856081cf00547d6910f1f69031e00a8fad093600647d98f810b1e1b0c2a586330342022443f887d104a462cac1823f280e2df413583291ede052cb00902e8113126c00c871d1f6501ae00a94951f59018e027806b00c63c6c77e80891e6205140bd94048113010c128849b0032039c797406380d6013c0318089018e045c9b18a6110fe14f40744117a4c23fe2063cfdf21160514919408980c601ac0278089002a5aec4d087e314c21f0c43f853d018e44b2044d08b028a45cc530887f0951018e01c806b009e126c0318089003240348818057028a4b240a586c9002a126c00c912b007245042ca81a9008e149c2cc8b128113022400a813f022e391489493630fc246dc88791370b8e44fa08bc0152d7e4dbc530887f1c3e44b470f84c1221e080489d40898936428400c909f2d7e067a031c06b0662018a035c04f00d63bf40448ed7022e522479841179dfa010c24d80191e5e095407340898086005479480891e6250fc4978eeb029604ec3e486392c75031eb61938081130054794849100da126c00c82851e5e) (q (ReplayFast.packedGroup 6 0x1364497814b04d6063407295530862200c2f3911911a62214a2940e59e8e1494779409b925e052ca1f92ff01363b2c7a48ef51e4a092c5c3409ba87e24bc0a583db25fe3bc473e81490136023c359955301ca3afc774824f107103963b085551142241c42b409b803a042c0cd84f329f1023e7648e451de60504032c63904960cb422c8ea8806f0cc4032808f020e00dcb2c8f4c811f0cc4032809b020e023a062d46110fe29840ec409b80ca045c76540939e8e000477940378936006476580930d5e008424d80191e9200dc7a8409389360064047c98d00423d22032c331011e0084032814d2aa6519c35980e8811f0cc40328eb7029a3b24359808f00423b1a047d46110fa462c13a94bb2a8901960498e7d00ca026c359808f1de63b7c72280010189023e0108ef1011e03cc76a931d1dd1026e07b946701ca163c060809a81ef263401080f3811e1072018ceb90a5e00c2063c0c71d75024e03280930d660304a33858f0137008420e409381d2026c9a78a6110fe024a074d34f14c221fc29e8f4e81cb4d3c530887f28c203160108f4681371a7c047c431256e5d0c76e8f03269e1f8c3e185e480cb3afc0a180211d8e14a4018c5a11d99000e359843b000e54ba000d41f02a61f6c44c800301361584000835505a9007e0278031011e0194198801f066210c4a0b84d91006179c5ff849100da5564261955527020ba4135818d018a446446788d314c22214a29858d116a04c48b9822c818b24bc0a5943f018a163c83980e51f950316497814b287e03a401c814122e654bc06287db0d6a22240aa916481d33f2c4568f7681931acca30888510fa234c444811b09b204fa062c87f10fa29844449173027e3f2a00fc06d012e4bfc261943f2aaa4e041ed91cf04d639f40a4801f098210740a7853c803f2e6c5cc82eb068e0d141a58b970b862ea4169801f04b603143b7408f811e019419880f701e61acc0648f590ec2215c03188c71ea646dc34f80e91ec1032601080c881ef023c0328331023203dc7b186c9093600847b080371ecd03de02b8433004205ac3648db102f612dc6b28f8716ba02dc07b87e882f736c46b8838d1efd05ae7e58b5d231621f4b5a94608233023c0328331021e046412582471c8a36c47ee411980422684530887f0a7a40aca7d84c729da409a087d47916b903ce2048084811f023c03283310812021401080c91ec21acca30887f11361c5c1248f551256131c5388f6681931acc5ae918b10fa08b425240858d6618c401c824f15ca25cc04287e30fb629843af8757120e234c3e1887f2af65454252946107be004c1f383e50476544c429887704de23fc45e83ab0bd61a32047c0650662008404780c8804310cc246943709d216645f28071004205aca1d85ba819305340648f631f9652bc5ae40c9829a0324811811922c9032601c858f028254ba047c14d2d6a1ad4357814d011e090c12390bf1256176c10a83612dda283c0e2408f93421f6c8c58b5d20550196064842701e60cc40478065021e0f8c35986312b6a375c20e824d2dd63f3a087c0c901e60cc40478065084e0f8c31886b32b6a375c6c881351eea14bc1169578819303cc1988065011e0cc46eb8fbb08921acc0878fa10ec2215c031824d1182231c7b891bd236e0574064812d098e4b7c7c1410f889236040878f8300a2176c10a82590806283c95f81a72be1043e6c081351ee2375c7dd8fc103420924294858f0eb206fc3ba88c1118e46f444491b7273a15bc0878560826b0f640ae93330dce4d4caaa80232a11023e0328135011d059629b953715a619fa09acdd70892059421383e30cfa0afc24094f90d92174c6d884c709aa100c16f801b002e55543c48135025608b40a48e7d239e314462b8c41188e1ad4340835114d23f3a0b2cdd7029a3f2c21383e30c725ad4ada408f80ca126c6eb8fbd1f761b2401b8fc080cb023c6eb801500ca00e4b06412d8c72492cb60826b065202bc05a80232da1023e09680151bae112404784810d92174c6d8840309ba006c00b89a12aaa298443f8135239e04ac29e8e7d029226bc5cc413582ba02bc058822b026a02b2047c015011e452a096c0151bae023c0a6914a81e703cc00a8f5d002a3f0408cc67b16b903ce07988f7049e0054042901881e703cc00a8fbd0d9236c40c48f5d1f0607247d040f38662005408c859501e605148b987db23162d7480c40f3802a4d3c3ed918b025a03cc0a6c6c9031103ce00a80f28233005408c814528ce45cc35786b50fc246dc8a994f9098e15643aa973b1d1a4a0208cc015269e519c3ed86af23160464096cb5d1ff5046600a818901e72d7480a408f8b1e0054a769467098e1ad4a7c91528063013c047803081db53fca76408f866201f404780ed25fe3f34497814b287e3de42c788ad09b20072076c08f002a3efa047c0ed01e6023c97f892f098650fc0a5814d0b1e14a42ed843325be4afc2639051049e50ba047c015025a005401c858f0a5205948868259011e419c09d8e81036254bc3ed86550c9a1af2047c259028e023a079c0ed007203cc9c084c3287e09aca4385db20ee4afc11c8e4481e700548a892a7098e375ca76914c81db03b407992ff270250fc13581190fc61f6c53087c3111221fc0aa9583217105562c785291c8d03ce00a90ab26de298443f8e1f22a9) (ReplayFast.packedGroup 6 0x46e00e8141000601140a180078b2a001a08cc1192542046a08cc119029d054e77885a10285053e24d801925423afc7658eb9027a14bca4f8ecc8287019477b412b8d9204fa070c6c90255034624d801901a2005434f8f3a81a3108400a869f0d920384068413f808e3b3208dcec7093600649a08eca8233005495080f78d3e3b0a07ac53d1e1103be9508eb8809f054c16e401f803a3af4027801d003d013e00e849b00323c5c001804f1e26072c02e404f803a000c24d80191e2e3af402280151e1e1a7c0278ee6803b0074001842901ea03bc7cb80f71f3a133c14b40f7803a017400183f10936011c357909081eb0074001842901de01742ca80151f261a7caf48f6a81df5c9400140e98a624e9a069c6c92245019e1988066803b000c21492a10006034c00e9329212e005424d801908523eec29486ab10fe54d47de401d81a6000c00e8015007e10a419880e91eba35fc6bd8fbb0d5614e418940e98be2123c36183e1011610f40a88be503f610bc116862f13d25044397887f037203ba00ec0150936034c00c8003007e10a4887801d1f82165435b84cf2a15034e0019725000603a400a842901a63efc97f8fcd0b1e14a4355887d111256f2069c0e90006034c07a94870006005421483f109360cc43648dd7008e3f042619381087a553410f873304d6090c31688271f1903d62148fd1002a3ef497f93411f9503a60018429254203a406980031eca3f4407a8f8b1eca00547df849b066203dc35780ed005103d602b842907c212ec7ea40e9800610a407492a1002a3d7439c86b51f8103a600184292542034c074800281db096c10a84ab250d03a61f8849b01d203b47b186c9008e3d9a076c05708520f8484886b51f9e14a4355819510f903a621480e928b63d9a074c69f085203a435a92a51ef503a601f84292732058c26380fb2d15034e00180d3015600fc214801501da3efa069c0e900060cc407a80d3015618cc036842907c24a1c7e695710d55034e055803f08520f843598a552a2221fc2d887e70b7250fc26192bf01a503d600180ab01d203d47b296b701ef367c6cd81ad007e10a418984a281eb000c01f842901db1acc1ab40e9800602ac21480e9002a3efcadb8f8281d3000c07480ab007e10a40768f8b0b7a22dcaea40ed87c256dc2dc943f1ed103a600180ab085203a46cd8d9f1eca07ac7c540e9807e10a41f095b70c621acc52a8f551abe358ca88939910fe47a43f395a080df123c42c843318324bf42f885db0b924b7c03784f309ee13e4937862903c6496407a40d19d863b64a448efe818b1c4417f407180e25b32060c63901d10216364804680e34664447401d802a3ef2003c6b52a5d000e00e80070006126c00c8ebd003f3c5493982ba8007001c00e8f0d00e23c5400f80151e1e021478b8ebd0b1e14a4939800280e3001c00e8f0d003e00547878071010b2ffc7894071802a3c3c0768ebc803f3af478b8ed3003e23dc78a401f802a3c3c00f80711e25007e2408529002a3c3c7698f17051e09d44908ea706c23be200ec007003a007c00a8084814f541c0b2409f80a2101c26584f5080502160608f92803f00740038171000e007405380151f26438c01c809f002a438c7c98097003e125429b80c5010a4382062c0151c1a0cc405b9178814f001c00e80151f26029c060c039002a126c00c8276814f00547c98fed021e438a04fc04f2079007e00a8f930936437c2c79467082a5c8c39b401d803a001c00f8f910936006486b910f014e435200fc007003a436400e80071f2200e400f90d50d3e40ec027c5ab0f91007e7c8858f180e519a00ec007003a26240e7401d800e126c00e8019003e013c01c8071106243ba038c3310041007e247849b00320cc42c78529013e030402b8859086630642f8807117ca136497e801f01a221f429140c19fe6029e71380c4813f14a42c7848f093600641988d6d1eae3e6402b8e2728c221f460c85f125fa136400fd18b1112029c2b5826b2b2d0076198801d003e013c01090ef1fe223dc878401f8b1e14a400f873728cd007e24d8f9b1f321acc21d86cf12a10076198801f009e027c087801c813f0cc40108ff0809f0cc40108f96803f53ec26394ed051e3d5c7cd8b5d04ea18e43f489212785007601090f0800f013c00f801d002a001a021cebf1d72018c7644037ad063b32003c037066221cc761803706623cec04f8eed006e0cc406083d901ee3ce40218eff00a20964003858f1bae3cda003c24f0c621acc1a1813b0232001c519899d147e252c0c0818b0eb227441e68968823318c4359852f2b261534abc40438c621acc09d804304aa55dc4a540f7818218e4ab6813b1dfe010c12380a10fc61f0c925826b1795030678e8065827614bc032409f813e34ec09a409f9e763b0c78e809f01823ce204fcec31e3a051479d815d0496027c3f187c3025a55b477f4037802a128424d803700323ce407994670d6e3cf201bc0f3022e03dc00a80371db1045e00a8f3a81ef03cc00a8ed909424d3c3f187c30282005442a8421256e38dc77f40f3802a3b0a074c27515f900de47b8f38803b013c00f801d131200da063c24f23864c7c3ed970c81373ae40638ebe811f3bc4047401d8662013c00f803725fe50fc497814b003a136404d8f490a4a3bd204dd2ff287e4e04261809b003a))) (q (ReplayFast.packedGroup 6 0x4bd409b42e5a99e005c22281d1090a53f45df42e1849e2c82067c0cf00990b7623e8cf885b71b1408942d587c620fc317904a85a703b4061950718ee045c05c8329034209243e040c382c20cc406142d1809a04da167c04d038d0b1e3199706858319b43ed42bf80721f2481d42898fb6219c530846505123e8c9df40bd88720ccc2f886c1017a468431140798d8233dc23284890be201e4a6442bd8656025215dcf331e36171c4aa9708856b09fc10742b1a5421084a7141cd89be073204fc725013d0a5e17682968113443c044400f84a2003a09ad6a3026902762ad809c855b171439e40db8a66036a14ec2e905390aa6300801884fb09f433442a7895e0062151c4490ff90a5e172871081e30b04078400f8082003a0fdc6c303f50a5611c8094834714ec0d140c38a6e030ca83428b8d6206aa144c7e910d24d42143c269280a0252141c2690d3a025213fc1f30156071213ec47f003109ee244801883a311142e98a5a800300040e842238002088a13bc0012a7d09c60008c7e84d300048124265800246ca130c0012d25097e0008e9a848b000469e423580024572116c0011a7d08ae0008e94812b000404a422980023612112c0011b0508860008fc6843f00046c3421b80023f1210cc0011d31084e0008dba841f0004762420980023dca103c0011f9108060008ea083fb000474e41f980023a420fac0011b7907ce0008f4083e3000485841eb800245120f4c00122ad0786000915e83b3000487441d7800210b20e9c00121a5073e00090ea839700047e141c98002456a0e3c0011e7d07160008f2a8387000489841bd800244920ddc001225d06e60009134836f000480341b5800239620d9c001226506c60009158835300047a141a7800245820d2c00121cd067e0009056833700047ec4195800241b20c6c00120dd062e0009032831300048354183800241c20c0c0011ddd05fe000906082f7000481f41718002451a0b5c001228505960008f3482c70004852415580023ee20a9c00121b9053e0008e74828700048a4413f80023d1209bc0011e2104ae00090ae82430004840411b800242d208cc0011e01045e0008f8481ef000485940f5800237d2079c0011f5d03be0008f9481db00046c440e58002407a06bc001203503460008fe2819300046dc40a9800236da04dc0012021024e0008eda811f00047af408b80024072029c0012041013e0008fee809716649d440438a62013a01bd1bd261d00d61e18fe88057094c84940018936000400fcaa7009900763ba8b7e802b0cb440640079256172493740038da60c14aff40018002007c00e8003000e126c00c811707e200548ec82071c25005695080f2800f005476180ab1e71000600f801d00060cc4000808b000e0f840158ecb1d92010c31886b31092023a015c49b006e134c047400787e2126c00380430255001e34f809a8003007c00e80030002443ca4a849b00320f8404780071d723adc7648633260201548da40078032023ca4a804501563b7c779858906210006000801f003a000c1f08331000e00ac06b8421009600d475c8eb71d963b2429782750c6252a435995f88097023c01a8eb91d6e3b2c76482750d6602a201ac0ab1de6235c7a6402ba5fe24bc261808f029600ac01a8421282e136407280ab01923b2a01acbc1257e16c402488b680574e0413e92ff011e01b4248809707e2126c24181ad0056012c210941700a600d2025c04b0d5622dc43f85bd14c209ec7644007803e007400183e1000e03440768f071d763b9409080f4800f000400f801d00060cc40c6809308420344a5485e7000e3b2c77a8f51099e16540e9400787c2001c75c8eb71d9a14bc13a86390d6a476a003c04b074e3b3c771813b000d03863d3858481af0f8495080ef1d9616e476440d187e2126c068409381263b2c26781370fa10346364813f01370fc424d86c9008e554c25f8f4a81274a8431d408f9d8e02ac7a340298d9200a2019c85b097900c6319904d25050006000801f003a000c19880330062023c0498ec70b1e14a476483e1002a10ec761808b1d95024e02280ab1e8e163c29481a91e9d023e24d80370087005407b403781564a8434f802c80672f3c75f40318006007400f8001006200cc02180ab209e024c76f4033803a00040218003003a007c0008331006202ac01988731e9900ce00e8003003e02ac0474031893600dc02481491cfa1dc45d480310ec200ca01bd2a1008500ce7a6910f005900c601880ab02fe3d3a000c49b003e007400183f1006e04ac01b801f01c2126c001801d000200dc022801900663d242c7852903523d42019c1190936108c019804507c25cc48c08edc8067011400c83e1287e00cc78e91811e7500de0008003003a007c08c816501a10006001849b003a006404d80011d7e3b2c75c8ec7027a076c01b40018282046406b8001083a3ba425c8ed48003126c00c81190282035c08d8ef51e920004770411b8232050406b83f11de216840db8ee300023bda06bcef10846108424d801907c2035c792841d1e3a163ca5386392786229a06bc0450846126c00c81531dea3cec2fc93808137000c24d801d003e046400c83f101ae3b2c8ec80ed0135035e0a080d70b32052426085951741035e24d83310006007c00e81191bae006408d8ef5022e3b8407680d71e0d) (q (ReplayFast.packedGroup 6 0xb140264067806200ac01680cf00de019c12a812b023208340c5406780de00b401880cd0bc61f848db8077192204ac00c802d1c52019c083816a80ef00c4015818902824d540c1406f8062093c0158031005a24ac26385e30fc201bc8db80310056050464882770aae1d640e4406f9256131c0c485290db64f22035c1211c52054a018c0ef005a085c01880210056033c0aa93f1041209c401680cf0a5e0f8c107803b024d00f601e9230806300b410b8107005608240e5921302a900ae00c803103b201ac24981610b3214dc2c3877d2766138caef817500ee00ac018802d0032001c2eb84492d42093c131801b02822e4c94f8405028e049426a91cd012a0b7c1a9406b806200640ec8019006200b4015934f00d601bc033c7db049e18cc131891b00cd01be98080171832123c2248be51256176c03784f72ad6038c0ab406b805600c4026810d007218cc57281a528da054a018c02d0062124c2cc81610a6e4ecc0b781751332161c271877d019a112436185d700d60de4701406b819a1b0c8b685d72dd100c60168449005a0334083801900d607a4015802d006207c408181f3269e1f6c8c58b5104d61f848db8141054a052c0f583e300be1b0c00c81e903c2171c04a814724a202e4a928082820708ac084810319ae542404a815b03c101ae01680cd020e01aa086c1c7049e192c09f406b805a00ac0188041019e01ac02b8041049e2b943f187db0fc21f0c8c591b7014a052c086816b028605049aa410d8c660f8c47c812b0113068482687b90cf24e72035c1c7027e14a40a08759186900c60168051019a1b0c49585db042a17249a384d50806189c316926f255a274c22f85f30e66144427b80310d1e0b8ca0788ed00d60ce409180f9240101ae95686c318de01acb164031828e0f6412c83372cb60e6a015c0ef0056166424993b309b2058429b899902ea1a7c2ad802d021a040c10f822502aa083c9f8803b006210849da886d0fb21fc40a840318d3e05541f184930a6e05844cc859902ea040c10785870efa4ecc271816f00620222065cc4305ae0c641174089822e006410d82070eb200ec249853702c2266403b82d3049202543b88267059a323c36185d70d1e380a018c49302c2166429b85870efa266403b8006805703bc015802d042e03b404481548057006410d80ef039600b400c802b041e00ec06584490061073631988ba8197081c3ac85910a52017c1f18633245a413443d934d0fd222648ca9355044e032c3e24031805a081c3ac85910a520f8c319922d209a00c49a687e9113216c42638b7d26aa0ffc202814b0262118c1cb402b81da085c084844b11ca58fc793810319ae087408b8af72a120b5c01580950ee2099c2da41b58eb2320a0bac5372b61049e05d8633245a4912041c129024e11d44fa4075811a0132035d5d10399019e8e881a480870f848ef402d805a05d400c402d805a010c03a806b00ea3ecc04181c300ce1c9a03ac1c30b3a3ecc041934f0fb601d4a5b912880eb44dc0e185290b3a122404182d5084212c2021c043040601d401681b504fe443c9a787db03ca434213fd651036b074c02b8b750fc61f6c4838483036a0cc488781bd04fe0f8c3618599092618cc127904d2326197c293852f09c613ac2d883732892067c30c84210e5e380a13fc7590371080e01681fb9f22594407941eda6aa017203ac02d0b5201d205ed6511f2101d60dd80f3269e05043f091b726aa06e2019c3e300c100b62d48033008602f403a910f005a4a8410d40bd806607a410d84cd03c100ce05e82ef006505be0b794e0817b010c05e8033015609fa05ec1ed0066080c02180a303f602f2144d18b0fb2054213fc493221e16640a984250bba216c43394ef09b2015c1f086332325080eb2881ec83f710940f295e283db00cc02184cf0926443c2cc8155040e10943ac85dd10b6218443391b729de13649d9820904e252120a8d319232a4b0438793d8806716a401940bd85d23e4a019c033015642240d240338396010c16583e10066133c294805d0eb216440f6403387c202f436183e1084210940aa848f0be22f940fd8151085e18bc4f4872f0c4616c48e88032817b14a43c685dc8087010c03c80bd1e5e3ca41018f2d1e1a3b040a08041038a165c24486c505b612c421082892971080e0218079017a3ca41f18f2f0a52080c76040bd80f202f478a8079017a59440f941e58d82019e2278066817b079403c804305ee09fc05e81e500f20be493986c105ce044a17cc6c502260504173c46305ce440213fc07903ca09fc09b40bd83ca01e405e42f781563c3a05ec3e101563c4c93980bc85e7050403042f18d82044a0f2c5a903c90bbe360954085cf165c24494490842019a0f2c079041d06be0468aa703a502f62678dfb269e14a40f240678b2e12240d7846308ca019a03cc08d003d019e02f918b10ce4c648ca814b04d60fba021c06700f2010c97a80bd1e5e3bf412a81410bc61f848db8f0d086e1b1417396531e590b9e9aa8f32817b4bd403c82ef00f24bd4021806705ce02f4b718ef8817b16c405e42e7815601e602192f51d7a10dc36294e48087019c97a81370232091411681c503e6443c04481c700860602033c06700f20b9a177c2ef221e3d1a177c5291e320bb62c88f4e80f31674051807885d3167403c42e780ce) (ReplayFast.packedGroup 6 0x90453e8aa306525a4414840d581da08a43579285008d003631c8275242a0034070400185920684044863904ea002402481cb0a52090c07783d9073a00043aa8329040e09042c88829236e154406a89b481c318e413a91f6819f02242f287c30fde09d40048049039614a4a5d8184814b14a41f0863125f245ea044c02b0012088202fc42507ed012600480a501de0294004808900be082434f81550092089410f855b154e083c21285dd10b60a24432405f8012029404480e1041e10fc0aa805f019d0386052808900ae033e015800904420f8413a8639265a48e2052c4870112166400480a52ca2033cb448f990c6203847c9842507963dac9d984d90bba49dca7740e180123e64318808907c21a7c7b58b250a5e133c41f88991f3a155a067d651017300240158f9a814b5944004808d1d790226044930d0112002405280ef001208a4010815507c602e401582210c62033c08b80e1041214bc41f88991256131c103827123b9038600480ed0b320584061809500a200ac00482210892176c201820704ea09347f486b116321dcc20540cf801208a40108155005608844ef80b98056002411080090436120422485d30806006c0048db1022e08a4010815501da02dc067853702c2541c097809504d20ca416680e1250a1b2412180b90ce220a43aa80e681c3002407740cf87c6002402b820901de03366d88117017b053415e40b98012096c2f28116814b007c004820e8113022400480bc811300240794027804e534c16c844c8107093c0ec407b8a5239fa039c6b115f900b60a68094801f07646d8812080130334039802b0012015c020802d046a4d3c3ed87df23161fd442f800f0282063410680bb014a06c40a5859900f606cc1f087b9033a08642ee84cf0842109406c817101f6123415684e901c101ee00480730056003c0c6820d269e1f6c8c587df00ae010404183e301c64652007c073005600b411a934f0fc246dc3ef87f50fc6214440a81fd0432097c0e08009011253e405b8db10892131c26a80f704ca050448181cf04da0534364809505be0a0cb9d82cd001e03f407f875506da01ec2ac91cb0f66332a044c073005606cc2678073005606cc0168235269e1f7c42f800900820fd421281710d3e073c03bc6c9008e069a016c04115ca01cc01581cf00e600ac0678041005a01dc0d8402d80e600ac06780b9005a112400487db23164c640a5919507c61f8c3e187df00ae01042cc80e3031a093c319808901ee4b7c02885db042a100c0d3845f053e4ecc35784f72dd9038e05d87bd230e08c205cc073005602e2067c07300561f848db80b9005a020c0a09355034d02e605581ce810705c40d88219004100b601681b280e7594406680730056113c0048057008243c40a0934f041a0a943ed87df0fc2410c0a5918b236e2d4404181ed21e9020e878859d26e62efc23590e307c623e411987bd017204a40a3808708f20172039d30d2ca2020c01580a3058601ca041c083019b043c004408380560024b2884cf25421094871869f2d12410c87a805d0a5e1d6404140738b660026039808d00110136051828e801301340398009019e03340158f16819f0024039804d019a2464a448ef8819b1b2c2004009801201ccb288f0c8107050461e4073803e00240e2804d1b62007c0268119003252240d4404d80e6020c1688aa7009a522408c404d80e6002404182d1009a2a9c0e2844925be131c09f80cb849e0a2a026c073010600240f981c3009a52240f8408380e6020c0158234810701cc004804100560b4410c81a90366082c91d81b102e201de29483e305e501ceb28802b00e6023478b407380e60234b288f1480e70234b2880091e1a050402085471df2095405087e3120e06fc02e400980124a8202dc6cb29c900260a084cf00b601049ca87db0fbe462c3fa80730812075c437880100122d52039c141272a1f6c8c580732ca201e402d930502c901ce03c807300b60f8403b8f132a8a1c9a03bd68905a101ce03c8f151b66016e02d8aa7011a0b4202dc3f1005a06a478b859d05610026004805b01b2040406e406f82fa233a035c09526c64a6c1414005800a4852033c09703dd00c61c181ea805700b4015859d05b900ae00c8031005a019c00f81f3043600ac0a0819501763a4c01081eb07c6015c035925103e101ae01680190062019c10d8e93004207ac2cc822b00a2001c4e9934f0efa0b02033c019006207a401580190062065401680cf1e4607ca018c06b012a018c051802d00ce01ac015803104460524037910f012a095c2f187db2316166400c818b02fe1d84166931902961dc4065406fa21e112404a801f0b32124c00c80511256176c201846708c6265403982b906e6001c0f1877d0b021dc43b084f909ee31546128c5d186214ac03d813e80d700c4127807700ce443c037806b0062019c00f85e300ee01bc887808300ae1f848db83d90a5e04ec02086330066058c0a180bb0eb20a7c92895650f662bbc4d483931465020e08c8e2902c901de033910f006201bc0208343003e156c015818b030205fc0a0934f04aa015c1cf87e30f860f8c12a8633034200cc928823f0a5a03aa037c0a3005a019c00f80510b32124c224910f1256176c201846708c6265403982b906e6001c0f1877d0b0213e427b86290be60474b0a82fe809b)))) (q (q (ReplayFast.packedGroup 6 0x4203fc14104e1019e04180ee802f01a400b802302d21664aef8495021601fc198806680ff16643c0807f1fd2140ca4c4025804a005c2eb89d316e20a8a063cc85039102e60e4847f2afe026a059c48b240901ee059807b1e6202e41548f0c8167031c7758f2f01663cb403d8f31038a02e469a8d311d82093c88d8b870296167402540c780f63cc405c815d16ce3c32059cd311a6a02e40e2807b1e62031c78d81770166122c78686c5050a03641ea82fe818f0374775832d018e3cbc12681c50172122c3b0811f027a03ac425889906d20e2c3d98f3281bb01ec79881c50172122c0b980b5050a3c32063c1c500f63cc423f82f080f73c3405c807b1a62375a03dc0b9038a122c4bb81c50b3a071423f8f2f1e5a14a47608631018e3ca487f889902fa229c79982bb00f64d541ec962a818f02e49c0892f287e09ac0a58eeb0282031a06cc1792ab90216b2885a900ba1d6404680d700720404064401b8006006c64240518bb6014494a403f834e050c103863107c6465a001c0030036081a008c55f03a5000e00f802b007200fc086845f0212043c04280e50146014c03a85290c66093c24780c1005a02ac06a84310282178c03087e30fbe1f8400983e700220f9448387c30fea46dc11d827304de044c2a487570ebe037400180d88227155c4d3865e821f007c0158109003612440a14109807200fc086801b07c6043c24b810900a614a4179410f87c607240d395450fb6178c12781e0807f006c02e810f04f6043400d8113034e12440a18aa7005606e401f83e1084a0724aa2885b00520fd2089c10f092209ec086801b154e00ac0d381c90286081c1f1803923020534260410f8036013a086c01b092a121c027401b8b1a04340878495090e12342498049018201d403280570072006c02981130c621d6435881bf129623042a190fe8227125412780568037121c24a848d022600b4000c495090e124c0608057091a01d404495df08da117c22494f91b62174c364814d09aa100cb9d80950002499c00d86ad0a321d1cb1680d082270124032805700ea114c06a410f8b22044c08781bb0396046402386c9034904660518e3f03d1043e08985910396044c2c880a3092205ac08481b1021a047408781e90d621d6487f88c11665043e051849102d636c4095810f00b20f8c0a081192dca062208cc45f0892174c201801b014611ac08c875d2712107208ec591022604240d8810d04ee15042a1811d023207a208ec10f007207e405186b127d2107409a81a48233112423580a308be36c42e9812b0806006c2ef812f028e0ca420e828704a20b34a6241138b220462086c10d0b22044c08cc48b2ca202a2089c591021a042405181b102ba12440c4827702d6072c0878039088e0e0a087c2cf154e071a086c14b092a121c024806502c2015c06880390f92015c29787db230e12d2084c4970912028a075c32d01d5033e00c80c080af015cb2880ce820f04c49aa410383da02a2080c6b1058d03fe38f872103be080207ed559029d03ae31988570a5e1f3a000c0012c89039e000846881cb000410940e3800207d2070c0011fe5035e0008ed281ab00040db40d18002066a067c0011ead03260008ff48183000407240b980023b5a054c0011fe1028e00080d681370004813409380023fb2047c0012009022e00080d0811300040644085800202a203ac00101350196000809280af000404740538002022a027c00100a501260008aa7009d00b6000804e805700ac0168001038a024c15a855e805700040498245009200ac0e3404b821606640c983d7029101260168137027e156c042402d826e012c0f980190352083c024818100ca00b2024c04b03e601240e3820f008204dc000820f003206a4116809300ae05941f1813500e7460404a4057800250fc049404b80920434107404980020914049802b9bae04da014c4cf0371009e48f86b100b9003624581690226166c9a4952d22e250c414695c70a06012a004c43927790006000808d001a002475e802900123e4402b8027001202e431880491f2e010c3f88b54804f009c004800d1f3100a601480010b3a009c004844329c63e62014c029001200ac00093b71f3500a6024800113f200240068f93001a00a4294800107c60ff441680090a8e330c7be402980020024b288f96804f00ac0068009004e00a47cb4027800216740068075004e156c039800901463af402e87750b22113c9b9846b031e3dac13a815f051e1e246624027801a01742c880730eea156c00680010012021c0138f9108f2076c0394027810e35b414989191efa0b3448c84430b3a11fc17286c70ba602dc01386710de2333a039c00d00123e6a014d68900010036b288001811209d4004804903963ffc0048049039602240008117001a09ac014821b00e603cc49584c7040e29c4b81804c80e70224318826b001201240e5852907c221044698207009b18c403940378ec2093442b81cd1182004c01b40298012012411480a300520034015804c801b022400682750012086c07780c1154e2d4410740c1811218c4004804903961fbc469820704ea01ca006c00901de085412d86c9055d00060048209035a002402481cb0a52022401580a304ea18e40d080cf012a051c006824304920004077821b07b23224103877501aa0304467882510e2) (q (ReplayFast.packedGroup 6 0x40e58531042a25b4135820700de013200fc0030412007c553800d02aa01641f1801b0436018c547809503fe045a00fc007292a24bc00d80010396088410d820727de26ca00dc2070d9200040e5800304122a9c0068047013a006c0aa83e300b2033200dd4f9000e141c9f64003800e5944198800102ba21cc00f8003026a03f407681f903fa03d431c8247025a0f8c2948a188007001c00f9651066221cca1f8001154e003404a8269004e00e401180fb0006031c08d852900d6094401f84c7005253e40f04003800e009c0119651012a007c198815d0dce00040109353050202d4001801a804f001cb288269012a007c19888730002081c110811703961d74013821b2d061ac4318825312b9009e00380012ca2072c0768207066221cc0ae86e7287e1b24023809d0ba653e405b84492e7614240ac86228047001cb288095066221cca1f8001154e003401c8023034e050c06383e32301008e003815d004e06642c6801b800e5944000801f012a09a4198887302ba2a9c006875d000e00e404a82610036028422b85290fc61f6c01181b10f8604b2013c0072ca2000400f809500420cc40ae86e707b60f4c17f929d00d202fc22f846b08da02bc09782a105324aa4130867703ce2f1a010c1f902b603d200fc007290e5944198887300020574553800d003e1abc013826b29a20a6c1508021034604d436a871f01da0804115876705c1008604a82690042086c0e58529006d008604a803904c202843f187e1120e46dc01081e12d0607a2013c007003e1abc10a94872ca20cc4439943f00020574553800d016a25b422f809504d20144013803904c202843f187e5120e00840f48529006208d2010c7611665007e0038215003e0a041e982b2803f001c10a9625290e05743739651066221cc000878900425534157826b003e0bfc39280fd040208ac0fc802b03f9007e003826b2ca209a404a9487066221cc0008aa7001a02fc00f845f015a014419480270072098405087e30f8608f431986390469009e110821b039602940794021800e0854198887302ba1b9ca1f802100d2041405f80af01f20a64048819909f607da010c0072ca20854b128095290e1dc4198887302ba1b9c0008aa7001a00840ea802707b60bfc07e80ed03f207f41f18190804f03fc0624021800e0004b28833110e61e24a4382152c4a1dc40ae86e7268e008417f844907b61ccc0ef8027037100ae3ba86b1009a31e467d88cf0ace05f2013d65103c202ac10340238256551407b4021830e4b8a00fc00700d205b4058401b828a005e01c86e88023025c003c0110b52001a008c007011a0042003c04f0002028c2c885290092004400c80530eb2001c01d8c4500ad004600d80110002026a008c01700ae093c00880170d621d64318800d10f2015a00dc00d0022015c00b93c100ae006c3f189072ca25bcc027401b8ab6050418487e1236e040a00bc01f002e006c011802101a9008e294805729f2131c715804e8043006c00b80210d9200b2010c01b07e2005c00f855b008e013a00dc017089e503400b844f00b600340088057002e007c29480210d8e006c71c85d501ce121429489a10fb61f947fb8022803714a4242844f00361b1c12189a1004e158c01740278fbe217c3f285b10072009c02f8092804f14a4011c383011d0086227801b0d8e015c00685d303a2131ca81802f1c721d5412183270aa1006e2c6801b26e5007e00b80010146113c02d80a8802f0384b28805280230324b2880c0801b008c00b800d00f6004400f400d803e0084000800d004e3d1c29482ed26d9009e00f80210bc61f6c1f0863323a200d2012c15d032d00460088f170c6200ac23e80252696111477c8a5b04aa16c40a08026806b00040088f12804b008c26380111e2e00040088f13001a3c5475e80d7026e050401280b300f50096294863107c2011402195c508ba1f9442d80a10cae0fe2011c5a900550086008800d049e3c5200fc0111d79005e008800d1e290046b28802a801b00acb28800c800b14a431c80052301003606b88c5026d001e02480648003001cb448000800f003402b8007001a000404280e0800f5944000c00d005a003400b80d102c214dc04c80110112038c2cc8007016e00048bc4007803e003403280890022008403a805907c6015c00b80d10282058429b803900a6093ca5c87e30f86001c08a808a800f003402b801701a2050400f80650072014ca5c87e3120e16640b080110112038c0618051012a1dc47f4804f2e122b4c0608301000d005e008801f001a019402b8039011204ec29780bb004201d41f180590892494404592b71256014c02784c7036a52e2008c00d00ae03540558053019e18e40088f1f01a10046006801f00ca1a7c2298074801b16bc00b952d0b3600440b48023006a003200bc01102d2125400b85af22e228e4a964017802216bc908833101b605a42cc8fe92516161427488f302f600ac0a98059002e04841f180ef00fe5b9200bc4d90a6a027c00b81d2804700440b4849522e22f3200bc17b039e054c06f852f08de4e6a008c3310b32008c3be81692bbe004471680db002d008e0b495df002238b494585350a66005e00b802480234ca401180190021008e01184630b361b0450940239c5a008c0b4932b0106166c05383310096446a041c27d2652) (ReplayFast.packedGroup 5 0x9ac553800d003600e400195830f861f8c03f94b8804318e4553800d003600e4001819503e204ec12396ca8023001c00880050662002c26183db00da5554248829d125e556410892bf01e20a5a00fcaa7001a006c01c824f29721f8c3ed87c3230e4c2a002c007012a0054005938104d600040018223154e003400d8039000618e41258239014206243f180050f8648d200ac00700164e041358aa7001a006c01c8003031a0a5400380010362002c497814b0662130c00d8003031a14c45c384b504ca093c40392bf046a217c2d885e1097a06ca005c0070002007c0058023002a521c07b81630c720f8c010804702350086003801b290e000c0c5814d04c20bd200ac0230016008400f801b0006065411a81f10a620854b12809504c218e409c80150061008e0058021003e006c00186af0d92065411a81eb03e2078429882150c7200c47fe88cf15fa09ac4b6809504c204e400a400b803e008401183e3004e002c553800d003600e4001802b00520652015c01b048e007c010802307c6009c005853100562a9c006801b00724bcc018402b954e003400d803900530534039400b80062a9c006818d046a05340058094804f0084000802700ee08d2013c0210002000c01381950d92011c0c14027954e0034011805907c6008400f801b0a62009c0388094804f2a9c006801b0072091c0d0802700621f9441687c501420444b60402780361b240b38bb08047008400f800103d605c43648023008e050a011c00302fe0534b5e80948043006c01083e302e2008c0b18255000605fc553800d007204ec05087e3120e06fc0a14023803602ac0de892b098e032c0a14021803602ac00f80030042008c0c6819f031624ac26380cb0305008e00d8aa7001a00e415b40218036007c553800d0072000c12a802102fe05c43188ac88043006c12a801f0bc61f6cae28003154e003402c80210319007e0008aa7001a05ac1f18059003e006c00081e9023206ec0d8824f018e1ac4011812b1256131c0d540238002000c0c480219086006a00fcaa7001a00040b5805907c61b2400f80470171007e0038001290e04ac00180bd0311006eb2880210036000c553800d0412086c08b801f02aa02ec02c83e30002072c298803c803f001c00f82070036008c00081cb043608843188021022e1abc9c0826b0cb2560a011c6c3003d008600f86c30042025400182090442008c0aa83e3000249ac0e54023800e006c00f8021012a000c104821b0002072c196824d0c6624bc9c0833b04d60a6c51680e88043001c00f80ed06620964011802102aa130c5ec92be80470aac00340218036088410d80030412))) (q (q (ReplayFast.packedGroup 4 0x10c2948007230e012400d8041004a00d48e080bb096a052c0278027005a01541f19421046e1ee2012c1fb0082050402185290092015c00a802d07c600e4030804c800f22640228049066200042ce8043000e0094153805d009a042c00581070325001e0058039009a00fc024808d001a0004021859d120222643ed88c10b224d543ac8775037e1ac43db81dd0792014c0fd800700bd00e640b8048804b1f6c0fd81af001a012401c80230b3a00d4153813b00b60282004d30f0095001e01280068007000c004800680cb000c033400f8006003a031c00305a1017e00182be80bb446c003405b80061a1202cc989000d015e102800680a7000c043405195da001a027c92f000d013600190d68097000c0ec40498006074a023c003039d01160018e088087000c86a403f8006436201ec0030d9d00de00181a4806b000c81d4031800605ea017c00321bd00b600190d08057000c0a9402980060482013c0b1000d008e0ae80068043000c7cb401f80063e4a00ec00301dd006e2458006802b01b400340118d620074ae2400b80060172002c0b3000d000eb28800700fa001c005806d2aaa5564198800509860f6c175800304ba034a001c007002a18e40018001001609dc497814b270209ac00d80110042008c0c5813b003d008e003800b2702) (ReplayFast.packedGroup 3 0x50400080370a52018c2c88009012a1d7412580168013001c0028001006e164400c80470eea0024018801d0282003c0258023028e068c3c18c5f13960204aa280290fb651f2007c007000a0024018801d0032011c00080370c9218c40a0800b0d620dc49aa829f007a025444c8243028e32240084009800e001400780090095003e0038005000200dc031803b0c92007400794f9098e002c2c8824704f100260038005003a19240998001006e14c4031803b00ca0184a5c8b8700260f8c3f1814b00561f0c028826b001100660038005000200dc29480190096018c01d801d0282006c019802a80370164003c00103f6)) (q (ReplayFast.packedGroup 1 0x82003c00b000a0024212859d0016113c0038bfc801314a40028009003d002e00080370a52001400e80099e32001e2c8800a800b002c0038005003a) (ReplayFast.packedGroup 0 0x8079001900060008015001653240014001800a0004003802f08a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43250 : (runProg 6 (evenMask 217) (s43250,get4 s43250 0) p43250).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1060 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3895 := (m.poolC true [7] [4, 32] 1 0 (by decide))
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
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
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
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4323 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 47] [32] 0 0 (by decide))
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
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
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
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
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
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [24, 58] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [24, 58] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [24, 58] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [24, 58] 1 0 (by decide))
  have Z5923 := (m.poolC false [39] [24, 58] 1 0 (by decide))
  have Z5951 := (m.poolC false [63] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [24] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [58] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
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
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [24] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [58] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 46] [58] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [24] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6709 := (m.poolC false [54, 63] [24] 0 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6711 := (m.poolC false [54, 63] [58] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h21 h24 h38 h39 h46 h52 h70 h72 h80 h85 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s43250 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3439,Z7125,(R u1 Z3 1)⟩,⟨(R Z1013 u52 52),Z4266,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1760,(R (R Z4863 u8 8) u72 72),Z1760,Z1760⟩,⟨(R u116 Z2676 116),(R Z6400 u128 128),(R u116 Z2676 116),(R u116 Z2676 116)⟩⟩,⟨⟨(R Z164 u8 8),Z3691,(R Z7504 u24 24),(R Z164 u8 8)⟩,⟨Z1182,Z4422,Z1182,Z1182⟩,⟨(R u101 Z1937 101),Z5423,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2808,Z6594,Z2808,Z2808⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z3887,Z7694,(R (R Z590 u16 16) u44 44)⟩,⟨(R u27 Z1395 27),Z4568,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2257 108),Z5848,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 Z2973 121),Z6798,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u80 Z807 80),Z4096,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1537,Z4720,Z1537,Z1537⟩,⟨Z2429,(R Z6068 u70 70),Z2429,Z2429⟩,⟨Z3257,(R Z6949 u70 70),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3515,(R Z7151 u128 128),(R u65 Z24 65)⟩,⟨(R u116 Z1034 116),Z4308,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1818,(R (R Z4901 u8 8) u72 72),Z1818,Z1818⟩,⟨(R u116 Z2693 116),(R Z6486 u24 24),(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3747,Z7529,(R (R Z272 u5 5) u38 38)⟩,⟨Z1236,Z4466,Z1236,Z1236⟩,⟨(R (R (R Z2033 u8 8) u38 38) u39 39),Z5466,(R (R (R Z2033 u8 8) u38 38) u39 39),(R (R (R Z2033 u8 8) u38 38) u39 39)⟩,⟨Z2850,(R Z6628 u128 128),Z2850,Z2850⟩⟩,⟨⟨(R Z643 u5 5),(R (R Z3995 u8 8) u72 72),(R Z7731 u128 128),(R Z643 u5 5)⟩,⟨(R u91 Z1427 91),Z4606,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2273 108),(R Z5956 u70 70),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6834,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4134,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u27 Z1554 27),(R (R Z4761 u8 8) u72 72),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u57 Z2490 57),(R Z6096 u70 70),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3275,(R Z6983 u70 70),Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3578,(R Z7338 u24 24),(R u10 (R u1 Z40 1) 10)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z4344,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u116 Z1854 116),Z5117,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u101 Z2732 101),Z6515,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u65 Z447 65),Z3810,(R Z7566 u128 128),(R u65 Z447 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4506,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u121 Z2096 121),Z5508,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u116 Z2891 116),(R Z6721 u70 70),(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨(R u46 (R u10 Z689 10) 46),(R (R Z4022 u8 8) u72 72),(R Z7768 u128 128),(R u46 (R u10 Z689 10) 46)⟩,⟨(R Z1499 u85 85),Z4650,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u46 Z2332 46),Z6010,(R u46 Z2332 46),(R u46 Z2332 46)⟩,⟨(R u121 Z3132 121),Z6860,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z908,Z4178,Z908,Z908⟩,⟨(R u91 Z1596 91),(R (R Z4808 u8 8) u72 72),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2563 u52 52),Z6158,(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3325,(R (R Z7008 u70 70) u128 128),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3637,Z7362,(R u65 Z115 65)⟩,⟨(R (R Z1142 u70 70) u85 85),Z4378,(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,⟨(R u101 Z1890 101),Z5187,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R Z2779 u38 38),Z6560,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z512,Z3839,(R Z7657 u24 24),Z512⟩,⟨(R u27 Z1364 27),Z4534,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R Z2195 u44 44),Z5747,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z2939 121),Z6746,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u80 Z754 80),(R (R Z4048 u8 8) u72 72),(R Z7817 u128 128),(R u80 Z754 80)⟩,⟨Z1516,Z4682,Z1516,Z1516⟩,⟨Z2388,(R Z6046 u70 70),Z2388,Z2388⟩,⟨(R u46 Z3178 46),(R Z6896 u70 70),(R u46 Z3178 46),(R u46 Z3178 46)⟩⟩,⟨⟨Z934,Z4228,Z934,Z934⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z4836 u8 8) u72 72),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2586,(R Z6355 u24 24),Z2586,Z2586⟩,⟨Z3376,Z7086,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3446,Z7132,(R u1 Z9 1)⟩,⟨(R u116 Z1019 116),Z4278,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1765,(R (R Z4867 u8 8) u72 72),Z1765,Z1765⟩,⟨(R u116 Z2680 116),(R Z6456 u24 24),(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨Z177,Z3697,(R (R Z7511 u24 24) u128 128),Z177⟩,⟨Z1194,Z4436,Z1194,Z1194⟩,⟨(R u101 Z1987 101),Z5432,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2819,(R Z6598 u128 128),Z2819,Z2819⟩⟩,⟨⟨(R u108 (R u80 Z609 80) 108),(R (R Z3976 u8 8) u72 72),Z7700,(R u108 (R u80 Z609 80) 108)⟩,⟨(R u27 Z1399 27),Z4580,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2261 108),Z5869,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 Z2977 121),(R Z6805 u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u80 Z815 80),Z4106,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨Z1541,Z4728,Z1541,Z1541⟩,⟨Z2433,(R Z6072 u70 70),Z2433,Z2433⟩,⟨(R Z3262 u128 128),(R Z6956 u70 70),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3522,Z7170,(R u65 Z28 65)⟩,⟨(R u21 Z1044 21),Z4318,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1831,Z4953,Z1831,Z1831⟩,⟨(R u116 Z2697 116),(R (R Z6491 u24 24) u128 128),(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z3754,Z7536,(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨Z1245,Z4472,Z1245,Z1245⟩,⟨Z2058,Z5472,Z2058,Z2058⟩,⟨Z2856,Z6702,Z2856,Z2856⟩⟩,⟨⟨Z666,(R (R Z4000 u8 8) u72 72),Z7738,Z666⟩,⟨Z1447,Z4616,Z1447,Z1447⟩,⟨(R u46 (R u37 Z2278 37) 46),Z5974,(R u46 (R u37 Z2278 37) 46),(R u46 (R u37 Z2278 37) 46)⟩,⟨(R (R Z3073 u44 44) u52 52),Z6839,(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨(R u65 Z866 65),Z4147,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1565 27),(R (R Z4766 u8 8) u72 72),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u121 Z2519 121),(R (R Z6100 u70 70) u128 128),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3279,(R Z6990 u70 70),Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3595,Z7344,(R u10 (R u1 Z44 1) 10)⟩,⟨(R u21 Z1102 21),Z4354,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u116 (R u108 Z1858 108) 116),Z5138,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨Z2753,Z6525,Z2753,Z2753⟩⟩,⟨⟨(R u10 Z463 10),Z3816,(R Z7638 u24 24),(R u10 Z463 10)⟩,⟨Z1307,Z4514,Z1307,Z1307⟩,⟨(R u46 Z2122 46),Z5610,(R u46 Z2122 46),(R u46 Z2122 46)⟩,⟨(R u116 Z2898 116),(R Z6728 u70 70),(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨(R (R (R Z722 u70 70) u74 74) u110 110),(R (R Z4028 u8 8) u72 72),(R Z7775 u128 128),(R (R (R Z722 u70 70) u74 74) u110 110)⟩,⟨Z1503,Z4659,Z1503,Z1503⟩,⟨(R u46 Z2341 46),Z6021,(R u46 Z2341 46),(R u46 Z2341 46)⟩,⟨(R u121 Z3142 121),Z6876,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z918,Z4186,Z918,Z918⟩,⟨Z1606,(R (R Z4812 u8 8) u72 72),Z1606,Z1606⟩,⟨(R u116 Z2571 116),(R Z6246 u24 24),(R u116 Z2571 116),(R u116 Z2571 116)⟩,⟨Z3333,(R (R Z7015 u70 70) u128 128),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3644,(R Z7369 u128 128),(R u65 Z125 65)⟩,⟨(R Z1147 u70 70),Z4394,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R u101 Z1894 101),Z5191,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2792,Z6564,Z2792,Z2792⟩⟩,⟨⟨(R u27 Z522 27),Z3859,(R Z7664 u24 24),(R u27 Z522 27)⟩,⟨(R u91 Z1380 91),Z4542,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2201 108),Z5751,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 Z2943 121),Z6768,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u80 Z759 80),Z4063,(R Z7852 u128 128),(R u80 Z759 80)⟩,⟨Z1524,Z4692,Z1524,Z1524⟩,⟨Z2401,(R (R Z6054 u24 24) u70 70),Z2401,Z2401⟩,⟨(R Z3206 u128 128),(R Z6918 u70 70),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u27 Z945 27),Z4238,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z4843 u8 8) u72 72),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R Z2616 u52 52),Z6362,(R Z2616 u52 52),(R Z2616 u52 52)⟩,⟨Z3384,(R Z7107 u24 24),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3465,Z7137,(R u1 Z16 1)⟩,⟨Z1026,Z4288,Z1026,Z1026⟩,⟨(R Z1787 u39 39),(R (R Z4886 u8 8) u72 72),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u116 Z2684 116),(R Z6462 u24 24),(R u116 Z2684 116),(R u116 Z2684 116)⟩⟩,⟨⟨Z191,Z3719,Z7517,Z191⟩,⟨(R Z1198 u85 85),Z4448,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z1997 101),Z5443,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R Z2830 u39 39),Z6612,(R Z2830 u39 39),(R Z2830 u39 39)⟩⟩,⟨⟨Z624,(R (R Z3982 u8 8) u72 72),Z7707,Z624⟩,⟨(R u27 Z1403 27),Z4588,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2265 108),Z5875,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z2981 121),(R Z6821 u24 24),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u80 (R Z824 u72 72) 80),Z4114,(R u80 (R Z824 u72 72) 80),(R u80 (R Z824 u72 72) 80)⟩,⟨Z1545,(R (R Z4744 u8 8) u72 72),Z1545,Z1545⟩,⟨(R u46 Z2438 46),(R Z6084 u70 70),(R u46 Z2438 46),(R u46 Z2438 46)⟩,⟨Z3267,(R (R Z6972 u24 24) u70 70),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3563,Z7311,(R u65 Z32 65)⟩,⟨(R u21 Z1053 21),Z4326,(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨(R u108 Z1846 108),Z5086,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u37 Z2703 37),Z6495,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R Z348 u72 72),Z3775,Z7543,(R Z348 u72 72)⟩,⟨(R Z1251 u72 72),Z4486,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R Z2062 u72 72),Z5493,(R Z2062 u72 72),(R Z2062 u72 72)⟩,⟨Z2861,(R Z6709 u128 128),Z2861,Z2861⟩⟩,⟨⟨Z671,(R (R Z4007 u8 8) u72 72),Z7745,Z671⟩,⟨(R u21 Z1467 21),Z4628,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R u37 Z2291 37),Z5990,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u116 Z3093 116),Z6846,(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z887,Z4156,Z887,Z887⟩,⟨(R u27 Z1572 27),(R (R Z4785 u8 8) u72 72),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2541,Z6126,Z2541,Z2541⟩,⟨Z3283,(R Z6996 u70 70),Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3603,Z7351,(R u65 Z71 65)⟩,⟨Z1112,Z4360,Z1112,Z1112⟩,⟨(R u108 Z1862 108),Z5153,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2764,Z6534,Z2764,Z2764⟩⟩,⟨⟨(R u10 Z472 10),Z3823,(R Z7643 u24 24),(R u10 Z472 10)⟩,⟨Z1344,Z4520,Z1344,Z1344⟩,⟨(R u46 (R u10 Z2136 10) 46),Z5648,(R u46 (R u10 Z2136 10) 46),(R u46 (R u10 Z2136 10) 46)⟩,⟨(R u57 Z2926 57),Z6734,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z738,(R (R Z4035 u8 8) u72 72),Z7794,Z738⟩,⟨Z1507,Z4666,Z1507,Z1507⟩,⟨(R u46 (R Z2350 u38 38) 46),(R Z6028 u128 128),(R u46 (R Z2350 u38 38) 46),(R u46 (R Z2350 u38 38) 46)⟩,⟨(R u121 Z3150 121),(R Z6883 u128 128),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z925,Z4195,Z925,Z925⟩,⟨(R u80 Z1635 80),(R (R Z4824 u8 8) u72 72),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u116 Z2578 116),Z6262,(R u116 Z2578 116),(R u116 Z2578 116)⟩,⟨Z3341,(R Z7034 u70 70),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3661,(R Z7376 u128 128),(R u65 Z130 65)⟩,⟨(R u21 Z1162 21),Z4407,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u101 Z1898 101),Z5210,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2800,(R Z6568 u128 128),Z2800,Z2800⟩⟩,⟨⟨(R u91 Z550 91),Z3863,(R Z7680 u24 24),(R u91 Z550 91)⟩,⟨(R u91 Z1384 91),Z4548,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2222,Z5785,Z2222,Z2222⟩,⟨(R u57 Z2947 57),Z6774,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z764,Z4072,Z764,Z764⟩,⟨Z1528,Z4706,Z1528,Z1528⟩,⟨(R Z2407 u39 39),(R Z6060 u70 70),(R Z2407 u39 39),(R Z2407 u39 39)⟩,⟨(R (R Z3210 u110 110) u128 128),(R Z6923 u70 70),(R (R Z3210 u110 110) u128 128),(R (R Z3210 u110 110) u128 128)⟩⟩,⟨⟨(R u91 Z977 91),Z4250,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1712,(R (R Z4852 u8 8) u72 72),Z1712,Z1712⟩,⟨(R u116 Z2626 116),Z6368,(R u116 Z2626 116),(R u116 Z2626 116)⟩,⟨Z3390,(R Z7113 u24 24),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3508,(R Z7144 u128 128),(R u65 Z20 65)⟩,⟨(R u116 Z1030 116),Z4298,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1813,(R (R Z4893 u8 8) u72 72),Z1813,Z1813⟩,⟨(R u116 Z2688 116),(R Z6476 u24 24),(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3742,Z7522,(R u101 (R u65 Z238 65) 101)⟩,⟨Z1229,Z4458,Z1229,Z1229⟩,⟨Z2009,Z5460,Z2009,Z2009⟩,⟨Z2839,Z6622,Z2839,Z2839⟩⟩,⟨⟨Z634,(R (R Z3990 u8 8) u72 72),Z7724,Z634⟩,⟨(R u91 Z1423 91),Z4598,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2269 108),Z5919,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z6828 u24 24) u128 128),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u80 (R Z828 u72 72) 80),Z4126,(R u80 (R Z828 u72 72) 80),(R u80 (R Z828 u72 72) 80)⟩,⟨Z1549,(R (R Z4756 u8 8) u72 72),Z1549,Z1549⟩,⟨(R u108 (R u80 Z2468 80) 108),(R Z6092 u70 70),(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,⟨Z3271,(R (R Z6979 u24 24) u70 70),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3572,(R Z7319 u128 128),(R u1 Z36 1)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z4334,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u116 Z1850 116),Z5095,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6503,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨Z406,Z3786,Z7559,Z406⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4498,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u57 Z2076 57),Z5504,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R (R Z2881 u24 24) u52 52),(R Z6715 u70 70),(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩⟩,⟨⟨Z679,(R (R Z4014 u8 8) u72 72),Z7761,Z679⟩,⟨Z1489,Z4640,Z1489,Z1489⟩,⟨(R u101 Z2320 101),Z5994,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z3111 57),Z6853,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z901,Z4166,Z901,Z901⟩,⟨(R u91 Z1586 91),(R (R Z4802 u8 8) u72 72),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2558,Z6138,Z2558,Z2558⟩,⟨Z3317,(R Z7001 u70 70),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3620,Z7357,(R u1 Z92 1)⟩,⟨Z1132,Z4368,Z1132,Z1132⟩,⟨(R u37 Z1883 37),Z5174,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R Z2774 u38 38),Z6540,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u10 Z481 10),Z3828,(R Z7650 u24 24),(R u10 Z481 10)⟩,⟨Z1355,Z4527,Z1355,Z1355⟩,⟨Z2170,Z5724,Z2170,Z2170⟩,⟨(R u121 Z2932 121),Z6739,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4042 u8 8) u72 72),Z7810,(R Z747 u16 16)⟩,⟨Z1511,Z4672,Z1511,Z1511⟩,⟨(R u46 (R Z2355 u38 38) 46),(R Z6032 u70 70),(R u46 (R Z2355 u38 38) 46),(R u46 (R Z2355 u38 38) 46)⟩,⟨(R u46 Z3172 46),(R Z6890 u70 70),(R u46 Z3172 46),(R u46 Z3172 46)⟩⟩,⟨⟨Z930,Z4212,Z930,Z930⟩,⟨(R u80 Z1646 80),(R (R Z4829 u8 8) u72 72),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u116 Z2582 116),Z6288,(R u116 Z2582 116),(R u116 Z2582 116)⟩,⟨Z3359,Z7060,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z156,Z3668,(R Z7397 u128 128),Z156⟩,⟨Z1168,Z4414,Z1168,Z1168⟩,⟨(R u101 Z1903 101),Z5309,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2804,Z6583,Z2804,Z2804⟩⟩,⟨⟨Z560,Z3875,(R (R Z7687 u24 24) u128 128),Z560⟩,⟨(R u91 Z1389 91),Z4556,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2253 108),Z5816,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u57 Z2951 57),(R Z6794 u24 24),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z770,Z4084,Z770,Z770⟩,⟨Z1532,Z4714,Z1532,Z1532⟩,⟨Z2418,(R Z6064 u70 70),Z2418,Z2418⟩,⟨Z3234,(R Z6930 u70 70),Z3234,Z3234⟩⟩,⟨⟨Z989,Z4258,Z989,Z989⟩,⟨(R Z1737 u38 38),(R (R Z4858 u8 8) u72 72),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2639,Z6390,Z2639,Z2639⟩,⟨Z3432,Z7118,Z3432,Z3432⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3441,(R Z7127 u128 128),(R u1 Z5 1)⟩,⟨(R (R Z1014 u24 24) u52 52),Z4270,(R (R Z1014 u24 24) u52 52),(R (R Z1014 u24 24) u52 52)⟩,⟨Z1761,(R (R Z4864 u8 8) u72 72),Z1761,Z1761⟩,⟨(R u116 Z2677 116),(R Z6450 u24 24),(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨(R Z166 u8 8),Z3692,(R Z7507 u24 24),(R Z166 u8 8)⟩,⟨Z1183,Z4426,Z1183,Z1183⟩,⟨(R (R Z1957 u70 70) u110 110),Z5428,(R (R Z1957 u70 70) u110 110),(R (R Z1957 u70 70) u110 110)⟩,⟨Z2810,Z6595,Z2810,Z2810⟩⟩,⟨⟨(R u80 Z596 80),Z3891,Z7695,(R u80 Z596 80)⟩,⟨(R u27 Z1396 27),Z4572,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2258 108),Z5849,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 Z2974 121),Z6801,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u80 Z809 80),Z4098,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1538,Z4722,Z1538,Z1538⟩,⟨Z2430,(R Z6069 u70 70),Z2430,Z2430⟩,⟨(R Z3258 u128 128),(R Z6950 u70 70),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3517,Z7164,(R u65 Z25 65)⟩,⟨(R u116 Z1035 116),Z4310,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1819,(R (R Z4902 u8 8) u72 72),Z1819,Z1819⟩,⟨(R u116 Z2694 116),(R Z6488 u24 24),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨Z300,Z3749,(R Z7530 u128 128),Z300⟩,⟨Z1238,Z4467,Z1238,Z1238⟩,⟨(R (R (R Z2034 u8 8) u38 38) u39 39),Z5467,(R (R (R Z2034 u8 8) u38 38) u39 39),(R (R (R Z2034 u8 8) u38 38) u39 39)⟩,⟨Z2853,Z6678,Z2853,Z2853⟩⟩,⟨⟨Z647,(R (R Z3996 u8 8) u72 72),(R Z7732 u128 128),Z647⟩,⟨(R u91 Z1428 91),Z4608,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2274 108),Z5958,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6836,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4136,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u27 Z1558 27),(R (R Z4762 u8 8) u72 72),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u57 Z2493 57),(R (R Z6097 u70 70) u128 128),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3276,(R Z6984 u70 70),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3579,(R Z7341 u24 24),(R u1 Z41 1)⟩,⟨Z1095,Z4346,Z1095,Z1095⟩,⟨(R u108 Z1855 108),Z5125,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u101 Z2734 101),Z6516,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u65 Z450 65),Z3811,(R Z7633 u24 24),(R u65 Z450 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4508,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u121 Z2106 121),Z5568,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u116 Z2892 116),(R Z6722 u70 70),(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨(R u46 (R u10 Z690 10) 46),(R (R Z4023 u8 8) u72 72),Z7771,(R u46 (R u10 Z690 10) 46)⟩,⟨Z1500,Z4652,Z1500,Z1500⟩,⟨(R u46 Z2333 46),Z6018,(R u46 Z2333 46),(R u46 Z2333 46)⟩,⟨(R u121 Z3136 121),Z6861,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z909,Z4180,Z909,Z909⟩,⟨(R u91 Z1597 91),(R (R Z4809 u8 8) u72 72),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2567 u52 52),Z6161,(R Z2567 u52 52),(R Z2567 u52 52)⟩,⟨Z3326,(R Z7011 u70 70),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3639,Z7365,(R u65 Z116 65)⟩,⟨(R (R Z1144 u70 70) u85 85),Z4380,(R (R Z1144 u70 70) u85 85),(R (R Z1144 u70 70) u85 85)⟩,⟨(R u101 Z1891 101),Z5188,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2780,Z6561,Z2780,Z2780⟩⟩,⟨⟨(R u27 Z515 27),Z3841,(R Z7658 u24 24),(R u27 Z515 27)⟩,⟨(R u27 Z1377 27),Z4536,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2197 108),Z5748,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2940 121),(R Z6747 u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u80 Z755 80),Z4052,Z7846,(R u80 Z755 80)⟩,⟨Z1517,Z4684,Z1517,Z1517⟩,⟨Z2389,(R Z6047 u70 70),Z2389,Z2389⟩,⟨Z3193,(R Z6898 u70 70),Z3193,Z3193⟩⟩,⟨⟨Z935,Z4230,Z935,Z935⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z4838 u8 8) u72 72),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2587,(R Z6356 u24 24),Z2587,Z2587⟩,⟨Z3378,Z7087,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3447,Z7134,(R u1 Z10 1)⟩,⟨Z1021,Z4280,Z1021,Z1021⟩,⟨Z1773,(R (R Z4869 u8 8) u72 72),Z1773,Z1773⟩,⟨(R u116 Z2681 116),(R Z6458 u24 24),(R u116 Z2681 116),(R u116 Z2681 116)⟩⟩,⟨⟨(R Z188 u72 72),Z3706,Z7512,(R Z188 u72 72)⟩,⟨(R Z1195 u85 85),Z4442,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z1988 101),Z5433,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨Z2824,(R Z6599 u128 128),Z2824,Z2824⟩⟩,⟨⟨(R u108 (R u80 Z610 80) 108),(R (R Z3978 u8 8) u72 72),Z7702,(R u108 (R u80 Z610 80) 108)⟩,⟨(R u27 Z1400 27),Z4582,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2262 108),Z5870,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z2978 121),(R Z6818 u24 24),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u80 Z816 80),Z4108,(R u80 Z816 80),(R u80 Z816 80)⟩,⟨Z1542,Z4730,Z1542,Z1542⟩,⟨Z2434,(R Z6081 u70 70),Z2434,Z2434⟩,⟨Z3263,(R Z6957 u70 70),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3524,(R Z7171 u128 128),(R u65 Z29 65)⟩,⟨(R u21 Z1046 21),Z4320,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R (R Z1839 u44 44) u52 52),Z5052,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u116 Z2698 116),(R (R Z6492 u24 24) u128 128),(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨(R (R Z326 u5 5) u39 39),Z3756,Z7537,(R (R Z326 u5 5) u39 39)⟩,⟨(R Z1248 u72 72),Z4476,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R Z2059 u72 72),Z5490,(R Z2059 u72 72),(R Z2059 u72 72)⟩,⟨Z2857,Z6704,Z2857,Z2857⟩⟩,⟨⟨Z668,(R (R Z4002 u8 8) u72 72),Z7739,Z668⟩,⟨(R u21 Z1449 21),Z4618,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R u46 (R u37 Z2281 37) 46),Z5976,(R u46 (R u37 Z2281 37) 46),(R u46 (R u37 Z2281 37) 46)⟩,⟨(R Z3074 u52 52),Z6840,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R Z878 u85 85),Z4150,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u27 Z1566 27),(R (R Z4767 u8 8) u72 72),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u121 Z2529 121),Z6106,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3280,(R (R Z6991 u70 70) u128 128),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3598,Z7345,(R u1 Z45 1)⟩,⟨(R u21 Z1103 21),Z4355,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u108 Z1859 108),Z5141,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2754,Z6526,Z2754,Z2754⟩⟩,⟨⟨(R u10 Z466 10),Z3817,(R Z7640 u24 24),(R u10 Z466 10)⟩,⟨(R u10 Z1321 10),Z4515,(R u10 Z1321 10),(R u10 Z1321 10)⟩,⟨(R u46 (R u10 Z2124 10) 46),Z5613,(R u46 (R u10 Z2124 10) 46),(R u46 (R u10 Z2124 10) 46)⟩,⟨Z2901,(R Z6729 u70 70),Z2901,Z2901⟩⟩,⟨⟨Z724,(R (R Z4030 u8 8) u72 72),Z7788,Z724⟩,⟨Z1504,Z4660,Z1504,Z1504⟩,⟨(R u46 Z2342 46),Z6022,(R u46 Z2342 46),(R u46 Z2342 46)⟩,⟨(R u121 Z3143 121),(R Z6877 u128 128),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z920,Z4187,Z920,Z920⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z4813 u8 8) u72 72),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨Z2573,Z6250,Z2573,Z2573⟩,⟨Z3335,(R Z7028 u70 70),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3645,Z7372,(R u65 Z126 65)⟩,⟨Z1148,Z4396,Z1148,Z1148⟩,⟨(R u101 Z1895 101),Z5192,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2794,(R Z6565 u128 128),Z2794,Z2794⟩⟩,⟨⟨(R u27 Z524 27),Z3860,(R Z7665 u24 24),(R u27 Z524 27)⟩,⟨(R u91 Z1381 91),Z4544,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2203 108),Z5752,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z2944 121),Z6769,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u80 Z760 80),Z4064,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨Z1525,Z4696,Z1525,Z1525⟩,⟨(R Z2403 u39 39),(R (R Z6055 u24 24) u70 70),(R Z2403 u39 39),(R Z2403 u39 39)⟩,⟨(R (R Z3207 u110 110) u128 128),(R (R Z6920 u24 24) u70 70),(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩⟩,⟨⟨(R u27 Z954 27),Z4240,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z4845 u8 8) u72 72),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2618 u52 52),Z6363,(R Z2618 u52 52),(R Z2618 u52 52)⟩,⟨Z3385,(R Z7108 u24 24),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3491,Z7140,(R u1 Z17 1)⟩,⟨Z1027,Z4290,Z1027,Z1027⟩,⟨(R Z1788 u39 39),(R (R Z4887 u8 8) u72 72),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u116 Z2685 116),(R Z6463 u24 24),(R u116 Z2685 116),(R u116 Z2685 116)⟩⟩,⟨⟨(R Z192 u72 72),Z3721,Z7519,(R Z192 u72 72)⟩,⟨Z1199,Z4450,Z1199,Z1199⟩,⟨(R u101 Z1998 101),Z5444,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R Z2831 u39 39),Z6618,(R Z2831 u39 39),(R Z2831 u39 39)⟩⟩,⟨⟨Z628,(R (R Z3984 u8 8) u72 72),Z7709,Z628⟩,⟨(R u27 Z1404 27),Z4590,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2266 108),(R Z5879 u70 70),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 Z2982 121),(R Z6824 u24 24),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u80 (R Z825 u72 72) 80),Z4116,(R u80 (R Z825 u72 72) 80),(R u80 (R Z825 u72 72) 80)⟩,⟨Z1546,(R (R Z4753 u8 8) u72 72),Z1546,Z1546⟩,⟨Z2443,(R Z6089 u70 70),Z2443,Z2443⟩,⟨Z3268,(R (R Z6973 u24 24) u70 70),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3564,Z7312,(R u65 Z33 65)⟩,⟨(R u21 Z1055 21),Z4327,(R u21 Z1055 21),(R u21 Z1055 21)⟩,⟨(R u116 Z1847 116),Z5089,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6498,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R Z349 u72 72),Z3776,Z7544,(R Z349 u72 72)⟩,⟨(R Z1252 u72 72),Z4488,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R Z2063 u72 72),Z5497,(R Z2063 u72 72),(R Z2063 u72 72)⟩,⟨Z2862,(R Z6710 u128 128),Z2862,Z2862⟩⟩,⟨⟨(R u10 Z676 10),(R (R Z4008 u8 8) u72 72),Z7746,(R u10 Z676 10)⟩,⟨Z1470,Z4634,Z1470,Z1470⟩,⟨(R u101 Z2313 101),Z5991,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u116 (R u108 Z3098 108) 116),(R Z6847 u128 128),(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨Z894,Z4158,Z894,Z894⟩,⟨(R u91 Z1580 91),(R (R Z4799 u8 8) u72 72),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2547,Z6130,Z2547,Z2547⟩,⟨Z3284,(R Z6998 u70 70),Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u74 74),Z3613,(R Z7352 u128 128),(R (R Z87 u70 70) u74 74)⟩,⟨Z1113,Z4364,Z1113,Z1113⟩,⟨(R u116 Z1863 116),Z5154,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2766,Z6535,Z2766,Z2766⟩⟩,⟨⟨(R u10 Z475 10),Z3824,(R Z7644 u24 24),(R u10 Z475 10)⟩,⟨Z1348,Z4522,Z1348,Z1348⟩,⟨(R u108 Z2145 108),Z5692,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u57 Z2929 57),(R Z6736 u24 24),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z739,(R (R Z4036 u8 8) u72 72),(R Z7795 u128 128),Z739⟩,⟨Z1508,Z4668,Z1508,Z1508⟩,⟨(R u46 (R Z2351 u38 38) 46),(R Z6029 u70 70),(R u46 (R Z2351 u38 38) 46),(R u46 (R Z2351 u38 38) 46)⟩,⟨Z3155,(R Z6885 u70 70),Z3155,Z3155⟩⟩,⟨⟨Z926,Z4198,Z926,Z926⟩,⟨(R u80 Z1640 80),(R (R Z4826 u8 8) u72 72),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u116 Z2579 116),Z6274,(R u116 Z2579 116),(R u116 Z2579 116)⟩,⟨Z3351,(R (R Z7035 u70 70) u128 128),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z139,Z3663,Z7389,Z139⟩,⟨(R u21 Z1163 21),Z4408,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u101 Z1899 101),Z5216,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2801,Z6570,Z2801,Z2801⟩⟩,⟨⟨(R u91 Z554 91),Z3864,(R (R Z7681 u24 24) u128 128),(R u91 Z554 91)⟩,⟨(R u91 Z1385 91),Z4550,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2250 108),Z5788,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u57 Z2948 57),Z6776,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z765,Z4078,Z765,Z765⟩,⟨Z1529,Z4708,Z1529,Z1529⟩,⟨Z2411,(R Z6061 u70 70),Z2411,Z2411⟩,⟨Z3211,(R Z6924 u70 70),Z3211,Z3211⟩⟩,⟨⟨(R u91 Z979 91),Z4252,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1726,(R (R Z4855 u8 8) u72 72),Z1726,Z1726⟩,⟨(R u116 Z2627 116),Z6370,(R u116 Z2627 116),(R u116 Z2627 116)⟩,⟨Z3412,(R Z7115 u24 24),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3509,Z7147,(R u65 Z21 65)⟩,⟨(R u116 Z1031 116),Z4300,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1814,(R (R Z4898 u8 8) u72 72),Z1814,Z1814⟩,⟨(R u116 Z2690 116),(R Z6482 u24 24),(R u116 Z2690 116),(R u116 Z2690 116)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3743,Z7523,(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1231,Z4460,Z1231,Z1231⟩,⟨Z2011,Z5461,Z2011,Z2011⟩,⟨Z2840,Z6623,Z2840,Z2840⟩⟩,⟨⟨Z637,(R (R Z3991 u8 8) u72 72),Z7725,Z637⟩,⟨(R u91 Z1424 91),Z4600,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2270 108),Z5923,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6829,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u80 (R Z829 u72 72) 80),Z4130,(R u80 (R Z829 u72 72) 80),(R u80 (R Z829 u72 72) 80)⟩,⟨Z1550,(R (R Z4757 u8 8) u72 72),Z1550,Z1550⟩,⟨(R u80 Z2470 80),(R Z6093 u70 70),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3272,(R (R Z6980 u24 24) u70 70),Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3574,(R Z7333 u24 24),(R u10 (R u1 Z37 1) 10)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z4336,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨Z1851,Z5100,Z1851,Z1851⟩,⟨(R u37 (R u21 Z2719 21) 37),Z6504,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z3787,(R Z7560 u128 128),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4500,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u57 Z2083 57),Z5505,(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨(R u116 Z2886 116),(R Z6717 u70 70),(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R u46 Z680 46),(R (R Z4016 u8 8) u72 72),(R Z7762 u128 128),(R u46 Z680 46)⟩,⟨(R Z1494 u85 85),Z4644,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u101 Z2322 101),Z5996,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z3112 57),Z6854,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z904,Z4168,Z904,Z904⟩,⟨(R u91 Z1590 91),(R (R Z4803 u8 8) u72 72),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2559,Z6139,Z2559,Z2559⟩,⟨Z3319,(R Z7004 u70 70),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3632,Z7359,(R u1 Z99 1)⟩,⟨Z1134,Z4370,Z1134,Z1134⟩,⟨(R u37 Z1885 37),Z5175,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2776 u38 38),Z6550,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u10 Z482 10),Z3830,(R (R Z7651 u24 24) u128 128),(R u10 Z482 10)⟩,⟨(R Z1356 u74 74),Z4528,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2181,Z5734,Z2181,Z2181⟩,⟨(R u121 Z2933 121),Z6740,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u80 Z751 80),(R (R Z4044 u8 8) u72 72),(R Z7811 u128 128),(R u80 Z751 80)⟩,⟨Z1512,Z4676,Z1512,Z1512⟩,⟨Z2382,(R Z6038 u70 70),Z2382,Z2382⟩,⟨Z3173,(R Z6891 u70 70),Z3173,Z3173⟩⟩,⟨⟨Z931,Z4218,Z931,Z931⟩,⟨(R u80 Z1649 80),(R (R Z4831 u8 8) u72 72),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u116 Z2583 116),(R Z6290 u128 128),(R u116 Z2583 116),(R u116 Z2583 116)⟩,⟨Z3372,(R Z7083 u24 24),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z161,Z3670,(R Z7501 u24 24),Z161⟩,⟨(R Z1173 u24 24),Z4416,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u101 Z1904 101),Z5317,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2805,Z6584,Z2805,Z2805⟩⟩,⟨⟨Z565,Z3880,Z7688,Z565⟩,⟨(R u91 Z1390 91),Z4560,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2254 108),Z5834,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u57 Z2952 57),Z6795,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z776,Z4086,Z776,Z776⟩,⟨Z1533,Z4716,Z1533,Z1533⟩,⟨Z2420,(R Z6065 u70 70),Z2420,Z2420⟩,⟨Z3236,(R (R Z6931 u70 70) u128 128),Z3236,Z3236⟩⟩,⟨⟨Z992,Z4260,Z992,Z992⟩,⟨Z1755,(R (R Z4860 u8 8) u72 72),Z1755,Z1755⟩,⟨Z2646,Z6393,Z2646,Z2646⟩,⟨Z3434,Z7119,Z3434,Z3434⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3443,Z7128,(R u1 Z6 1)⟩,⟨Z1016,Z4272,Z1016,Z1016⟩,⟨Z1762,(R (R Z4865 u8 8) u72 72),Z1762,Z1762⟩,⟨(R u116 Z2678 116),(R Z6452 u24 24),(R u116 Z2678 116),(R u116 Z2678 116)⟩⟩,⟨⟨(R Z167 u8 8),Z3694,(R Z7509 u24 24),(R Z167 u8 8)⟩,⟨Z1184,Z4428,Z1184,Z1184⟩,⟨(R u101 Z1985 101),Z5430,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2811,Z6596,Z2811,Z2811⟩⟩,⟨⟨(R u108 (R u80 Z598 80) 108),(R (R Z3895 u8 8) u72 72),(R Z7696 u128 128),(R u108 (R u80 Z598 80) 108)⟩,⟨(R u27 Z1397 27),Z4576,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2259 108),Z5851,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z2975 121),Z6803,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u80 Z810 80),Z4100,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨Z1539,Z4724,Z1539,Z1539⟩,⟨Z2431,(R Z6070 u70 70),Z2431,Z2431⟩,⟨(R Z3259 u128 128),(R Z6951 u70 70),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3519,Z7165,(R u65 Z26 65)⟩,⟨Z1036,Z4312,Z1036,Z1036⟩,⟨Z1822,Z4919,Z1822,Z1822⟩,⟨(R u116 Z2695 116),(R (R Z6489 u24 24) u128 128),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z3750,Z7531,(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨Z1240,Z4468,Z1240,Z1240⟩,⟨(R (R (R Z2035 u8 8) u38 38) u39 39),Z5469,(R (R (R Z2035 u8 8) u38 38) u39 39),(R (R (R Z2035 u8 8) u38 38) u39 39)⟩,⟨Z2854,(R Z6686 u128 128),Z2854,Z2854⟩⟩,⟨⟨Z650,(R (R Z3998 u8 8) u72 72),Z7733,Z650⟩,⟨(R u91 Z1429 91),Z4610,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 Z2275 108),Z5960,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6837,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4144,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u27 Z1559 27),(R (R Z4764 u8 8) u72 72),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u57 Z2499 57),(R (R Z6098 u70 70) u128 128),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3277,(R Z6987 u70 70),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3589,(R (R Z7342 u24 24) u128 128),(R u1 Z42 1)⟩,⟨(R u21 Z1100 21),Z4348,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u116 Z1856 116),Z5127,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u101 Z2738 101),Z6522,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R Z455 u74 74),Z3813,(R Z7634 u24 24),(R Z455 u74 74)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4510,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2112,Z5571,Z2112,Z2112⟩,⟨Z2895,(R Z6723 u70 70),Z2895,Z2895⟩⟩,⟨⟨(R u46 Z691 46),(R (R Z4024 u8 8) u72 72),Z7773,(R u46 Z691 46)⟩,⟨Z1501,Z4656,Z1501,Z1501⟩,⟨(R u46 Z2335 46),Z6019,(R u46 Z2335 46),(R u46 Z2335 46)⟩,⟨(R u121 Z3137 121),(R Z6862 u128 128),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z913,Z4182,Z913,Z913⟩,⟨(R u91 Z1598 91),(R (R Z4810 u8 8) u72 72),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u116 Z2568 116),(R Z6166 u128 128),(R u116 Z2568 116),(R u116 Z2568 116)⟩,⟨Z3327,(R Z7013 u70 70),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3641,Z7367,(R u65 Z117 65)⟩,⟨(R (R Z1145 u70 70) u85 85),Z4384,(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨(R u101 Z1892 101),Z5189,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2790,Z6562,Z2790,Z2790⟩⟩,⟨⟨(R u27 Z518 27),Z3854,(R (R Z7659 u24 24) u128 128),(R u27 Z518 27)⟩,⟨(R u91 Z1378 91),Z4538,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2198 108),Z5749,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z2941 121),Z6765,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u80 Z757 80),Z4058,(R Z7847 u128 128),(R u80 Z757 80)⟩,⟨Z1518,Z4688,Z1518,Z1518⟩,⟨Z2392,(R Z6048 u70 70),Z2392,Z2392⟩,⟨Z3202,(R Z6899 u70 70),Z3202,Z3202⟩⟩,⟨⟨Z936,Z4232,Z936,Z936⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z4839 u8 8) u72 72),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2592,Z6358,Z2592,Z2592⟩,⟨Z3380,Z7092,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3449,Z7135,(R u1 Z11 1)⟩,⟨(R u116 Z1022 116),Z4284,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1774,(R (R Z4874 u8 8) u72 72),Z1774,Z1774⟩,⟨(R u116 Z2682 116),(R Z6460 u24 24),(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨(R Z189 u72 72),Z3716,Z7513,(R Z189 u72 72)⟩,⟨(R Z1196 u85 85),Z4444,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z1995 101),Z5440,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R Z2827 u39 39),(R Z6600 u128 128),(R Z2827 u39 39),(R Z2827 u39 39)⟩⟩,⟨⟨Z618,(R (R Z3979 u8 8) u72 72),Z7703,Z618⟩,⟨(R u27 Z1401 27),Z4584,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2263 108),Z5871,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z2979 121),(R Z6819 u24 24),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u80 Z819 80),Z4110,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1543,Z4732,Z1543,Z1543⟩,⟨Z2435,(R Z6082 u70 70),Z2435,Z2435⟩,⟨Z3265,(R (R Z6958 u70 70) u128 128),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3525,(R Z7172 u128 128),(R u65 Z30 65)⟩,⟨(R u21 Z1047 21),Z4323,(R u21 Z1047 21),(R u21 Z1047 21)⟩,⟨(R (R Z1843 u44 44) u52 52),Z5053,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u116 Z2699 116),Z6493,(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨Z346,Z3757,(R Z7538 u128 128),Z346⟩,⟨Z1249,Z4480,Z1249,Z1249⟩,⟨(R Z2060 u72 72),Z5491,(R Z2060 u72 72),(R Z2060 u72 72)⟩,⟨Z2858,(R Z6706 u128 128),Z2858,Z2858⟩⟩,⟨⟨Z669,(R (R Z4004 u8 8) u72 72),(R Z7740 u128 128),Z669⟩,⟨(R u21 Z1455 21),Z4620,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u46 (R u37 Z2284 37) 46),(R Z5982 u24 24),(R u46 (R u37 Z2284 37) 46),(R u46 (R u37 Z2284 37) 46)⟩,⟨(R (R Z3076 u44 44) u52 52),Z6843,(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨Z883,Z4152,Z883,Z883⟩,⟨(R u27 Z1570 27),(R (R Z4774 u8 8) u72 72),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u121 Z2532 121),Z6114,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3281,(R Z6992 u70 70),Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3599,Z7348,(R u65 Z64 65)⟩,⟨(R u21 Z1104 21),Z4356,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u116 Z1860 116),Z5144,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2755,(R Z6530 u128 128),Z2755,Z2755⟩⟩,⟨⟨(R u10 Z469 10),Z3818,(R Z7641 u24 24),(R u10 Z469 10)⟩,⟨(R u10 Z1324 10),Z4516,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u46 Z2134 46),Z5625,(R u46 Z2134 46),(R u46 Z2134 46)⟩,⟨(R u116 Z2904 116),(R (R Z6730 u70 70) u128 128),(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨Z735,(R (R Z4032 u8 8) u72 72),Z7789,Z735⟩,⟨Z1505,Z4662,Z1505,Z1505⟩,⟨(R u46 Z2345 46),Z6024,(R u46 Z2345 46),(R u46 Z2345 46)⟩,⟨(R u121 Z3144 121),Z6881,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z922,Z4188,Z922,Z922⟩,⟨(R Z1629 u16 16),(R (R Z4820 u8 8) u72 72),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2574,Z6254,Z2574,Z2574⟩,⟨Z3337,(R Z7029 u70 70),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3651,Z7374,(R u65 Z127 65)⟩,⟨(R u21 Z1160 21),Z4400,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u101 Z1896 101),Z5208,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2797,(R Z6566 u128 128),Z2797,Z2797⟩⟩,⟨⟨(R u27 Z528 27),Z3861,(R (R Z7666 u24 24) u128 128),(R u27 Z528 27)⟩,⟨(R u91 Z1382 91),Z4546,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2205 108),Z5770,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 Z2945 121),Z6770,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z761,Z4066,Z761,Z761⟩,⟨Z1526,Z4700,Z1526,Z1526⟩,⟨(R Z2404 u39 39),(R (R Z6056 u24 24) u70 70),(R Z2404 u39 39),(R Z2404 u39 39)⟩,⟨(R (R Z3208 u110 110) u128 128),(R Z6921 u70 70),(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩⟩,⟨⟨(R u91 Z967 91),Z4242,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z4847 u8 8) u72 72),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u116 Z2621 116),Z6364,(R u116 Z2621 116),(R u116 Z2621 116)⟩,⟨Z3386,(R Z7109 u24 24),Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3495,Z7142,(R (R u1 Z18 1) u5 5)⟩,⟨(R u116 Z1028 116),Z4292,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R Z1791 u39 39),(R (R Z4888 u8 8) u72 72),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u116 Z2686 116),(R Z6464 u24 24),(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨(R Z193 u72 72),Z3722,Z7520,(R Z193 u72 72)⟩,⟨(R Z1200 u85 85),Z4454,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z1999 101),Z5452,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2834,Z6620,Z2834,Z2834⟩⟩,⟨⟨Z630,(R (R Z3986 u8 8) u72 72),Z7710,Z630⟩,⟨(R u91 Z1421 91),Z4592,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2267 108),Z5899,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨Z2998,(R Z6826 u24 24),Z2998,Z2998⟩⟩,⟨⟨(R u80 Z826 80),Z4118,(R u80 Z826 80),(R u80 Z826 80)⟩,⟨Z1547,(R (R Z4754 u8 8) u72 72),Z1547,Z1547⟩,⟨(R u46 Z2449 46),(R Z6090 u70 70),(R u46 Z2449 46),(R u46 Z2449 46)⟩,⟨Z3269,(R (R Z6974 u24 24) u70 70),Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3568,Z7315,(R u65 Z34 65)⟩,⟨(R u21 Z1057 21),Z4328,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨Z1848,Z5090,Z1848,Z1848⟩,⟨(R u37 Z2712 37),Z6501,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R Z350 u72 72),Z3780,(R Z7545 u128 128),(R Z350 u72 72)⟩,⟨(R Z1253 u72 72),Z4492,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2064,Z5500,Z2064,Z2064⟩,⟨Z2867,(R Z6711 u128 128),Z2867,Z2867⟩⟩,⟨⟨(R u10 Z677 10),(R (R Z4010 u8 8) u72 72),(R Z7747 u128 128),(R u10 Z677 10)⟩,⟨Z1476,Z4636,Z1476,Z1476⟩,⟨(R u101 Z2316 101),Z5992,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3105,Z6848,Z3105,Z3105⟩⟩,⟨⟨Z896,Z4162,Z896,Z896⟩,⟨(R u91 Z1584 91),(R (R Z4800 u8 8) u72 72),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2548,Z6134,Z2548,Z2548⟩,⟨Z3285,(R Z6999 u70 70),Z3285,Z3285⟩⟩⟩,⟨⟨⟨Z88,Z3614,Z7353,Z88⟩,⟨Z1114,Z4366,Z1114,Z1114⟩,⟨(R u116 (R u108 Z1864 108) 116),Z5155,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨Z2768,Z6536,Z2768,Z2768⟩⟩,⟨⟨(R u10 Z478 10),Z3825,(R Z7647 u24 24),(R u10 Z478 10)⟩,⟨Z1351,Z4524,Z1351,Z1351⟩,⟨(R u108 Z2157 108),Z5721,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2930 121),Z6737,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z742,(R (R Z4038 u8 8) u72 72),(R Z7796 u128 128),Z742⟩,⟨Z1509,Z4670,Z1509,Z1509⟩,⟨(R u46 (R Z2353 u38 38) 46),(R Z6030 u70 70),(R u46 (R Z2353 u38 38) 46),(R u46 (R Z2353 u38 38) 46)⟩,⟨Z3158,(R Z6887 u70 70),Z3158,Z3158⟩⟩,⟨⟨Z927,Z4202,Z927,Z927⟩,⟨Z1643,(R (R Z4827 u8 8) u72 72),Z1643,Z1643⟩,⟨(R u116 Z2580 116),Z6282,(R u116 Z2580 116),(R u116 Z2580 116)⟩,⟨Z3352,(R (R Z7036 u70 70) u128 128),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z141,Z3665,Z7390,Z141⟩,⟨(R u21 Z1164 21),Z4410,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u101 Z1901 101),Z5217,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2802,Z6572,Z2802,Z2802⟩⟩,⟨⟨(R u91 Z555 91),Z3866,(R Z7685 u24 24),(R u91 Z555 91)⟩,⟨(R u91 Z1387 91),Z4552,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2251 108),Z5812,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u57 Z2949 57),Z6777,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z766,Z4080,Z766,Z766⟩,⟨Z1530,Z4710,Z1530,Z1530⟩,⟨Z2414,(R Z6062 u70 70),Z2414,Z2414⟩,⟨Z3219,(R Z6927 u70 70),Z3219,Z3219⟩⟩,⟨⟨(R u91 Z980 91),Z4254,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1734 u38 38),(R (R Z4856 u8 8) u72 72),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u116 Z2630 116),Z6372,(R u116 Z2630 116),(R u116 Z2630 116)⟩,⟨Z3415,(R Z7116 u24 24),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3510,Z7149,(R u65 Z22 65)⟩,⟨Z1032,Z4304,Z1032,Z1032⟩,⟨Z1815,(R (R Z4899 u8 8) u72 72),Z1815,Z1815⟩,⟨(R u116 Z2691 116),(R Z6484 u24 24),(R u116 Z2691 116),(R u116 Z2691 116)⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3745,Z7526,(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1232,Z4462,Z1232,Z1232⟩,⟨Z2028,Z5462,Z2028,Z2028⟩,⟨Z2841,Z6624,Z2841,Z2841⟩⟩,⟨⟨(R Z640 u5 5),(R (R Z3992 u8 8) u72 72),(R Z7726 u128 128),(R Z640 u5 5)⟩,⟨(R u91 Z1425 91),Z4602,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2271 108),(R Z5951 u128 128),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6830,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z830,Z4131,Z830,Z830⟩,⟨Z1552,(R (R Z4758 u8 8) u72 72),Z1552,Z1552⟩,⟨(R u108 (R u80 Z2479 80) 108),(R Z6094 u70 70),(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,⟨Z3273,(R (R (R Z6981 u24 24) u70 70) u128 128),Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3575,(R Z7334 u24 24),(R u1 Z38 1)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4342,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u116 (R u108 Z1852 108) 116),Z5115,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z6513,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z3789,Z7564,(R u10 (R u1 Z415 1) 10)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4502,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2086,Z5506,Z2086,Z2086⟩,⟨Z2888,(R (R Z6719 u24 24) u70 70),Z2888,Z2888⟩⟩,⟨⟨(R u46 Z681 46),(R (R Z4018 u8 8) u72 72),Z7766,(R u46 Z681 46)⟩,⟨(R Z1495 u85 85),Z4646,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R Z2325 u110 110),Z5998,(R Z2325 u110 110),(R Z2325 u110 110)⟩,⟨(R u57 Z3118 57),(R Z6855 u128 128),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z905,Z4174,Z905,Z905⟩,⟨(R u91 Z1591 91),(R (R Z4806 u8 8) u72 72),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2560,Z6140,Z2560,Z2560⟩,⟨Z3321,(R Z7006 u70 70),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3633,Z7360,(R u1 Z100 1)⟩,⟨Z1136,Z4372,Z1136,Z1136⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39),Z5176,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39)⟩,⟨(R Z2777 u38 38),Z6552,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u10 Z484 10),Z3835,(R Z7652 u24 24),(R u10 Z484 10)⟩,⟨(R Z1357 u74 74),Z4530,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R Z2193 u44 44),Z5735,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2934 121),Z6743,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u80 Z752 80),(R (R Z4046 u8 8) u72 72),Z7815,(R u80 Z752 80)⟩,⟨Z1513,Z4678,Z1513,Z1513⟩,⟨Z2383,(R Z6040 u70 70),Z2383,Z2383⟩,⟨(R u46 Z3174 46),(R Z6892 u70 70),(R u46 Z3174 46),(R u46 Z3174 46)⟩⟩,⟨⟨Z932,Z4220,Z932,Z932⟩,⟨(R Z1654 u128 128),(R (R Z4832 u8 8) u72 72),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2584,(R Z6353 u24 24),Z2584,Z2584⟩,⟨Z3373,Z7084,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3689,(R Z7502 u24 24),(R Z162 u8 8)⟩,⟨Z1180,Z4419,Z1180,Z1180⟩,⟨(R u101 Z1932 101),Z5402,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨Z2806,Z6590,Z2806,Z2806⟩⟩,⟨⟨(R u10 Z567 10),Z3881,Z7689,(R u10 Z567 10)⟩,⟨(R u91 Z1391 91),Z4562,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2255 108),Z5842,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u57 Z2954 57),Z6796,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u80 Z804 80),Z4088,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1535,Z4718,Z1535,Z1535⟩,⟨Z2424,(R Z6066 u70 70),Z2424,Z2424⟩,⟨Z3251,(R (R Z6947 u24 24) u70 70),Z3251,Z3251⟩⟩,⟨⟨Z1003,Z4262,Z1003,Z1003⟩,⟨Z1758,(R (R Z4861 u8 8) u72 72),Z1758,Z1758⟩,⟨(R u116 Z2674 116),Z6394,(R u116 Z2674 116),(R u116 Z2674 116)⟩,⟨Z3436,Z7120,Z3436,Z3436⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3445,Z7129,(R u1 Z7 1)⟩,⟨Z1018,Z4276,Z1018,Z1018⟩,⟨Z1763,(R (R Z4866 u8 8) u72 72),Z1763,Z1763⟩,⟨(R u116 Z2679 116),(R Z6454 u24 24),(R u116 Z2679 116),(R u116 Z2679 116)⟩⟩,⟨⟨Z175,Z3696,(R Z7510 u24 24),Z175⟩,⟨Z1193,Z4432,Z1193,Z1193⟩,⟨(R u101 Z1986 101),Z5431,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2813,(R Z6597 u128 128),Z2813,Z2813⟩⟩,⟨⟨(R u80 Z608 80),(R (R Z3974 u8 8) u72 72),Z7697,(R u80 Z608 80)⟩,⟨(R u27 Z1398 27),Z4578,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2260 108),Z5852,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 Z2976 121),Z6804,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u80 Z813 80),Z4102,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1540,Z4726,Z1540,Z1540⟩,⟨Z2432,(R Z6071 u70 70),Z2432,Z2432⟩,⟨(R Z3260 u128 128),(R Z6954 u70 70),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3521,(R Z7166 u128 128),(R u65 Z27 65)⟩,⟨(R u21 Z1043 21),Z4316,(R u21 Z1043 21),(R u21 Z1043 21)⟩,⟨Z1825,Z4922,Z1825,Z1825⟩,⟨(R u116 Z2696 116),(R (R Z6490 u24 24) u128 128),(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z3752,Z7534,(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨Z1242,Z4470,Z1242,Z1242⟩,⟨(R (R Z2037 u8 8) u38 38),Z5470,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨Z2855,Z6701,Z2855,Z2855⟩⟩,⟨⟨Z665,(R (R Z3999 u8 8) u72 72),Z7736,Z665⟩,⟨Z1446,Z4612,Z1446,Z1446⟩,⟨Z2276,Z5966,Z2276,Z2276⟩,⟨Z3052,(R Z6838 u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u65 Z859 65),Z4146,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1564 27),(R (R Z4765 u8 8) u72 72),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u121 Z2516 121),(R (R Z6099 u70 70) u128 128),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3278,(R Z6989 u70 70),Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3593,Z7343,(R u10 (R u1 Z43 1) 10)⟩,⟨(R u21 Z1101 21),Z4352,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1857,Z5128,Z1857,Z1857⟩,⟨(R u101 Z2740 101),Z6524,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u10 Z462 10),Z3814,(R Z7635 u24 24),(R u10 Z462 10)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4512,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2117,Z5587,Z2117,Z2117⟩,⟨(R u116 Z2897 116),(R Z6726 u70 70),(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨(R u80 Z700 80),(R (R Z4026 u8 8) u72 72),Z7774,(R u80 Z700 80)⟩,⟨Z1502,Z4658,Z1502,Z1502⟩,⟨(R u46 Z2339 46),Z6020,(R u46 Z2339 46),(R u46 Z2339 46)⟩,⟨(R u121 Z3138 121),Z6875,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z914,Z4184,Z914,Z914⟩,⟨Z1603,(R (R Z4811 u8 8) u72 72),Z1603,Z1603⟩,⟨(R u116 Z2570 116),Z6238,(R u116 Z2570 116),(R u116 Z2570 116)⟩,⟨Z3331,(R Z7014 u70 70),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3642,Z7368,(R u65 Z118 65)⟩,⟨(R (R Z1146 u70 70) u85 85),Z4388,(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨(R u101 Z1893 101),Z5190,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2791,Z6563,Z2791,Z2791⟩⟩,⟨⟨(R u27 Z520 27),Z3858,(R Z7662 u24 24),(R u27 Z520 27)⟩,⟨(R u91 Z1379 91),Z4540,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2200 108),Z5750,(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R u121 Z2942 121),(R Z6767 u24 24),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u80 Z758 80),Z4060,(R Z7848 u128 128),(R u80 Z758 80)⟩,⟨Z1520,Z4690,Z1520,Z1520⟩,⟨Z2395,(R (R Z6053 u24 24) u70 70),Z2395,Z2395⟩,⟨(R (R Z3205 u110 110) u128 128),(R (R Z6900 u70 70) u128 128),(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩,⟨⟨(R u27 Z941 27),Z4234,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z4842 u8 8) u72 72),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2594,Z6361,Z2594,Z2594⟩,⟨Z3382,(R Z7094 u128 128),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3463,(R Z7136 u128 128),(R u1 Z15 1)⟩,⟨(R u116 Z1025 116),Z4286,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R Z1786 u39 39),(R (R Z4885 u8 8) u72 72),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u116 Z2683 116),(R Z6461 u24 24),(R u116 Z2683 116),(R u116 Z2683 116)⟩⟩,⟨⟨(R Z190 u72 72),Z3718,Z7514,(R Z190 u72 72)⟩,⟨(R Z1197 u85 85),Z4446,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u101 Z1996 101),Z5441,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R Z2829 u39 39),Z6610,(R Z2829 u39 39),(R Z2829 u39 39)⟩⟩,⟨⟨Z621,(R (R Z3980 u8 8) u72 72),(R Z7704 u128 128),Z621⟩,⟨(R u27 Z1402 27),Z4586,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2264 108),Z5872,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z2980 121),(R Z6820 u24 24),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u80 Z822 80),Z4112,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨Z1544,(R (R Z4736 u8 8) u72 72),Z1544,Z1544⟩,⟨(R u46 Z2437 46),(R Z6083 u70 70),(R u46 Z2437 46),(R u46 Z2437 46)⟩,⟨Z3266,(R (R Z6971 u24 24) u70 70),Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3539,Z7309,(R u65 Z31 65)⟩,⟨(R u21 Z1051 21),Z4324,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨Z1845,Z5073,Z1845,Z1845⟩,⟨Z2700,Z6494,Z2700,Z2700⟩⟩,⟨⟨(R Z347 u72 72),Z3763,Z7541,(R Z347 u72 72)⟩,⟨(R Z1250 u72 72),Z4484,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R Z2061 u72 72),Z5492,(R Z2061 u72 72),(R Z2061 u72 72)⟩,⟨Z2859,(R Z6708 u128 128),Z2859,Z2859⟩⟩,⟨⟨Z670,(R (R Z4006 u8 8) u72 72),Z7743,Z670⟩,⟨(R u21 Z1461 21),Z4624,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u46 (R u37 Z2285 37) 46),Z5986,(R u46 (R u37 Z2285 37) 46),(R u46 (R u37 Z2285 37) 46)⟩,⟨(R u116 (R u108 Z3092 108) 116),Z6845,(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨Z885,Z4154,Z885,Z885⟩,⟨(R u27 Z1571 27),(R (R Z4784 u8 8) u72 72),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2537,(R Z6122 u24 24),Z2537,Z2537⟩,⟨Z3282,(R Z6993 u70 70),Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3602,Z7350,(R u65 Z65 65)⟩,⟨(R u21 Z1105 21),Z4358,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u116 (R u108 Z1861 108) 116),Z5145,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨Z2758,(R Z6532 u128 128),Z2758,Z2758⟩⟩,⟨⟨(R u10 Z471 10),Z3820,(R (R Z7642 u24 24) u128 128),(R u10 Z471 10)⟩,⟨Z1329,Z4518,Z1329,Z1329⟩,⟨(R u46 (R u10 Z2135 10) 46),Z5637,(R u46 (R u10 Z2135 10) 46),(R u46 (R u10 Z2135 10) 46)⟩,⟨(R Z2909 u128 128),Z6732,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨Z737,(R (R Z4034 u8 8) u72 72),(R Z7790 u128 128),Z737⟩,⟨Z1506,Z4664,Z1506,Z1506⟩,⟨(R u46 Z2348 46),(R Z6026 u128 128),(R u46 Z2348 46),(R u46 Z2348 46)⟩,⟨(R u121 Z3149 121),(R Z6882 u128 128),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z924,Z4192,Z924,Z924⟩,⟨(R (R Z1631 u16 16) u24 24),(R (R Z4822 u8 8) u72 72),(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,⟨Z2577,Z6258,Z2577,Z2577⟩,⟨Z3339,(R (R Z7030 u70 70) u128 128),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3660,Z7375,(R u65 Z129 65)⟩,⟨(R u21 Z1161 21),Z4406,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u101 Z1897 101),Z5209,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2799,(R Z6567 u128 128),Z2799,Z2799⟩⟩,⟨⟨(R u27 Z531 27),Z3862,(R Z7679 u24 24),(R u27 Z531 27)⟩,⟨(R u91 Z1383 91),Z4547,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2209,Z5773,Z2209,Z2209⟩,⟨Z2946,Z6771,Z2946,Z2946⟩⟩,⟨⟨Z763,Z4070,Z763,Z763⟩,⟨Z1527,Z4704,Z1527,Z1527⟩,⟨(R Z2406 u39 39),(R Z6058 u70 70),(R Z2406 u39 39),(R Z2406 u39 39)⟩,⟨(R Z3209 u110 110),(R Z6922 u70 70),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u91 Z973 91),Z4244,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z4849 u8 8) u72 72),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u116 Z2623 116),Z6366,(R u116 Z2623 116),(R u116 Z2623 116)⟩,⟨Z3388,(R Z7110 u24 24),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3496,Z7143,(R u65 Z19 65)⟩,⟨Z1029,Z4296,Z1029,Z1029⟩,⟨Z1812,(R (R Z4889 u8 8) u72 72),Z1812,Z1812⟩,⟨(R u116 Z2687 116),(R Z6474 u24 24),(R u116 Z2687 116),(R u116 Z2687 116)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3724,(R Z7521 u128 128),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1228,Z4456,Z1228,Z1228⟩,⟨(R u101 Z2000 101),Z5454,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2837,Z6621,Z2837,Z2837⟩⟩,⟨⟨Z631,(R (R Z3988 u8 8) u72 72),(R Z7711 u128 128),Z631⟩,⟨(R u91 Z1422 91),Z4596,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2268 108),(R Z5907 u24 24),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z6827 u24 24),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z4120,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨Z1548,(R (R Z4755 u8 8) u72 72),Z1548,Z1548⟩,⟨(R u108 Z2466 108),(R Z6091 u70 70),(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3270,(R (R Z6977 u24 24) u70 70),Z3270,Z3270⟩⟩⟩,⟨⟨⟨Z35,Z3570,Z7318,Z35⟩,⟨(R u21 Z1060 21),Z4332,(R u21 Z1060 21),(R u21 Z1060 21)⟩,⟨(R u108 Z1849 108),Z5091,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u37 Z2714 37),Z6502,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z352,Z3784,Z7558,Z352⟩,⟨Z1254,Z4496,Z1254,Z1254⟩,⟨(R u57 Z2067 57),Z5503,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2873,(R Z6713 u70 70),Z2873,Z2873⟩⟩,⟨⟨(R u46 (R u10 Z678 10) 46),(R (R Z4012 u8 8) u72 72),Z7760,(R u46 (R u10 Z678 10) 46)⟩,⟨Z1483,Z4638,Z1483,Z1483⟩,⟨(R u101 Z2317 101),Z5993,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z3106 57),Z6851,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z898,Z4164,Z898,Z898⟩,⟨(R u91 Z1585 91),(R (R Z4801 u8 8) u72 72),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2551,Z6137,Z2551,Z2551⟩,⟨Z3288,(R (R Z7000 u70 70) u128 128),Z3288,Z3288⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3616,Z7354,(R u1 Z89 1)⟩,⟨Z1115,Z4367,Z1115,Z1115⟩,⟨(R u37 Z1882 37),Z5156,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2771,Z6538,Z2771,Z2771⟩⟩,⟨⟨(R u10 Z480 10),Z3826,(R Z7649 u24 24),(R u10 Z480 10)⟩,⟨(R Z1354 u74 74),Z4526,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R (R Z2168 u74 74) u110 110),Z5723,(R (R Z2168 u74 74) u110 110),(R (R Z2168 u74 74) u110 110)⟩,⟨(R u121 Z2931 121),Z6738,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z744,(R (R Z4040 u8 8) u72 72),Z7809,Z744⟩,⟨Z1510,Z4671,Z1510,Z1510⟩,⟨(R u46 (R Z2354 u38 38) 46),(R Z6031 u70 70),(R u46 (R Z2354 u38 38) 46),(R u46 (R Z2354 u38 38) 46)⟩,⟨(R u46 Z3166 46),(R (R Z6889 u24 24) u70 70),(R u46 Z3166 46),(R u46 Z3166 46)⟩⟩,⟨⟨Z929,Z4210,Z929,Z929⟩,⟨(R u80 Z1644 80),(R (R Z4828 u8 8) u72 72),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u116 Z2581 116),Z6286,(R u116 Z2581 116),(R u116 Z2581 116)⟩,⟨Z3353,Z7058,Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z149,Z3666,Z7395,Z149⟩,⟨Z1167,Z4412,Z1167,Z1167⟩,⟨(R u101 Z1902 101),Z5221,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2803,Z6582,Z2803,Z2803⟩⟩,⟨⟨(R u91 Z557 91),Z3868,(R (R Z7686 u24 24) u128 128),(R u91 Z557 91)⟩,⟨(R u91 Z1388 91),Z4554,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2252 108),Z5813,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u57 Z2950 57),(R Z6778 u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z768,Z4082,Z768,Z768⟩,⟨Z1531,Z4712,Z1531,Z1531⟩,⟨Z2416,(R Z6063 u70 70),Z2416,Z2416⟩,⟨Z3221,(R Z6929 u70 70),Z3221,Z3221⟩⟩,⟨⟨Z985,Z4256,Z985,Z985⟩,⟨(R Z1735 u38 38),(R (R Z4857 u8 8) u72 72),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2632,Z6382,Z2632,Z2632⟩,⟨Z3417,(R (R Z7117 u24 24) u128 128),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3512,Z7150,(R u65 Z23 65)⟩,⟨(R u116 Z1033 116),Z4306,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨Z1817,(R (R Z4900 u8 8) u72 72),Z1817,Z1817⟩,⟨(R u116 Z2692 116),(R Z6485 u24 24),(R u116 Z2692 116),(R u116 Z2692 116)⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3746,Z7528,(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1234,Z4464,Z1234,Z1234⟩,⟨(R (R Z2032 u38 38) u39 39),Z5463,(R (R Z2032 u38 38) u39 39),(R (R Z2032 u38 38) u39 39)⟩,⟨Z2843,(R Z6626 u128 128),Z2843,Z2843⟩⟩,⟨⟨(R Z642 u5 5),(R (R Z3994 u8 8) u72 72),Z7730,(R Z642 u5 5)⟩,⟨(R u91 Z1426 91),Z4604,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2272 108),(R Z5954 u70 70),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6831,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u1 Z833 1),Z4132,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1553,(R (R Z4759 u8 8) u72 72),Z1553,Z1553⟩,⟨Z2488,(R Z6095 u70 70),Z2488,Z2488⟩,⟨Z3274,(R Z6982 u70 70),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3577,(R Z7335 u24 24),(R u1 Z39 1)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4343,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u108 Z1853 108),Z5116,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u101 Z2729 101),Z6514,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u65 Z443 65),Z3792,(R Z7565 u128 128),(R u65 Z443 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4504,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u121 Z2093 121),Z5507,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2889,(R Z6720 u70 70),Z2889,Z2889⟩⟩,⟨⟨(R u10 Z688 10),(R (R Z4020 u8 8) u72 72),(R Z7767 u128 128),(R u10 Z688 10)⟩,⟨(R Z1498 u85 85),Z4648,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u46 Z2330 46),Z6000,(R u46 Z2330 46),(R u46 Z2330 46)⟩,⟨(R u57 Z3124 57),Z6858,(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z906,Z4176,Z906,Z906⟩,⟨(R u91 Z1592 91),(R (R Z4807 u8 8) u72 72),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2562 u52 52),Z6150,(R Z2562 u52 52),(R Z2562 u52 52)⟩,⟨Z3322,(R Z7007 u70 70),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3635,(R Z7361 u128 128),(R u1 Z101 1)⟩,⟨Z1139,Z4376,Z1139,Z1139⟩,⟨(R u101 Z1889 101),Z5177,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R Z2778 u38 38),Z6558,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u10 Z485 10),Z3837,(R Z7655 u24 24),(R u10 Z485 10)⟩,⟨(R Z1358 u74 74),Z4532,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R Z2194 u44 44),Z5737,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2935 121),Z6745,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u80 Z753 80),(R (R Z4047 u8 8) u72 72),(R Z7816 u128 128),(R u80 Z753 80)⟩,⟨Z1514,Z4680,Z1514,Z1514⟩,⟨Z2385,(R Z6045 u70 70),Z2385,Z2385⟩,⟨(R u46 Z3175 46),(R Z6893 u70 70),(R u46 Z3175 46),(R u46 Z3175 46)⟩⟩,⟨⟨Z933,Z4222,Z933,Z933⟩,⟨Z1659,(R (R Z4834 u8 8) u72 72),Z1659,Z1659⟩,⟨Z2585,(R Z6354 u24 24),Z2585,Z2585⟩,⟨Z3375,Z7085,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3690,(R Z7503 u24 24),(R Z163 u8 8)⟩,⟨Z1181,Z4420,Z1181,Z1181⟩,⟨(R u101 Z1934 101),Z5418,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2807,Z6593,Z2807,Z2807⟩⟩,⟨⟨(R u10 Z579 10),Z3883,Z7692,(R u10 Z579 10)⟩,⟨(R u91 Z1393 91),Z4564,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2256 108),Z5847,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u57 Z2955 57),Z6797,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u80 Z806 80),Z4094,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1536,Z4719,Z1536,Z1536⟩,⟨Z2427,(R Z6067 u70 70),Z2427,Z2427⟩,⟨Z3252,(R Z6948 u70 70),Z3252,Z3252⟩⟩,⟨⟨(R (R Z1011 u24 24) u52 52),Z4264,(R (R Z1011 u24 24) u52 52),(R (R Z1011 u24 24) u52 52)⟩,⟨Z1759,(R (R Z4862 u8 8) u72 72),Z1759,Z1759⟩,⟨(R u116 Z2675 116),(R Z6398 u128 128),(R u116 Z2675 116),(R u116 Z2675 116)⟩,⟨Z3437,Z7123,Z3437,Z3437⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43250 ok43250)
