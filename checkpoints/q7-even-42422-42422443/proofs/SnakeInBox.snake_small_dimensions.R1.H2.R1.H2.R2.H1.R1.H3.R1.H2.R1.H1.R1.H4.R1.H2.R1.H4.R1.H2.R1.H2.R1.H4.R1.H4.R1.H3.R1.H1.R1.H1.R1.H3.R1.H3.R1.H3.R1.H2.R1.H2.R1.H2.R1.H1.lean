import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s41274 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522857) (lf 87965494116384) (lf 57349)) (node (lf 15637881001) (lf 1035951072684589152) (lf 15637881001) (lf 15637881001)) (node (lf 1925339) (lf 7084387486198430908456) (lf 1925339) (lf 1925339)) (node (lf 1639370194860933164) (lf 1044933531652653104) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 96767761850504) (lf 3342687) (lf 1044931877553176624) (lf 96767761850504)) (node (lf 132504104607913) (lf 1008905282241953844) (lf 132504104607913) (lf 132504104607913)) (node (lf 8120967193) (lf 8486511175887282241582) (lf 8120967193) (lf 8120967193)) (node (lf 2056419) (lf 108863664291910) (lf 2056419) (lf 2056419))) (node (node (lf 120409073901723) (lf 16107724944) (lf 140746078945348) (lf 120409073901723)) (node (lf 11585104751532957909018) (lf 8264979098121896673304) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 9371954918371161129118) (lf 1008923977697722454) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 70926889607277) (lf 693629113432489992) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 106113677910173) (lf 131954482970668) (lf 106113677910173) (lf 106113677910173)) (node (lf 96718788228420168508112928) (lf 7896071240443822080028) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 128108608413863) (lf 1062947927477813256) (lf 128108608413863) (lf 128108608413863)) (node (lf 141304358969537) (lf 9445777875628221857800) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 2617319431) (lf 3408183) (lf 891800692518862880) (lf 2617319431)) (node (lf 4094042157) (lf 139654084452478) (lf 4094042157) (lf 4094042157)) (node (lf 16040714439) (lf 1117002670025932840) (lf 16040714439) (lf 16040714439)) (node (lf 9298240007368015970476) (lf 16576544828) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 12147990681) (lf 3342701) (lf 9445795912016963928112) (lf 12147990681)) (node (lf 1466515) (lf 116561655496788) (lf 1466515) (lf 1466515)) (node (lf 1810525) (lf 9298167918430513791028) (lf 1810525) (lf 1810525)) (node (lf 7852564533) (lf 120954265763920) (lf 7852564533) (lf 7852564533))) (node (node (lf 51131384602653) (lf 878288799225069596) (lf 990900775847329862) (lf 51131384602653)) (node (lf 68723839311925) (lf 9150593950447406153752) (lf 68723839311925) (lf 68723839311925)) (node (lf 6510321697) (lf 1144052857240010876) (lf 6510321697) (lf 6510321697)) (node (lf 141304224653533) (lf 8560009900915381501960) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 123708011454609) (lf 1026927929504596020) (lf 123708011454609) (lf 123708011454609)) (node (lf 581699) (lf 8265105201110486532124) (lf 581699) (lf 581699)) (node (lf 132506789404901) (lf 84667764465690) (lf 132506789404901) (lf 132506789404901)) (node (lf 9482770506747171569856) (lf 792718202181648410) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 1188972293469052934) (lf 3547567) (lf 8707863089876363362336) (lf 1188972293469052934)) (node (lf 11879702695) (lf 963856091828633628) (lf 11879702695) (lf 11879702695)) (node (lf 14698569875) (lf 6862999537914772619308) (lf 14698569875) (lf 14698569875)) (node (lf 9372026984762366017742) (lf 130853897093180) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10268893319) (lf 3449251) (lf 120952453726268) (lf 10268893319)) (node (lf 1466519) (lf 131956428898400) (lf 1466519) (lf 1466519)) (node (lf 139103322218709) (lf 9150539925943575281722) (lf 139103322218709) (lf 139103322218709)) (node (lf 974935) (lf 135805658841168) (lf 974935) (lf 974935))) (node (node (lf 6375596059) (lf 109964250300446) (lf 9445795924111591833670) (lf 6375596059)) (node (lf 4362592287) (lf 8412471988117571960860) (lf 4362592287) (lf 4362592287)) (node (lf 140752589652128) (lf 1117024664285020260) (lf 140752589652128) (lf 140752589652128)) (node (lf 141304358985951) (lf 999873890375663624) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 125356406571176) (lf 954870336271843392) (lf 125356406571176) (lf 125356406571176)) (node (lf 118211393167559) (lf 7822176178857304195102) (lf 118211393167559) (lf 118211393167559)) (node (lf 136905372803273) (lf 891800691847618592) (lf 136905372803273) (lf 136905372803273)) (node (lf 3326217) (lf 999883785980379162) (lf 3326217) (lf 3326217)))) (node (node (node (lf 900812294652559497) (lf 3260747) (lf 96762392510512) (lf 900812294652559497)) (node (lf 1369129474381414440) (lf 1008898685172187176) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 118211661586583) (lf 1035937877001551916) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153054011731837160) (lf 135804450734148) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10805780617) (lf 107212585435160) (lf 1071984262045827132) (lf 10805780617)) (node (lf 3825541145) (lf 8264843990133075312664) (lf 3825541145) (lf 3825541145)) (node (lf 69825364451415) (lf 1144024269400817728) (lf 69825364451415) (lf 69825364451415)) (node (lf 8523849851) (lf 1062971569863491678) (lf 8523849851) (lf 8523849851))) (node (node (lf 1318945) (lf 963877533915988008) (lf 1153052355081388112) (lf 1318945)) (node (lf 17114325167) (lf 1080959578549895196) (lf 17114325167) (lf 17114325167)) (node (lf 15638241507) (lf 98415417982984) (lf 15638241507) (lf 15638241507)) (node (lf 70927023808609) (lf 8707754990291166740488) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 57727649128457) (lf 136352865214584) (lf 57727649128457) (lf 57727649128457)) (node (lf 127556839325832) (lf 8265105202209998159902) (lf 127556839325832) (lf 127556839325832)) (node (lf 13355992209000642732130) (lf 96761587064880) (lf 13355992209000642732130) (lf 13355992209000642732130)) (node (lf 3277083) (lf 8560280126788628873242) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 548871) (lf 3522863) (lf 1044923081459990560) (lf 548871)) (node (lf 128104984289417) (lf 1144037463741677664) (lf 128104984289417) (lf 128104984289417)) (node (lf 1695823) (lf 9297996775047603634216) (lf 1695823) (lf 1695823)) (node (lf 139104396091627) (lf 1071955129416925232) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 5570256915) (lf 3457381) (lf 8191345257408394657840) (lf 5570256915)) (node (lf 8855301943827497320616) (lf 109963646206010) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 6376087579) (lf 9150422829054728552500) (lf 6376087579) (lf 6376087579)) (node (lf 1859763) (lf 1112510067527876678) (lf 1859763) (lf 1859763))) (node (node (lf 981886983952629915) (lf 878287699444989976) (lf 1071977664975962180) (lf 981886983952629915)) (node (lf 35738222026805) (lf 8265006119719660945432) (lf 35738222026805) (lf 35738222026805)) (node (lf 6510338141) (lf 131956429357152) (lf 6510338141) (lf 6510338141)) (node (lf 70926889361469) (lf 8117261021547782684680) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 123705863954585) (lf 878307492130979886) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115288670369) (lf 1080969474154692636) (lf 106115288670369) (lf 106115288670369)) (node (lf 9076870068535266394278) (lf 1153019920025387016) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 141304224751857) (lf 6493974574551758274586) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 581639) (lf 3359035) (lf 9445624766435030515744) (lf 581639)) (node (lf 1351139265865973805) (lf 711652313672171544) (lf 1351139265865973805) (lf 1351139265865973805)) (node (lf 184724396580942) (lf 9150593959243499175976) (lf 184724396580942) (lf 184724396580942)) (node (lf 69826438291503) (lf 122052099407923) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 98966516727954) (lf 3309935) (lf 120952453627964) (lf 98966516727954)) (node (lf 1387172460663054386) (lf 126457260146790) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 53332555767837) (lf 1144046258828066868) (lf 53332555767837) (lf 53332555767837)) (node (lf 16712114389) (lf 122053777408080) (lf 16712114389) (lf 16712114389))) (node (node (lf 121506840682651) (lf 109964250284060) (lf 1071965570347958342) (lf 121506840682651)) (node (lf 33538661785629) (lf 7084261378811794538524) (lf 33538661785629) (lf 33538661785629)) (node (lf 8657838161) (lf 9150593983432754987092) (lf 8657838161) (lf 8657838161)) (node (lf 1153060609606975708) (lf 792708305771692040) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 8265006124671624773776) (lf 1135014320561684532) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1728707) (lf 9150593952646429409308) (lf 1728707) (lf 1728707)) (node (lf 136905372803303) (lf 999897533902471194) (lf 136905372803303) (lf 136905372803303)) (node (lf 3162371) (lf 84666959233050) (lf 3162371) (lf 3162371)))) (node (node (node (lf 110510650499207) (lf 3260741) (lf 8781695102167609573408) (lf 110510650499207)) (node (lf 131404458762415) (lf 1116978479159509020) (lf 131404458762415) (lf 131404458762415)) (node (lf 5704933445) (lf 9297969755648862617644) (lf 5704933445) (lf 5704933445)) (node (lf 9372026984762097385646) (lf 140746079264828) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10671546503) (lf 3219847) (lf 130849266335804) (lf 10671546503)) (node (lf 1368215) (lf 131956697333860) (lf 1368215) (lf 1368215)) (node (lf 139103053717661) (lf 9298167921729048674362) (lf 139103053717661) (lf 139103053717661)) (node (lf 2023639) (lf 140754065293392) (lf 2023639) (lf 2023639))) (node (node (lf 105014166282395) (lf 131951999082526) (lf 1062970465587003472) (lf 105014166282395)) (node (lf 8523341883) (lf 9297915703657241051164) (lf 8523341883) (lf 8523341883)) (node (lf 15772459235) (lf 1144052859924365436) (lf 15772459235) (lf 15772459235)) (node (lf 140204578824415) (lf 1152996279987961864) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 6912598055) (lf 1035935129564659776) (lf 6912598055) (lf 6912598055)) (node (lf 127007083520135) (lf 9371720695450234617886) (lf 127007083520135) (lf 127007083520135)) (node (lf 9150666052579048063176) (lf 135800424103968) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3260685) (lf 1153006175592677402) (lf 3260685) (lf 3260685)))) (node (node (node (lf 147337511141380) (lf 3244369) (lf 1062946276330995760) (lf 147337511141380)) (node (lf 97318524493969) (lf 864785696119324716) (lf 97318524493969) (lf 97318524493969)) (node (lf 1108003719927611542) (lf 1080987067414741036) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1153054011597586608) (lf 129749620391987) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 828750302635278472) (lf 107213659177000) (lf 108857020432452) (lf 828750302635278472)) (node (lf 12416622761) (lf 8264852997332330070040) (lf 12416622761) (lf 12416622761)) (node (lf 105784551419033653416149022) (lf 1080987068756918336) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 8255266875) (lf 1062977063395098728) (lf 8255266875) (lf 8255266875))) (node (node (lf 35736342749209) (lf 131954482937896) (lf 8707908158857985982556) (lf 35736342749209)) (node (lf 35738356162593) (lf 8264952078723155656732) (lf 35738356162593) (lf 35738356162593)) (node (lf 16443580645) (lf 135798813392904) (lf 16443580645) (lf 16443580645)) (node (lf 70926889590849) (lf 999873890375827464) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 10920940896786378440712) (lf 1008922877850550356) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 876623) (lf 9150611968144450551838) (lf 876623) (lf 876623)) (node (lf 1941739) (lf 891809487940640816) (lf 1941739) (lf 1941739)) (node (lf 3440927) (lf 8707908122574102265882) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1597575) (lf 3326257) (lf 891800691847757856) (lf 1597575)) (node (lf 15772115117) (lf 1135032463510175844) (lf 15772115117) (lf 15772115117)) (node (lf 663631) (lf 8265006128515753967656) (lf 663631) (lf 663631)) (node (lf 139104396091565) (lf 7986511932) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10403111059) (lf 3457383) (lf 9445723854422925869104) (lf 10403111059)) (node (lf 8855301943827363070096) (lf 1116994971833925690) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 16846135515) (lf 9150449850652492824628) (lf 16846135515) (lf 16846135515)) (node (lf 8389599349) (lf 1112516664597741638) (lf 8389599349) (lf 8389599349))) (node (node (lf 2214830107) (lf 109964250251288) (lf 1071978764487606340) (lf 2214830107)) (node (lf 33539064504365) (lf 7896161310237346398232) (lf 33539064504365) (lf 33539064504365)) (node (lf 6510338129) (lf 1035953272043389028) (lf 6510338129) (lf 6510338129)) (node (lf 114852675792889672658419772) (lf 8781343808202534502408) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 106113677893785) (lf 1035935128356700206) (lf 106113677893785) (lf 106113677893785)) (node (lf 869299194036617376) (lf 1026930676673052700) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1908841) (lf 1112485875318915098) (lf 1908841) (lf 1908841)) (node (lf 141304224686273) (lf 720660608143589402) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 13355901063) (lf 3522875) (lf 1062937480238071840) (lf 13355901063)) (node (lf 15906250925) (lf 711654512695427100) (lf 15906250925) (lf 15906250925)) (node (lf 22549364817) (lf 1117024660258488360) (lf 22549364817) (lf 22549364817)) (node (lf 13503584176538181550126) (lf 127555362160700) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 116560313417880) (lf 3391859) (lf 130849266237500) (lf 116560313417880)) (node (lf 93696104730989123072213014) (lf 139651399680126) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 12839366271999406669852) (lf 8486367067296275890234) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16980549813) (lf 127551335628880) (lf 16980549813) (lf 16980549813))) (node (node (lf 1302559) (lf 1008913529384468508) (lf 8781641079862801956934) (lf 1302559)) (node (lf 95507501207548606221221916) (lf 1080950782456741916) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 141302345490653) (lf 9150621011627589025888) (lf 141302345490653) (lf 141302345490653)) (node (lf 2089087) (lf 8191147077034557440008) (lf 2089087) (lf 2089087))) (node (node (lf 12148121769) (lf 954870335869190202) (lf 12148121769) (lf 12148121769)) (node (lf 1459221259480481796) (lf 9371972895929856196636) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 136904835915945) (lf 1071955127940530202) (lf 136904835915945) (lf 136904835915945)) (node (lf 3318163) (lf 999883785980313626) (lf 3318163) (lf 3318163)))) (node (node (node (lf 92919001391241) (lf 3211591) (lf 891809487940714544) (lf 92919001391241)) (node (lf 1450033) (lf 954849992085504030) (lf 1450033) (lf 1450033)) (node (lf 14832804051) (lf 9297996777246626889772) (lf 14832804051) (lf 14832804051)) (node (lf 132507192107185) (lf 108859637678148) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1253401) (lf 3539325) (lf 1062970465587003452) (lf 1253401)) (node (lf 1515577) (lf 139654084034686) (lf 1515577) (lf 1515577)) (node (lf 9298167940976811344028) (lf 9298276008120105762874) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 141303956283625) (lf 1112516666074136668) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 122606218076311) (lf 1144021518340046878) (lf 1062971565098647632) (lf 122606218076311)) (node (lf 12953575611) (lf 900814493943431196) (lf 12953575611) (lf 12953575611)) (node (lf 59930430971973) (lf 135802974158899) (lf 59930430971973) (lf 59930430971973)) (node (lf 9445881521099734106302) (lf 999873890375729160) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 11745419399) (lf 1135014321366990912) (lf 11745419399) (lf 11745419399)) (node (lf 8486430125394151096454) (lf 7084387480700872769566) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9150666052579047833768) (lf 1112511164489383968) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3211535) (lf 8781541976481743814682) (lf 3211535) (lf 3211535)))) (node (node (node (lf 148439304617990) (lf 3490139) (lf 8117459201921619902512) (lf 148439304617990)) (node (lf 132503030849681) (lf 1135001673762045996) (lf 132503030849681) (lf 132503030849681)) (node (lf 8120885333) (lf 9372062976718496792620) (lf 8120885333) (lf 8120885333)) (node (lf 2023669) (lf 130849266237491) (lf 2023669) (lf 2023669))) (node (node (lf 50031738724379) (lf 107214867136570) (lf 1062958370958917700) (lf 50031738724379)) (node (lf 12953526425) (lf 900812294651707416) (lf 12953526425) (lf 12953526425)) (node (lf 140202833862871) (lf 1117024661869101120) (lf 140202833862871) (lf 140202833862871)) (node (lf 16980598971) (lf 1153049059969204328) (lf 16980598971) (lf 16980598971))) (node (node (lf 53328528777241) (lf 1135014319756378152) (lf 9445804943405474496604) (lf 53328528777241)) (node (lf 70922862567457) (lf 900822190524940316) (lf 70922862567457) (lf 70922862567457)) (node (lf 57731273482311) (lf 98415418146824) (lf 57731273482311) (lf 57731273482311)) (node (lf 14167680482238421270592) (lf 1152996279988125704) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 11342766217) (lf 1135023667417153620) (lf 11342766217) (lf 11342766217)) (node (lf 1679555) (lf 8264925063722461151272) (lf 1679555) (lf 1679555)) (node (lf 1925347) (lf 98418102501424) (lf 1925347) (lf 1925347)) (node (lf 3244321) (lf 7305703374689027883040) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 4630585349) (lf 3473717) (lf 1044923081460056096) (lf 4630585349)) (node (lf 128655344124076) (lf 1135033563021803622) (lf 128655344124076) (lf 128655344124076)) (node (lf 7449862223) (lf 1008916278968844328) (lf 7449862223) (lf 7449862223)) (node (lf 130307497500845) (lf 135802974158908) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 14295441555) (lf 3178861) (lf 9445732861622180626480) (lf 14295441555)) (node (lf 417827) (lf 131954281414720) (lf 417827) (lf 417827)) (node (lf 14967070875) (lf 8265096207105371308084) (lf 14967070875) (lf 14967070875)) (node (lf 8389566565) (lf 1153030368271532102) (lf 8389566565) (lf 8389566565))) (node (node (lf 6241361947) (lf 1035935126880305176) (lf 1153049056546455620) (lf 6241361947)) (node (lf 68723570860077) (lf 9150548914451132366872) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332689952801) (lf 1117019164847833190) (lf 53332689952801) (lf 53332689952801)) (node (lf 141304224768221) (lf 720650711733633032) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 123708011454621) (lf 878304193998700596) (lf 123708011454621) (lf 123708011454621)) (node (lf 9445602264933327044768) (lf 1135017067730141212) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 66527500738601) (lf 135800021352474) (lf 66527500738601) (lf 66527500738601)) (node (lf 141303956119745) (lf 8707583863400931000346) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 22541666164741) (lf 3375425) (lf 8560280130087163756576) (lf 22541666164741)) (node (lf 7449485359) (lf 837755302262030364) (lf 7449485359) (lf 7449485359)) (node (lf 14430150867) (lf 900815594528817196) (lf 14430150867) (lf 14430150867)) (node (lf 140203907735759) (lf 129754385449020) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 2080563207) (lf 3252619) (lf 999907975236206652) (lf 2080563207)) (node (lf 1515671) (lf 1144030863249358932) (lf 1515671) (lf 1515671)) (node (lf 139103322218715) (lf 9371810782835944980538) (lf 139103322218715) (lf 139103322218715)) (node (lf 9298276040562678857908) (lf 129750358917200) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 2214846487) (lf 1135014318951071772) (lf 8781650087062056714310) (lf 2214846487)) (node (lf 95509714830349899516968988) (lf 6641584557038233780252) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 140752589668572) (lf 9298276029010826690656) (lf 140752589668572) (lf 140752589668572)) (node (lf 115457138711704186634747966) (lf 74771354583048) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 12081004712) (lf 1116999922454822970) (lf 12081004712) (lf 12081004712)) (node (lf 12027664488512300269574) (lf 1117024659453181980) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 132506789388457) (lf 135800423940128) (lf 132506789388457) (lf 132506789388457)) (node (lf 3383707) (lf 1153006175592611866) (lf 3383707) (lf 3383707)))) (node (node (node (lf 756688309946753158) (lf 3342663) (lf 1044931877553012784) (lf 756688309946753158)) (node (lf 35737416605737) (lf 1116979578671136798) (lf 35737416605737) (lf 35737416605737)) (node (lf 6376054855) (lf 9150449846254446313516) (lf 6376054855) (lf 6376054855)) (node (lf 141303419347177) (lf 7986610244) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10330428900450345598984) (lf 3441023) (lf 1062971565098647612) (lf 10330428900450345598984)) (node (lf 8120639541) (lf 6346382606463792283672) (lf 8120639541) (lf 8120639541)) (node (lf 1826911) (lf 1026930679088971840) (lf 1826911) (lf 1826911)) (node (lf 1153058410315284664) (lf 1071977669606621276) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 8191210140627843104918) (lf 878304193193394216) (lf 1071984262045827152) (lf 8191210140627843104918)) (node (lf 12819325103) (lf 1080958479038251036) (lf 12819325103) (lf 12819325103)) (node (lf 13134568226422340206660) (lf 806232303356608520) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 2105473) (lf 1152996279988027400) (lf 2105473) (lf 2105473))) (node (node (lf 1384489) (lf 123158725681248) (lf 1384489) (lf 1384489)) (node (lf 15570903238) (lf 9371810767442782191646) (lf 15570903238) (lf 15570903238)) (node (lf 7315742819) (lf 1153057305031344160) (lf 7315742819) (lf 7315742819)) (node (lf 3326223) (lf 1062934181703188506) (lf 3326223) (lf 3326223)))) (node (node (node (lf 96767761850504) (lf 3342685) (lf 8781541988576371720240) (lf 96767761850504)) (node (lf 106114751766673) (lf 131953073455150) (lf 106114751766673) (lf 106114751766673)) (node (lf 8120885273) (lf 9150422825756193669166) (lf 8120885273) (lf 8120885273)) (node (lf 2007219) (lf 140749501890628) (lf 2007219) (lf 2007219))) (node (node (lf 10404369013426366930962) (lf 117660831580246) (lf 122052099571780) (lf 10404369013426366930962)) (node (lf 16711622809) (lf 6862999526919656341528) (lf 16711622809) (lf 16711622809)) (node (lf 140202699579551) (lf 9372062987713613070400) (lf 140202699579551) (lf 140202699579551)) (node (lf 16846250171) (lf 1153052358504087662) (lf 16846250171) (lf 16846250171))) (node (node (lf 10625756950164884652056) (lf 878307491996762156) (lf 8781713156148537688168) (lf 10625756950164884652056)) (node (lf 96718788228421268288241712) (lf 1080966175619760156) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 131407277777123) (lf 990890333439754248) (lf 131407277777123) (lf 131407277777123)) (node (lf 141304359002337) (lf 8707863076682223829000) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 12416589993) (lf 1117010368419266646) (lf 12416589993) (lf 12416589993)) (node (lf 1794255) (lf 8486313014205142695976) (lf 1794255) (lf 1794255)) (node (lf 59930565189677) (lf 990890336124108848) (lf 59930565189677) (lf 59930565189677)) (node (lf 3375401) (lf 8560081971703559094304) (lf 3375401) (lf 3375401)))))) (node (node (node (node (node (lf 155653) (lf 3391789) (lf 87966299422752) (lf 155653)) (node (lf 15637749897) (lf 131956429316192) (lf 15637749897) (lf 15637749897)) (node (lf 1053962173398220994) (lf 7822257249148155150376) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 1639378441399517228) (lf 1112516663121346608) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 96767761850504) (lf 3514795) (lf 1062946276331094064) (lf 96767761850504)) (node (lf 132503030800529) (lf 131953476108340) (lf 132503030800529) (lf 132503030800529)) (node (lf 1794139) (lf 7084387492795500675124) (lf 1794139) (lf 1794139)) (node (lf 2056403) (lf 108859637760070) (lf 2056403) (lf 2056403))) (node (node (lf 120409073868947) (lf 136352529252472) (lf 999920069864292420) (lf 120409073868947)) (node (lf 12819325083) (lf 8486340027006813945880) (lf 12819325083) (lf 12819325083)) (node (lf 9371954918370892693662) (lf 131955758268502) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 68727732019293) (lf 693629113969360904) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 123705863954589) (lf 1116999921515298860) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115691323553) (lf 8265006121918684200988) (lf 106115691323553) (lf 106115691323553)) (node (lf 131407143526599) (lf 1112518859460280328) (lf 131407143526599) (lf 131407143526599)) (node (lf 141304358904033) (lf 8781713103371979554824) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 4764803079) (lf 3424567) (lf 8117459193125526880288) (lf 4764803079)) (node (lf 59927477755949) (lf 1135043458626453624) (lf 59927477755949) (lf 59927477755949)) (node (lf 16040845519) (lf 1144024267790204968) (lf 16040845519) (lf 16040845519)) (node (lf 9298226494919463764140) (lf 120952453562419) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14295474329) (lf 3162479) (lf 9445804919216218685488) (lf 14295474329)) (node (lf 1482805) (lf 117661167124566) (lf 1482805) (lf 1482805)) (node (lf 53332555816989) (lf 9150620987438333214772) (lf 53332555816989) (lf 53332555816989)) (node (lf 7852433461) (lf 135804450734160) (lf 7852433461) (lf 7852433461))) (node (node (lf 6241624093) (lf 878300893853155356) (lf 999907975236288582) (lf 6241624093)) (node (lf 35738221912093) (lf 9298194924635115274264) (lf 35738221912093) (lf 35738221912093)) (node (lf 70925010313297) (lf 8265105231896812109908) (lf 70925010313297) (lf 70925010313297)) (node (lf 139104664527069) (lf 8707583853505326350344) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 7084274890716363292816) (lf 1035935128759353396) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 680003) (lf 9371909845535072895004) (lf 680003) (lf 680003)) (node (lf 136904835916005) (lf 98416626106394) (lf 136904835916005) (lf 136904835916005)) (node (lf 9482770506746634698944) (lf 8117360110635189665818) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 1188972293469052932) (lf 3178821) (lf 8781650066171335786528) (lf 1188972293469052932)) (node (lf 12819243183) (lf 1008892088102420508) (lf 12819243183) (lf 12819243183)) (node (lf 8043744303020015894674) (lf 7084360466799689891884) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9372026984762366017710) (lf 135805658841148) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 14429659287) (lf 3473785) (lf 122052099571772) (lf 14429659287)) (node (lf 1564839) (lf 1117015862554853472) (lf 1564839) (lf 1564839)) (node (lf 123709890928797) (lf 8486511182484352008250) (lf 123709890928797) (lf 123709890928797)) (node (lf 2040055) (lf 140746078945331) (lf 2040055) (lf 2040055))) (node (node (lf 6375596055) (lf 963877533244899358) (lf 9445804931310846591046) (lf 6375596055)) (node (lf 8523358271) (lf 8486258964412544385052) (lf 8523358271) (lf 8523358271)) (node (lf 6913040483) (lf 1117024664419237990) (lf 6913040483) (lf 6913040483)) (node (lf 141304358887647) (lf 1044909887320457224) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1368103) (lf 963877535526600768) (lf 1368103) (lf 1368103)) (node (lf 127007486189767) (lf 9297915704756752678942) (lf 127007486189767) (lf 127007486189767)) (node (lf 136905372803241) (lf 87966299349024) (lf 136905372803241) (lf 136905372803241)) (node (lf 3178765) (lf 1044919782925172762) (lf 3178765) (lf 3178765)))) (node (node (node (lf 17985404932) (lf 3342667) (lf 990888681219326000) (lf 17985404932)) (node (lf 106114751783085) (lf 131952670801960) (lf 106114751783085) (lf 106114751783085)) (node (lf 122609976533143) (lf 1144024268058640428) (lf 122609976533143) (lf 122609976533143)) (node (lf 1085498367919587504) (lf 135804584968260) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 12416458905) (lf 85771571191836) (lf 1153049056546455612) (lf 12416458905)) (node (lf 8120639529) (lf 1080949682676662296) (lf 8120639529) (lf 8120639529)) (node (lf 69825364451359) (lf 8265096213702441074752) (lf 69825364451359) (lf 69825364451359)) (node (lf 8389615675) (lf 1112518865231642718) (lf 8389615675) (lf 8389615675))) (node (node (lf 18144022470681) (lf 1008913530189774888) (lf 8707863122861712195676) (lf 18144022470681)) (node (lf 17114325151) (lf 6862999529118679597084) (lf 17114325151) (lf 17114325151)) (node (lf 15906676963) (lf 74774777135112) (lf 15906676963) (lf 15906676963)) (node (lf 70927023808577) (lf 8781541966586139164680) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 57728185999369) (lf 138551888470140) (lf 57728185999369) (lf 57728185999369)) (node (lf 15570903176) (lf 8486511167091189219358) (lf 15570903176) (lf 15570903176)) (node (lf 16040960235) (lf 98418102403120) (lf 16040960235) (lf 16040960235)) (node (lf 3326235) (lf 8707854079378573721626) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 548883) (lf 3178801) (lf 1062937480237908000) (lf 548883)) (node (lf 128105521160329) (lf 1035953271707844708) (lf 128105521160329) (lf 128105521160329)) (node (lf 5436465223) (lf 9371783751342576058408) (lf 5436465223) (lf 5436465223)) (node (lf 139104396091621) (lf 1153019922709741616) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1237139) (lf 3539301) (lf 8560280138883256778800) (lf 1237139)) (node (lf 8855234388183685070992) (lf 954865385248292922) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 104576584825608357357961242) (lf 9297996781644673400884) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1728691) (lf 999907975236206643) (lf 1728691) (lf 1728691))) (node (node (lf 981886983818403986) (lf 878294296514854936) (lf 1153042459476590660) (lf 981886983818403986)) (node (lf 35738222026797) (lf 131954818351128) (lf 35738222026797) (lf 35738222026797)) (node (lf 53332690051153) (lf 1117015866312949856) (lf 53332690051153) (lf 53332690051153)) (node (lf 68727329366109) (lf 8191047997842755108872) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 106113677910161) (lf 109964250431534) (lf 106113677910161) (lf 106113677910161)) (node (lf 141300197695665) (lf 9371810766343270563868) (lf 141300197695665) (lf 141300197695665)) (node (lf 9076843046387410583718) (lf 1153057303420731400) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 141304224751841) (lf 720660606801412122) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 10134560903) (lf 3391803) (lf 990879885126402080) (lf 10134560903)) (node (lf 1450157) (lf 109961364504600) (lf 1450157) (lf 1450157)) (node (lf 22549241934) (lf 9298167911833444024360) (lf 22549241934) (lf 22549241934)) (node (lf 13503584176538450182222) (lf 122057803939900) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 116558702772370) (lf 3342703) (lf 122052099473468) (lf 116558702772370)) (node (lf 1515701) (lf 16107765904) (lf 1515701) (lf 1515701)) (node (lf 68725987057693) (lf 9298276004821570879540) (lf 68725987057693) (lf 68725987057693)) (node (lf 16712114357) (lf 135804584968272) (lf 16712114357) (lf 16712114357))) (node (node (lf 14832345243) (lf 954870333855924252) (lf 1153030364848586822) (lf 14832345243)) (node (lf 68723570810925) (lf 7895918118056491204636) (lf 68723570810925) (lf 68723570810925)) (node (lf 6510223393) (lf 1080987070233313366) (lf 6510223393) (lf 6510223393)) (node (lf 1153060609606910172) (lf 7305703361494888349704) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 8265006124671624741008) (lf 1144021519816441908) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1859779) (lf 9371954881531346681884) (lf 1859779) (lf 1859779)) (node (lf 132506789404873) (lf 1112516661644951578) (lf 132506789404873) (lf 132506789404873)) (node (lf 3195139) (lf 891797393312808986) (lf 3195139) (lf 3195139)))) (node (node (node (lf 92919001325703) (lf 3293509) (lf 9445795903220870905888) (lf 92919001325703)) (node (lf 16040452263) (lf 1134992877669023772) (lf 16040452263) (lf 16040452263)) (node (lf 6241820741) (lf 7084387488397454164012) (lf 6241820741) (lf 6241820741)) (node (lf 9372022478413690945710) (lf 140754065293372) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 14429708439) (lf 3375485) (lf 140746078945340) (lf 14429708439)) (node (lf 2023591) (lf 131956831551590) (lf 2023591) (lf 2023591)) (node (lf 139103053652125) (lf 9150620990736868098106) (lf 139103053652125) (lf 139103053652125)) (node (lf 2039929) (lf 999920069864292403) (lf 2039929) (lf 2039929))) (node (node (lf 122606352326811) (lf 131954482855966) (lf 1071977664975962192) (lf 122606352326811)) (node (lf 4228243487) (lf 6641602571436743295004) (lf 4228243487) (lf 4228243487)) (node (lf 1053968771944571074) (lf 135801497608240) (lf 1053968771944571074) (lf 1053968771944571074)) (node (lf 140204578824383) (lf 891787497708224520) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 11745435815) (lf 131954280783936) (lf 11745435815) (lf 11745435815)) (node (lf 127008023044231) (lf 7084360459103108497438) (lf 127008023044231) (lf 127008023044231)) (node (lf 9150666052579048063144) (lf 990879885126164512) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3293453) (lf 891797393983979546) (lf 3293453) (lf 3293453)))) (node (node (node (lf 5301854215) (lf 3260753) (lf 1071953475719954480) (lf 5301854215)) (node (lf 132503030849705) (lf 109962706681900) (lf 132503030849705) (lf 132503030849705)) (node (lf 1108007568553853078) (lf 9298167914032467279916) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 958563) (lf 129754385449028) (lf 958563) (lf 958563))) (node (node (lf 1269787) (lf 107213927612460) (lf 990900775847247940) (lf 1269787)) (node (lf 12416622745) (lf 9297870665461944008728) (lf 12416622745) (lf 12416622745)) (node (lf 105785658228184424664121374) (lf 9150593972437638709312) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 17114833147) (lf 1112518865902731368) (lf 17114833147) (lf 17114833147))) (node (node (lf 53328528793625) (lf 1116985074618228776) (lf 9445777921807710224476) (lf 53328528793625)) (node (lf 35738222010417) (lf 8486313007608072929308) (lf 35738222010417) (lf 35738222010417)) (node (lf 16443613413) (lf 891787497708085256) (lf 16443613413) (lf 16443613413)) (node (lf 70926889394241) (lf 1044909887320621064) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 89464347826477860678582280) (lf 1035944475614822484) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 876635) (lf 1144046257351671838) (lf 876635) (lf 876635)) (node (lf 16040943843) (lf 891811144321777712) (lf 16040943843) (lf 16040943843)) (node (lf 3490079) (lf 9445795899922336022554) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1597587) (lf 3375413) (lf 87966299488288) (lf 1597587)) (node (lf 15772115119) (lf 1144039662764933220) (lf 15772115119) (lf 15772115119)) (node (lf 6375989319) (lf 9150449844055423057960) (lf 6375989319) (lf 6375989319)) (node (lf 132507057627309) (lf 16576446524) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 14161207443) (lf 3539303) (lf 8560289146082511536176) (lf 14161207443)) (node (lf 1466419) (lf 1135009370343440442) (lf 1466419) (lf 1466419)) (node (lf 14832853147) (lf 9298023803242437673012) (lf 14832853147) (lf 14832853147)) (node (lf 8121131109) (lf 1062958375723958342) (lf 8121131109) (lf 8121131109))) (node (node (lf 33537319477275) (lf 954870333587488792) (lf 1153043558988234820) (lf 33537319477275)) (node (lf 33539064504349) (lf 8265096191712208519192) (lf 33539064504349) (lf 33539064504349)) (node (lf 8657838175) (lf 131956697792612) (lf 8657838175) (lf 8657838175)) (node (lf 114852675792889672658288700) (lf 9445426594857286320136) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 123705863938201) (lf 131954482987054) (lf 123705863938201) (lf 123705863938201)) (node (lf 1153027620231119024) (lf 1035937875927810076) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 66527500755045) (lf 84666422288410) (lf 66527500755045) (lf 66527500755045)) (node (lf 141304224555201) (lf 8117288053041151606810) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 13356032135) (lf 3277117) (lf 1071944679627030560) (lf 13356032135)) (node (lf 1433647) (lf 756690508969213980) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 9298275998224501112872) (lf 1728595) (lf 1728595)) (node (lf 140203907735787) (lf 127551335628860) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1237015) (lf 3473779) (lf 140746078847036) (lf 1237015)) (node (lf 1515699) (lf 1008922874427998292) (lf 1515699) (lf 1515699)) (node (lf 12839492374438441861148) (lf 1080969476167958586) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16443547861) (lf 135805256138832) (lf 16443547861) (lf 16443547861))) (node (node (lf 18144022454295) (lf 1035935127148740636) (lf 9445723866517553774662) (lf 18144022454295)) (node (lf 95509714830349899919687724) (lf 9150296715071022415900) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 123710025212065) (lf 1117024664016584800) (lf 123710025212065) (lf 123710025212065)) (node (lf 70927023825007) (lf 8707655911099364409352) (lf 70927023825007) (lf 70927023825007))) (node (node (lf 15369347241) (lf 1008913531397734458) (lf 15369347241) (lf 15369347241)) (node (lf 11953940565910645915652) (lf 1080990364875931676) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 128108608430249) (lf 806241101060374560) (lf 128108608430249) (lf 128108608430249)) (node (lf 3326211) (lf 1044919782925107226) (lf 3326211) (lf 3326211)))) (node (node (node (lf 110511187435657) (lf 3227975) (lf 96762392444976) (lf 110511187435657)) (node (lf 26941189365801) (lf 963857191340261406) (lf 26941189365801) (lf 26941189365801)) (node (lf 16443482325) (lf 900825490133614636) (lf 16443482325) (lf 16443482325)) (node (lf 141303419363561) (lf 135802974158916) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 2214797335) (lf 3359103) (lf 1071977664975962172) (lf 2214797335)) (node (lf 4362543157) (lf 1135043455203901560) (lf 4362543157) (lf 4362543157)) (node (lf 9298167940976811278492) (lf 954873085050912832) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 141303956185273) (lf 1062970465587003443) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 122608365592731) (lf 878296496611885096) (lf 1071978764487606352) (lf 122608365592731)) (node (lf 12953575599) (lf 7822194192156302082076) (lf 12953575599) (lf 12953575599)) (node (lf 64328745918533) (lf 693629112828510216) (lf 64328745918533) (lf 64328745918533)) (node (lf 9445881521099733975230) (lf 1044909887320522760) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 15503581351) (lf 1144021520621748288) (lf 15503581351) (lf 15503581351)) (node (lf 8486466154191170060422) (lf 8264979101420431556638) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9150666052578913616040) (lf 1112516662047604768) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3244303) (lf 990876586591518746) (lf 3244303) (lf 3244303)))) (node (node (node (lf 148439304618014) (lf 3178845) (lf 8191246178216592326704) (lf 148439304618014)) (node (lf 106114751766697) (lf 864786795630952494) (lf 106114751766697) (lf 106114751766697)) (node (lf 5839167513) (lf 9372080991117006307372) (lf 5839167513) (lf 5839167513)) (node (lf 2056437) (lf 130853897093188) (lf 2056437) (lf 2056437))) (node (node (lf 10404224882845128286226) (lf 107215269789760) (lf 1071965570347876420) (lf 10404224882845128286226)) (node (lf 16711688377) (lf 8264898033328603856920) (lf 16711688377) (lf 16711688377)) (node (lf 123710025162911) (lf 1135039060378615872) (lf 123710025162911) (lf 123710025162911)) (node (lf 17114816747) (lf 1153049056546578536) (lf 17114816747) (lf 17114816747))) (node (node (lf 53330676293661) (lf 1144021519011135528) (lf 8707908159957497610334) (lf 53330676293661)) (node (lf 70922862534689) (lf 8264979100320919928860) (lf 70922862534689) (lf 70922862534689)) (node (lf 61029942616135) (lf 74774777298952) (lf 61029942616135) (lf 61029942616135)) (node (lf 14167680481138641207360) (lf 8560280116893024223240) (lf 14167680481138641207360) (lf 14167680481138641207360))) (node (node (lf 15637749927) (lf 1008923977362178134) (lf 15637749927) (lf 15637749927)) (node (lf 1794253) (lf 6862999535715749363752) (lf 1794253) (lf 1794253)) (node (lf 2056427) (lf 96765009854512) (lf 2056427) (lf 2056427)) (node (lf 3277089) (lf 792721500716531744) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 565253) (lf 3506485) (lf 1062937480237973536) (lf 565253)) (node (lf 15704998060) (lf 1144040762276560998) (lf 15704998060) (lf 15704998060)) (node (lf 778319) (lf 1026930677478359080) (lf 778319) (lf 778319)) (node (lf 9298240007368016167116) (lf 5369200691) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 12147990675) (lf 3195245) (lf 8707908134668730171440) (lf 12147990675)) (node (lf 417811) (lf 1116998270368809024) (lf 417811) (lf 417811)) (node (lf 14698569883) (lf 8265105214304626065460) (lf 14698569883) (lf 14698569883)) (node (lf 8389566549) (lf 1153057307581481030) (lf 8389566549) (lf 8389566549))) (node (node (lf 51131384569883) (lf 131954482806808) (lf 1071986461069115460) (lf 51131384569883)) (node (lf 68723570860061) (lf 8412724187497681911832) (lf 68723570860061) (lf 68723570860061)) (node (lf 70925010329633) (lf 136355549610104) (lf 70925010329633) (lf 70925010329633)) (node (lf 139105067180253) (lf 7305631303900850290696) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 106113677861009) (lf 878307492533633076) (lf 106113677861009) (lf 106113677861009)) (node (lf 1153027619828400288) (lf 1144024266984898588) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1621361843598311524) (lf 891797393312735258) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 141303419248833) (lf 8781370839695903424538) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 9740061028098481635332) (lf 3408193) (lf 8707854082677108604960) (lf 9740061028098481635332)) (node (lf 7449468967) (lf 864776900026302492) (lf 7449468967) (lf 7449468967)) (node (lf 14698586323) (lf 9150368781461153497132) (lf 14698586323) (lf 14698586323)) (node (lf 140203907735727) (lf 129750358917180) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 5838725143) (lf 3375481) (lf 1044943972181000252) (lf 5838725143)) (node (lf 2023609) (lf 1008923973939626070) (lf 2023609) (lf 2023609)) (node (lf 139103053766869) (lf 131954818629690) (lf 139103053766869) (lf 139103053766869)) (node (lf 991351) (lf 135805524607056) (lf 991351) (lf 991351))) (node (node (lf 6375612447) (lf 1144000075715338268) (lf 9445732873716808532038) (lf 6375612447)) (node (lf 1564735) (lf 6862945485923151052828) (lf 1564735) (lf 1564735)) (node (lf 123709958095008) (lf 9372063005305799114848) (lf 123709958095008) (lf 123709958095008)) (node (lf 115457138711704186634616894) (lf 891787497708158984) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 15302230184) (lf 1135014320964337722) (lf 15302230184) (lf 15302230184)) (node (lf 12027736546106338197510) (lf 1135039057962696732) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 136904835899593) (lf 87965494042656) (lf 136904835899593) (lf 136904835899593)) (node (lf 3178761) (lf 891797393312874522) (lf 3178761) (lf 3178761)))) (node (node (node (lf 900803498022609030) (lf 3162443) (lf 1062946276330930224) (lf 900803498022609030)) (node (lf 1369121227842879528) (lf 1134993977180651550) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 52232641470535) (lf 9298023798844391161900) (lf 52232641470535) (lf 52232641470535)) (node (lf 132507057856689) (lf 16576544836) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10805780631) (lf 3473791) (lf 1071978764487606332) (lf 10805780631)) (node (lf 4362543145) (lf 6862891440528599253016) (lf 4362543145) (lf 4362543145)) (node (lf 69825498701911) (lf 131954818678848) (lf 69825498701911) (lf 69825498701911)) (node (lf 1121531563521933496) (lf 1153042459476590643) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 999903581619609754) (lf 864783491928686632) (lf 1153049056546455632) (lf 999903581619609754)) (node (lf 12819325087) (lf 9150359765465805717532) (lf 12819325087) (lf 12819325087)) (node (lf 13134604255219359170628) (lf 792708304630841352) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 70927023841401) (lf 891787498379329544) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 26940786663433) (lf 125357748936804) (lf 26940786663433) (lf 26940786663433)) (node (lf 13490503816) (lf 963880282023968798) (lf 13490503816) (lf 13490503816)) (node (lf 8255283307) (lf 96761050193968) (lf 8255283307) (lf 8255283307)) (node (lf 3490073) (lf 1071941381092147226) (lf 3490073) (lf 3490073)))) (node (node (node (lf 10738606216) (lf 3162463) (lf 9445624775231123537968) (lf 10738606216)) (node (lf 132504104607917) (lf 837768496401563700) (lf 132504104607917) (lf 132504104607917)) (node (lf 8120967253) (lf 1008916279371497518) (lf 8120967253) (lf 8120967253)) (node (lf 2056439) (lf 140746079264836) (lf 2056439) (lf 2056439))) (node (node (lf 10404369013426501148690) (lf 123158389719136) (lf 127550328799300) (lf 10404369013426501148690)) (node (lf 1531963) (lf 8264952076524132401176) (lf 1531963) (lf 1531963)) (node (lf 9371954918371161194702) (lf 9372081002112122585152) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 16846119099) (lf 1153057310265835630) (lf 16846119099) (lf 16846119099))) (node (node (lf 10625756967207516225564) (lf 109964250415148) (lf 9445804950002544263272) (lf 10625756967207516225564)) (node (lf 96718788228421268288241696) (lf 9150422815860589019164) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 128108608643271) (lf 1112510063367127048) (lf 128108608643271) (lf 128108608643271)) (node (lf 141304359002305) (lf 8781650052977196253192) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 11879653513) (lf 1135024766928781398) (lf 11879653513) (lf 11879653513)) (node (lf 1925327) (lf 9150395800859894513704) (lf 1925327) (lf 1925327)) (node (lf 68726792478765) (lf 1112510066051481648) (lf 68726792478765) (lf 68726792478765)) (node (lf 3408169) (lf 8707655924293503942688) (lf 3408169) (lf 3408169)))))) (node (node (node (node (node (lf 548869) (lf 3408175) (lf 990879885126238240) (lf 548869)) (node (lf 101716705222793) (lf 1117015865977405536) (lf 101716705222793) (lf 101716705222793)) (node (lf 15906611405) (lf 8264979106917989695528) (lf 15906611405) (lf 15906611405)) (node (lf 13429788191944845590572) (lf 1062947930162167856) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1204243) (lf 3375461) (lf 1071953475720052784) (lf 1204243)) (node (lf 132504104607889) (lf 1135006071808557108) (lf 132504104607889) (lf 132504104607889)) (node (lf 6376104027) (lf 8264979113515059462196) (lf 6376104027) (lf 6376104027)) (node (lf 2056371) (lf 135802974240838) (lf 2056371) (lf 2056371))) (node (node (lf 837756402579759250) (lf 138551552508028) (lf 1044956066809086020) (lf 837756402579759250)) (node (lf 16845856923) (lf 9150422813661565763608) (lf 16845856923) (lf 16845856923)) (node (lf 9371950412022486253726) (lf 1117010368754810966) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 70926889492573) (lf 7305604282303086018568) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 88521357598865) (lf 1135014320024813612) (lf 88521357598865) (lf 88521357598865)) (node (lf 141300197744817) (lf 8412580074508629049372) (lf 141300197744817) (lf 141300197744817)) (node (lf 131407143297191) (lf 1071931485487259656) (lf 131407143297191) (lf 131407143297191)) (node (lf 141304358904001) (lf 9445795890026731372552) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 188423) (lf 3473719) (lf 8707755003485306273824) (lf 188423)) (node (lf 7315267629) (lf 1144050657881211000) (lf 7315267629) (lf 7315267629)) (node (lf 130856783569094) (lf 8486511172588747358248) (lf 130856783569094) (lf 130856783569094)) (node (lf 9298240007367613317292) (lf 120958292295740) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 14295670937) (lf 3211631) (lf 108856349327420) (lf 14295670937)) (node (lf 11363716799950966136882) (lf 123158725263456) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 68725718605853) (lf 1117024661063794740) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980582645) (lf 122052099571763) (lf 16980582645) (lf 16980582645))) (node (node (lf 10478164998020239958042) (lf 878304192388087836) (lf 1044943972181082182) (lf 10478164998020239958042)) (node (lf 68723839311917) (lf 9372062965723380514840) (lf 68723839311917) (lf 68723839311917)) (node (lf 53332555735073) (lf 9150548947436481200212) (lf 53332555735073) (lf 53332555735073)) (node (lf 9445872513900345131228) (lf 8781370829800298774536) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 8264866511433774596240) (lf 131954483036212) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 811075) (lf 8486511165991677591580) (lf 811075) (lf 811075)) (node (lf 128108608659657) (lf 990890334647713818) (lf 128108608659657) (lf 128108608659657)) (node (lf 9482770504547611443392) (lf 8707655920994969059354) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 84122371432583) (lf 3195205) (lf 9445732852826087604256) (lf 84122371432583)) (node (lf 16040468655) (lf 1026906486611935260) (lf 16040468655) (lf 16040468655)) (node (lf 1744981) (lf 8264952087519248678956) (lf 1744981) (lf 1744981)) (node (lf 8855513644349823500462) (lf 140746078781491) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10671546515) (lf 3539321) (lf 127550328799292) (lf 10671546515)) (node (lf 1564823) (lf 1135030261064368224) (lf 1564823) (lf 1564823)) (node (lf 139103322218701) (lf 1080987068354265146) (lf 139103322218701) (lf 139103322218701)) (node (lf 2089207) (lf 140749501890640) (lf 2089207) (lf 2089207))) (node (node (lf 86441664369572614550798358) (lf 1008913529518686238) (lf 999920069864292432) (lf 86441664369572614550798358)) (node (lf 4228341807) (lf 1080956280014962716) (lf 4228341807) (lf 4228341807)) (node (lf 6778806307) (lf 1135043461646352504) (lf 6778806307) (lf 6778806307)) (node (lf 141304358887615) (lf 1062924286098374664) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 3154452519) (lf 1008913531800387648) (lf 3154452519) (lf 3154452519)) (node (lf 127008023060679) (lf 7895981169550786134046) (lf 127008023060679) (lf 127008023060679)) (node (lf 132506789159081) (lf 98417028759584) (lf 132506789159081) (lf 132506789159081)) (node (lf 3195149) (lf 1062934181703090202) (lf 3195149) (lf 3195149)))) (node (node (node (lf 17985536004) (lf 3178833) (lf 999895880608284720) (lf 17985536004)) (node (lf 97318524526737) (lf 810742500590780460) (lf 97318524526737) (lf 97318524526737)) (node (lf 1108007568553951430) (lf 8265105209906579554348) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1153054011731837104) (lf 127555362160708) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 12416393353) (lf 107212853870620) (lf 1071986461069115452) (lf 12416393353)) (node (lf 8120639513) (lf 9150287705672744402968) (lf 8120639513) (lf 8120639513)) (node (lf 69825364418591) (lf 8265105220901695832128) (lf 69825364418591) (lf 69825364418591)) (node (lf 8523833435) (lf 1153057309192093790) (lf 8523833435) (lf 8523833435))) (node (node (lf 35736342749213) (lf 1026927928699289640) (lf 8781650099156684619868) (lf 35736342749213)) (node (lf 1581121) (lf 7084360458003596869660) (lf 1581121) (lf 1581121)) (node (lf 134706081112293) (lf 135798813327368) (lf 134706081112293) (lf 134706081112293)) (node (lf 70927023611969) (lf 9445624753240890982408) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 10920724719606218145800) (lf 139651400097918) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 647235) (lf 1080987066475216926) (lf 647235) (lf 647235)) (node (lf 15906726115) (lf 96765009756208) (lf 15906726115) (lf 15906726115)) (node (lf 3490077) (lf 8781641055673546145818) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 9518817198302440767492) (lf 3211569) (lf 1071944679626866720) (lf 9518817198302440767492)) (node (lf 8560118009301034123400) (lf 131956697751652) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 6376005711) (lf 900825489865179176) (lf 6376005711) (lf 6376005711)) (node (lf 132507057823949) (lf 4563894323) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1269907) (lf 3359079) (lf 8707854091473201627184) (lf 1269907)) (node (lf 8855301943827497320592) (lf 1008908580776837178) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14967087323) (lf 8265006135112823734324) (lf 14967087323) (lf 14967087323)) (node (lf 9224480056518695862450) (lf 1112511167039520838) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 981886983952621714) (lf 878296495538143256) (lf 1044957166320730180) (lf 981886983952621714)) (node (lf 35738222026781) (lf 1117002668952191000) (lf 35738222026781) (lf 35738222026781)) (node (lf 70925010329693) (lf 1135030264822464608) (lf 70925010329693) (lf 70925010329693)) (node (lf 68726792364093) (lf 8559982879317617229832) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 123705863954577) (lf 1008913530592428078) (lf 123705863954577) (lf 123705863954577)) (node (lf 141300197695649) (lf 963880281889751068) (lf 141300197695649) (lf 141300197695649)) (node (lf 9076870068535266164902) (lf 792718200235491354) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 141304224751809) (lf 720660607338283034) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 11208302727) (lf 3440955) (lf 999887084515360800) (lf 11208302727)) (node (lf 15906250925) (lf 131951597060120) (lf 15906250925) (lf 15906250925)) (node (lf 184724396580942) (lf 1080989266169593896) (lf 184724396580942) (lf 184724396580942)) (node (lf 13503516619794991923246) (lf 135804584968252) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 116560313385106) (lf 3482023) (lf 127550328700988) (lf 116560313385106)) (node (lf 2007221) (lf 136352864796792) (lf 2007221) (lf 2007221)) (node (lf 68725718556701) (lf 8265006138411358617658) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980549861) (lf 127550328799283) (lf 16980549861) (lf 16980549861))) (node (node (lf 14832378013) (lf 963877533110681628) (lf 8560280150977884684358) (lf 14832378013)) (node (lf 68723570810909) (lf 8264852999531353325596) (lf 68723570810909) (lf 68723570810909)) (node (lf 8657838113) (lf 9150593984532266614870) (lf 8657838113) (lf 8657838113)) (node (lf 1139548161054703836) (lf 792708306576998408) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 8265006124671490523280) (lf 878307492936286266) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1459221260487139394) (lf 8486529180390187106332) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 132506789404841) (lf 1062947928685772826) (lf 132506789404841) (lf 132506789404841)) (node (lf 3227907) (lf 84667764539418) (lf 3227907) (lf 3227907)))) (node (node (node (lf 110511187370119) (lf 3342661) (lf 9445804910420125663264) (lf 110511187370119)) (node (lf 16040583343) (lf 864777999537930270) (lf 16040583343) (lf 16040583343)) (node (lf 7852499029) (lf 8264979109117012951084) (lf 7852499029) (lf 7852499029)) (node (lf 132507192107241) (lf 108856349327411) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14429642887) (lf 3391869) (lf 999920069864292412) (lf 14429642887)) (node (lf 2023575) (lf 136355549151352) (lf 2023575) (lf 2023575)) (node (lf 9298167940976811344076) (lf 1135039059975962682) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 8658034793) (lf 999920075568562268) (lf 8658034793) (lf 8658034793))) (node (node (lf 122606352326807) (lf 1116999920575774750) (lf 1153042459476590672) (lf 122606352326807)) (node (lf 8523341871) (lf 6862963500321660567580) (lf 8523341871) (lf 8523341871)) (node (lf 1876069) (lf 98418102820912) (lf 1876069) (lf 1876069)) (node (lf 140203773386943) (lf 74772159954952) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 11342766215) (lf 131954483134528) (lf 11342766215) (lf 11342766215)) (node (lf 8486466157489772093634) (lf 8486313008707584557086) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 8855486620552901755048) (lf 1112510064977739808) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3326221) (lf 8117459189826991996954) (lf 3326221) (lf 3326221)))) (node (node (node (lf 148437157003270) (lf 3293521) (lf 1153018270220582960) (lf 148437157003270)) (node (lf 106114751783057) (lf 1008900884195442732) (lf 106114751783057) (lf 106114751783057)) (node (lf 9076798001593970114710) (lf 9371954890327439704108) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1007715) (lf 129750358917188) (lf 1007715) (lf 1007715))) (node (node (lf 32437673631771) (lf 107214061830190) (lf 999907975236206660) (lf 32437673631771)) (node (lf 16711622837) (lf 6641584554839210524696) (lf 16711622837) (lf 16711622837)) (node (lf 140202833862875) (lf 9298167925027583557696) (lf 140202833862875) (lf 140202833862875)) (node (lf 16980599019) (lf 1071984262649856104) (lf 16980599019) (lf 16980599019))) (node (node (lf 53330676293663) (lf 1116999921246863400) (lf 8781713149551467921500) (lf 53330676293663)) (node (lf 35738221944865) (lf 9150395794262824747036) (lf 35738221944865) (lf 35738221944865)) (node (lf 1099008067021611234) (lf 891811141637423112) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 70926620958785) (lf 1062924286098538504) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 10920940896786848227336) (lf 131955624009812) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 1486246157188972610) (lf 9298275992726942973982) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 16846282987) (lf 1112497971423395888) (lf 16846282987) (lf 16846282987)) (node (lf 3178785) (lf 792721499374354464) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 13020315782) (lf 3391797) (lf 990879885126303776) (lf 13020315782)) (node (lf 12483674284) (lf 131956831969382) (lf 12483674284) (lf 12483674284)) (node (lf 7449731143) (lf 9298023796645367906344) (lf 7449731143) (lf 7449731143)) (node (lf 139104127590605) (lf 108856349261875) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 14161240211) (lf 3309929) (lf 8707863098672456384560) (lf 14161240211)) (node (lf 434227) (lf 109964048859200) (lf 434227) (lf 434227)) (node (lf 14967070931) (lf 9371810779537410097204) (lf 14967070931) (lf 14967070931)) (node (lf 8121131093) (lf 1071965570347876403) (lf 8121131093) (lf 8121131093))) (node (node (lf 51129505521691) (lf 963877532842246168) (lf 1062977062656868420) (lf 51129505521691)) (node (lf 68723570860085) (lf 9150539907251877609496) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510338081) (lf 1117018065336205412) (lf 6510338081) (lf 6510338081)) (node (lf 114852565098911132447113276) (lf 6493974564656153624584) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 106113677893777) (lf 1116999921649516590) (lf 106113677893777) (lf 106113677893777)) (node (lf 1153027620231119008) (lf 131954818383900) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 57731273498665) (lf 98416625942554) (lf 57731273498665) (lf 57731273498665)) (node (lf 141303956250849) (lf 8191075029336124031002) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 891803995751907463) (lf 3309885) (lf 1153009474127659040) (lf 891803995751907463)) (node (lf 3288719399) (lf 774704907478728732) (lf 3288719399) (lf 3288719399)) (node (lf 5839167571) (lf 9372062974519473537064) (lf 5839167571) (lf 5839167571)) (node (lf 140203907735783) (lf 135805256138812) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 2080579607) (lf 3506547) (lf 108857020432444) (lf 2080579607)) (node (lf 1564857) (lf 131955623592020) (lf 1564857) (lf 1564857)) (node (lf 12839492372788973043740) (lf 9150449853951027707962) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 16443547829) (lf 129749620490291) (lf 16443547829) (lf 16443547829))) (node (node (lf 2214846491) (lf 131954482839580) (lf 8560289158177139441734) (lf 2214846491)) (node (lf 95509714830349899919687708) (lf 9371657643955939688476) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 141302345490593) (lf 1135039062526099552) (lf 141302345490593) (lf 141302345490593)) (node (lf 70927023726687) (lf 8781442887394336833544) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 15369412777) (lf 1035935129162006586) (lf 15369412777) (lf 15369412777)) (node (lf 1630279) (lf 9150620974244193681436) (lf 1630279) (lf 1630279)) (node (lf 136905372803301) (lf 87964957171744) (lf 136905372803301) (lf 136905372803301)) (node (lf 3514795) (lf 1062934181703024666) (lf 3514795) (lf 3514795)))) (node (node (node (lf 110512261177481) (lf 3260743) (lf 990888681219260464) (lf 110512261177481)) (node (lf 35737416622125) (lf 1008893187614048286) (lf 35737416622125) (lf 35737416622125)) (node (lf 134155184283858) (lf 8265006130714777223212) (lf 134155184283858) (lf 134155184283858)) (node (lf 132507192074417) (lf 5369266227) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 2214797321) (lf 3383707) (lf 1153042459476590652) (lf 2214797321)) (node (lf 3825639465) (lf 1144050654458658936) (lf 3825639465) (lf 3825639465)) (node (lf 9298154428528259072156) (lf 963880284305670208) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 1153058410315284712) (lf 1062970470351863900) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 855771900802187414) (lf 878300894658461736) (lf 1153043558988234832) (lf 855771900802187414)) (node (lf 12953575583) (lf 7895981168451274506268) (lf 12953575583) (lf 12953575583)) (node (lf 107598678076773038304280644) (lf 806229004821676040) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 9445881518900173848766) (lf 1062924286098440200) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 15503515783) (lf 116561655914580) (lf 15503515783) (lf 15503515783)) (node (lf 8486466157489704943750) (lf 9150422816960100646942) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925227) (lf 1112518861070893088) (lf 1925227) (lf 1925227)) (node (lf 3260687) (lf 999883785980477466) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1216014783430770694) (lf 3195229) (lf 8560181059691454447664) (lf 1216014783430770694)) (node (lf 97318390276241) (lf 109962840899630) (lf 97318390276241) (lf 97318390276241)) (node (lf 8120967255) (lf 8486313017503677579310) (lf 8120967255) (lf 8120967255)) (node (lf 2007267) (lf 135805658841156) (lf 2007267) (lf 2007267))) (node (node (lf 10404368998033204142098) (lf 13423370384) (lf 1153030364848504900) (lf 10404368998033204142098)) (node (lf 12416524441) (lf 8264916047727113371672) (lf 12416524441) (lf 12416524441)) (node (lf 140202833862815) (lf 1144046259633373248) (lf 140202833862815) (lf 140202833862815)) (node (lf 17114816731) (lf 1153057309863182440) (lf 17114816731) (lf 17114816731))) (node (node (lf 53330676293657) (lf 878300894926897196) (lf 9445777922907221852254) (lf 53330676293657)) (node (lf 70922862469153) (lf 8412553052910864777244) (lf 70922862469153) (lf 70922862469153)) (node (lf 108203214782563847118798886) (lf 135798813491208) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 141304359002361) (lf 8707854069482969071624) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 97318121824393) (lf 1035945575126450262) (lf 97318121824393) (lf 97318121824393)) (node (lf 1925325) (lf 7084360464600666636328) (lf 1925325) (lf 1925325)) (node (lf 1941613) (lf 135801497845808) (lf 1941613) (lf 1941613)) (node (lf 3326241) (lf 8117360113933724549152) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 1105927) (lf 3522869) (lf 1071944679626932256) (lf 1105927)) (node (lf 15704998062) (lf 136355549569144) (lf 15704998062) (lf 15704998062)) (node (lf 909391) (lf 1035937876733116456) (lf 909391) (lf 909391)) (node (lf 9298240007368016167084) (lf 12013142076) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 14295474323) (lf 3244397) (lf 9445777897618454413360) (lf 14295474323)) (node (lf 1482931) (lf 1135012668878323776) (lf 1482931) (lf 1482931)) (node (lf 16846119067) (lf 1080987067951611956) (lf 16846119067) (lf 16846119067)) (node (lf 8389566517) (lf 120952453726259) (lf 8389566517) (lf 8389566517))) (node (node (lf 4093911069) (lf 1116999920173121560) (lf 1153051255569743940) (lf 4093911069)) (node (lf 35738221977645) (lf 8486511163792654336024) (lf 35738221977645) (lf 35738221977645)) (node (lf 6510321745) (lf 139654084493438) (lf 6510321745) (lf 6510321745)) (node (lf 141304224719085) (lf 720650712538939400) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 123705863905425) (lf 109964250480692) (lf 123705863905425) (lf 123705863905425)) (node (lf 1597507) (lf 8265096193911231774748) (lf 1597507) (lf 1597507)) (node (lf 13282196222757368004648) (lf 891811142845382682) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 9482770506747171700960) (lf 792718200839471130) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 1188963496369373188) (lf 3440961) (lf 8781641058972081029152) (lf 1188963496369373188)) (node (lf 7449600047) (lf 109961632940060) (lf 7449600047) (lf 7449600047)) (node (lf 14698602707) (lf 9297942734051098345516) (lf 14698602707) (lf 14698602707)) (node (lf 132507191861423) (lf 135805524607036) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 10268893331) (lf 3408249) (lf 1062958370958917692) (lf 10268893331)) (node (lf 1564851) (lf 131955757809750) (lf 1564851) (lf 1564851)) (node (lf 139103053766813) (lf 1144024268998164538) (lf 139103053766813) (lf 139103053766813)) (node (lf 1040503) (lf 130849266335795) (lf 1040503) (lf 1040503))) (node (node (lf 2080595991) (lf 1144021518205829148) (lf 8781695123058330501190) (lf 2080595991)) (node (lf 4362592315) (lf 7084306414808068325404) (lf 4362592315) (lf 4362592315)) (node (lf 1153045214564941984) (lf 9372081019704308629600) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 115457101795695841518534718) (lf 74772159889416) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 15302295720) (lf 1144021520219095098) (lf 15302295720) (lf 15302295720)) (node (lf 12027736550504384708614) (lf 1144046257217454108) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 136904835899561) (lf 87968916733984) (lf 136904835899561) (lf 136904835899561)) (node (lf 3211529) (lf 84667764604954) (lf 3211529) (lf 3211529)))) (node (node (node (lf 900812294115631238) (lf 3195211) (lf 1153018270220517424) (lf 900812294115631238)) (node (lf 1369129474381430828) (lf 1144001176435408926) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 122609976631495) (lf 9371810775139363586092) (lf 122609976631495) (lf 122609976631495)) (node (lf 141303419347121) (lf 120952453627955) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10268893321) (lf 3539327) (lf 1153043558988234812) (lf 10268893321)) (node (lf 4362543129) (lf 7084252369413516525592) (lf 4362543129) (lf 4362543129)) (node (lf 53332690001951) (lf 1117002671636545600) (lf 53332690001951) (lf 53332690001951)) (node (lf 1153058410315186360) (lf 1153057309057876060) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 999903581619609750) (lf 878307491728326696) (lf 1071986461069115472) (lf 999903581619609750)) (node (lf 17114325179) (lf 9297933718055750565916) (lf 17114325179) (lf 17114325179)) (node (lf 13134604257418583777348) (lf 806241099449761800) (lf 13134604257418583777348) (lf 13134604257418583777348)) (node (lf 70927023841377) (lf 8117459179931387346952) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 57727112241161) (lf 126457260564582) (lf 57727112241161) (lf 57727112241161)) (node (lf 127556839325832) (lf 131954818400286) (lf 127556839325832) (lf 127556839325832)) (node (lf 7449960547) (lf 98418102337584) (lf 7449960547) (lf 7449960547)) (node (lf 3162395) (lf 1153006175592775706) (lf 3162395) (lf 3162395)))) (node (node (node (lf 11812348040) (lf 3277151) (lf 990888681219424304) (lf 11812348040)) (node (lf 132503030833297) (lf 864790094165835828) (lf 132503030833297) (lf 132503030833297)) (node (lf 6510256153) (lf 131954818531374) (lf 6510256153) (lf 6510256153)) (node (lf 2023651) (lf 140754065293380) (lf 2023651) (lf 2023651))) (node (node (lf 102814874558611) (lf 125357412974692) (lf 129749620490308) (lf 102814874558611)) (node (lf 11585104751533025091634) (lf 8486313005409049673752) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 8265145767599913156766) (lf 1117009269243183188) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 9372081034554964132026) (lf 5903651732698609958920) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 10625756967207516225560) (lf 1008913530458210348) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 96718788228421268288176160) (lf 900825489059872796) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 131407277777095) (lf 999897532694511624) (lf 131407277777095) (lf 131407277777095)) (node (lf 141304358969585) (lf 8707908112678497615880) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 15637815465) (lf 1144031966183538774) (lf 15637815465) (lf 15637815465)) (node (lf 1794243) (lf 9297969753449839362088) (lf 1794243) (lf 1794243)) (node (lf 68726792429613) (lf 999897535378866224) (lf 68726792429613) (lf 68726792429613)) (node (lf 3424553) (lf 8781442900588476366880) (lf 3424553) (lf 3424553)))))) (node (node (node (node (node (lf 155655) (lf 3457327) (lf 999887084515196960) (lf 155655)) (node (lf 128105521225897) (lf 1135030264486920288) (lf 128105521225897) (lf 128105521225897)) (node (lf 15839494349) (lf 9150422822457658785832) (lf 15839494349) (lf 15839494349)) (node (lf 1639378441399468076) (lf 1112518862144634928) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 1812127763) (lf 3391845) (lf 1153018270220681264) (lf 1812127763)) (node (lf 7084346957107568115856) (lf 864793392700719162) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 6241869851) (lf 1080966177230372916) (lf 6241869851) (lf 6241869851)) (node (lf 1859795) (lf 990900775847247923) (lf 1859795) (lf 1859795))) (node (node (lf 981871590655615122) (lf 139651064135806) (lf 1062970465587003460) (lf 981871590655615122)) (node (lf 1126004372998078618) (lf 9297996766251510611992) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1843297) (lf 1144031966519083094) (lf 1843297) (lf 1843297)) (node (lf 70926889492541) (lf 693629114774667272) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 106113677910169) (lf 1144021519279570988) (lf 106113677910169) (lf 106113677910169)) (node (lf 141300197744801) (lf 8486367050803601473564) (lf 141300197744801) (lf 141300197744801)) (node (lf 9076870068535266394310) (lf 1071955126732570632) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 141304358772929) (lf 9445804897225986129928) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 319495) (lf 3522871) (lf 8781541979780278698016) (lf 319495)) (node (lf 7315365933) (lf 1144052856904466556) (lf 7315365933) (lf 7315365933)) (node (lf 184724396580942) (lf 1080987067146305576) (lf 184724396580942) (lf 184724396580942)) (node (lf 1957999) (lf 135804450734140) (lf 1957999) (lf 1957999))) (node (node (lf 14295670941) (lf 3285391) (lf 5369266236) (lf 14295670941)) (node (lf 11363716799950966136882) (lf 125357748519012) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 68725987057749) (lf 1135039059573309492) (lf 68725987057749) (lf 68725987057749)) (node (lf 16712114405) (lf 122057803939920) (lf 16712114405) (lf 16712114405))) (node (node (lf 10805813403) (lf 878307490923020316) (lf 1062958370958999622) (lf 10805813403)) (node (lf 68723839311901) (lf 9372080980121890029592) (lf 68723839311901) (lf 68723839311901)) (node (lf 70925010313249) (lf 1080987070099095636) (lf 70925010313249) (lf 70925010313249)) (node (lf 1153060609606975724) (lf 792708305234821128) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 8265006124671624773784) (lf 1116999922052169780) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1630403) (lf 1080987066340999196) (lf 1630403) (lf 1630403)) (node (lf 128108608659625) (lf 1112510064575086618) (lf 128108608659625) (lf 128108608659625)) (node (lf 9482761497348356702400) (lf 9445525683944693301274) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 92918464454791) (lf 3227973) (lf 8707908125872637149216) (lf 92918464454791)) (node (lf 131403519221927) (lf 131951865495580) (lf 131403519221927) (lf 131403519221927)) (node (lf 6241820755) (lf 9150395803058917769260) (lf 6241820755) (lf 6241820755)) (node (lf 9372026984762365821102) (lf 140749501890620) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 14429642899) (lf 3187075) (lf 129749620490300) (lf 14429642899)) (node (lf 2023615) (lf 1144037460319125600) (lf 2023615) (lf 2023615)) (node (lf 139103322218653) (lf 9150593969139103825978) (lf 139103322218653) (lf 139103322218653)) (node (lf 2023655) (lf 140746079264848) (lf 2023655) (lf 2023655))) (node (node (lf 88521357615255) (lf 1035935127282958366) (lf 1044956066809086032) (lf 88521357615255)) (node (lf 4228341791) (lf 9150341751067296202780) (lf 4228341791) (lf 4228341791)) (node (lf 15504023779) (lf 1144050660901109880) (lf 15504023779) (lf 15504023779)) (node (lf 141304358756543) (lf 1071931485487333384) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 6912548903) (lf 1026927930309902400) (lf 6912548903) (lf 6912548903)) (node (lf 118210990497927) (lf 8264916051025648255006) (lf 118210990497927) (lf 118210990497927)) (node (lf 136904835670185) (lf 87968916832288) (lf 136904835670185) (lf 136904835670185)) (node (lf 3244301) (lf 1071941381092048922) (lf 3244301) (lf 3244301)))) (node (node (node (lf 17985536028) (lf 3211601) (lf 1044931877553078320) (lf 17985536028)) (node (lf 106114751783081) (lf 837764098355052588) (lf 106114751783081) (lf 106114751783081)) (node (lf 1108007568553951382) (lf 9371909854331165917228) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1153054011731804336) (lf 135805256138820) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 101715631349897) (lf 107212988088350) (lf 1153051255569743932) (lf 101715631349897)) (node (lf 12953526453) (lf 6862900447727854010392) (lf 12953526453) (lf 12953526453)) (node (lf 105785658228184424664186958) (lf 9371909865326282195008) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 8523833403) (lf 1062977062656868403) (lf 8523833403) (lf 8523833403))) (node (node (lf 53328528793629) (lf 1035935127954047016) (lf 9445732885811436437596) (lf 53328528793629)) (node (lf 35738356260913) (lf 900818891990007836) (lf 35738356260913) (lf 35738356260913)) (node (lf 15906709733) (lf 98415418048520) (lf 15906709733) (lf 15906709733)) (node (lf 70926889590881) (lf 990866690986868744) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 10920940896786848227366) (lf 963886881576763476) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 745551) (lf 9150593953745941037086) (lf 745551) (lf 745551)) (node (lf 16846266603) (lf 135801497747504) (lf 16846266603) (lf 16846266603)) (node (lf 3522845) (lf 9445723842328297963546) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1204359) (lf 3309873) (lf 1153009474127495200) (lf 1204359)) (node (lf 12550791341) (lf 1117018065000661092) (lf 12550791341) (lf 12550791341)) (node (lf 7449747535) (lf 7822284270745919422504) (lf 7449747535) (lf 7449747535)) (node (lf 132507057823917) (lf 12013043772) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1728659) (lf 3408231) (lf 8781641067768174051376) (lf 1728659)) (node (lf 8855301943827497287824) (lf 131953878761530) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 14832853203) (lf 1080969475765305396) (lf 14832853203) (lf 14832853203)) (node (lf 2007157) (lf 1044943972181000243) (lf 2007157) (lf 2007157))) (node (node (lf 1286173) (lf 878307490654584856) (lf 1062971565098647620) (lf 1286173)) (node (lf 68723839311931) (lf 1144024266716463128) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332690051105) (lf 1144037464077221984) (lf 53332690051105) (lf 53332690051105)) (node (lf 114852675792889672658419804) (lf 8707556831907562078216) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 123708011454623) (lf 1026927929101942830) (lf 123708011454623) (lf 123708011454623)) (node (lf 141300197630113) (lf 1008916278163537948) (lf 141300197630113) (lf 141300197630113)) (node (lf 9076870067985174806694) (lf 806241100657721370) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 141304224686305) (lf 7305631313796454940698) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 13355786375) (lf 3506491) (lf 1044923081460154400) (lf 13355786375)) (node (lf 1941677) (lf 1116976280136253464) (lf 1941677) (lf 1941677)) (node (lf 184724396580942) (lf 1080990365681238056) (lf 184724396580942) (lf 184724396580942)) (node (lf 13503584176538449985582) (lf 127550328635443) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 116560313417874) (lf 3359091) (lf 129749620391996) (lf 116560313417874)) (node (lf 516153) (lf 138551888052348) (lf 516153) (lf 516153)) (node (lf 12839492374438441861204) (lf 8412580091001303466042) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16980549845) (lf 127555362160720) (lf 16980549845) (lf 16980549845))) (node (node (lf 120957017759898) (lf 1008892084880957468) (lf 8707854103567829532742) (lf 120957017759898)) (node (lf 68723570745373) (lf 8412426952121298173980) (lf 68723570745373) (lf 68723570745373)) (node (lf 70925010214945) (lf 9150621006130030886998) (lf 70925010214945) (lf 70925010214945)) (node (lf 1153060609204256988) (lf 8117360100739585015816) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 1306097771362959395) (lf 109964250529850) (lf 1306097771362959395) (lf 1306097771362959395)) (node (lf 1459212463387459588) (lf 9150611967044938924060) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 136904835915977) (lf 1071941381091909658) (lf 136904835915977) (lf 136904835915977)) (node (lf 3252619) (lf 990876586591354906) (lf 3252619) (lf 3252619)))) (node (node (node (lf 110512261111943) (lf 3162439) (lf 96761587138608) (lf 110512261111943)) (node (lf 1071961176731410598) (lf 109961767157790) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 7852433477) (lf 9150422824656682041388) (lf 7852433477) (lf 7852433477)) (node (lf 141303419363565) (lf 108863664209988) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 7895918115861830975622) (lf 3416479) (lf 1044956066809086012) (lf 7895918115861830975622)) (node (lf 9076653869361316282518) (lf 138554572406908) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 8265136760400524181660) (lf 1144046259230720058) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 113643749955258445950943288) (lf 1112511168515915868) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 122608365609119) (lf 1135014319085289502) (lf 1044957166320730192) (lf 122608365609119)) (node (lf 8523341855) (lf 7084324429206577840156) (lf 8523341855) (lf 8523341855)) (node (lf 59930162520133) (lf 16576380979) (lf 59930162520133) (lf 59930162520133)) (node (lf 9445881521099734106334) (lf 990866690986770440) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 15503532199) (lf 1116999922857476160) (lf 15503532199) (lf 15503532199)) (node (lf 7896134315035445444742) (lf 9150395795362336374814) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9150634525732254580904) (lf 999887084515123232) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3162383) (lf 8191246166121964421146) (lf 3162383) (lf 3162383)))) (node (node (node (lf 148439304486918) (lf 3342673) (lf 891809488611885104) (lf 148439304486918)) (node (lf 132504104607919) (lf 131952939237420) (lf 132504104607919) (lf 132504104607919)) (node (lf 6510272597) (lf 9298276000423524368428) (lf 6510272597) (lf 6510272597)) (node (lf 111830139851395718072385586) (lf 135805524607044) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 50029859676187) (lf 107214464483380) (lf 1044943972181000260) (lf 50029859676187)) (node (lf 12953526441) (lf 6862945483724127797272) (lf 12953526441) (lf 12953526441)) (node (lf 123710025195679) (lf 9371954901322555981888) (lf 123710025195679) (lf 123710025195679)) (node (lf 16980599003) (lf 1153049056546455603) (lf 16980599003) (lf 16980599003))) (node (node (lf 35736342732825) (lf 1134999473396146216) (lf 9445795936206219739228) (lf 35736342732825)) (node (lf 70922862567473) (lf 7084387479601361141788) (lf 70922862567473) (lf 70922862567473)) (node (lf 1892455) (lf 74772159815688) (lf 1892455) (lf 1892455)) (node (lf 14167680482238421467232) (lf 1071931485487497224) (lf 14167680482238421467232) (lf 14167680482238421467232))) (node (node (lf 11879653543) (lf 1117009268907638868) (lf 11879653543) (lf 11879653543)) (node (lf 1695949) (lf 900814494748737576) (lf 1695949) (lf 1695949)) (node (lf 1958123) (lf 96762392371248) (lf 1958123) (lf 1958123)) (node (lf 3211553) (lf 792721499911225376) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 73733) (lf 3424565) (lf 999887084515262496) (lf 73733)) (node (lf 15704899756) (lf 1117019164512288870) (lf 15704899756) (lf 15704899756)) (node (lf 647239) (lf 9371810772940340330536) (lf 647239) (lf 647239)) (node (lf 139104127590573) (lf 108863664209980) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 12147957907) (lf 3539307) (lf 8781650074967428808752) (lf 12147957907)) (node (lf 483379) (lf 1008911879311720512) (lf 483379) (lf 483379)) (node (lf 16846151899) (lf 1144024268595511348) (lf 16846151899) (lf 16846151899)) (node (lf 8121131061) (lf 1112519963132674118) (lf 8121131061) (lf 8121131061))) (node (node (lf 4093878299) (lf 1008913529116033048) (lf 1071984262045827140) (lf 4093878299)) (node (lf 33539064438813) (lf 8265105198911463276568) (lf 33539064438813) (lf 33539064438813)) (node (lf 70925010329681) (lf 131956832010342) (lf 70925010329681) (lf 70925010329681)) (node (lf 141304224768237) (lf 720650711196762120) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 123705863938193) (lf 1135014320159031342) (lf 123705863938193) (lf 123705863938193)) (node (lf 1153027620231053472) (lf 1117002669220626460) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 66527500754985) (lf 135800021286938) (lf 66527500754985) (lf 66527500754985)) (node (lf 141303956250817) (lf 8560009910810986151962) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 1122313) (lf 3350935) (lf 8191345248612301635616) (lf 1122313)) (node (lf 4228259887) (lf 810733704497758236) (lf 4228259887) (lf 4228259887)) (node (lf 6107603027) (lf 9372080988917983051816) (lf 6107603027) (lf 6107603027)) (node (lf 132507192058031) (lf 129749620326451) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 5838675991) (lf 3539315) (lf 990900775847247932) (lf 5838675991)) (node (lf 1515687) (lf 1135023663994601556) (lf 1515687) (lf 1515687)) (node (lf 12839492374438441811996) (lf 9298023806540972556346) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 16443416757) (lf 129754385449040) (lf 16443416757) (lf 16443416757))) (node (node (lf 52229017165851) (lf 1116999920441557020) (lf 8707863110767084290118) (lf 52229017165851)) (node (lf 95509714830349899919622172) (lf 6346436651858344083484) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 141302345474209) (lf 1144046261780856928) (lf 141302345474209) (lf 141302345474209)) (node (lf 115457138711704186634747998) (lf 9445525674049088651272) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 15369412781) (lf 131954483085370) (lf 15369412781) (lf 15369412781)) (node (lf 12027736550504854511682) (lf 9298194926834138529820) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 132506789388489) (lf 98417028595744) (lf 132506789388489) (lf 132506789388489)) (node (lf 3547567) (lf 1071941381091983386) (lf 3547567) (lf 3547567)))) (node (node (node (lf 110512261243017) (lf 3293511) (lf 999895880608219184) (lf 110512261243017)) (node (lf 35737416622121) (lf 131951999713310) (lf 35737416622121) (lf 35737416622121)) (node (lf 1761367) (lf 1080969475228434476) (lf 1761367) (lf 1761367)) (node (lf 141303419363505) (lf 12013142084) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 3825475609) (lf 3408255) (lf 1044957166320730172) (lf 3825475609)) (node (lf 3825639449) (lf 1144052853481914492) (lf 3825639449) (lf 3825639449)) (node (lf 9298167940976408625308) (lf 1008916280579457088) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 9445854497302812360888) (lf 1062970466325332060) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 999887088878043286) (lf 837761894164414504) (lf 1062977062656868432) (lf 999887088878043286)) (node (lf 17114341567) (lf 8486276978811053899804) (lf 17114341567) (lf 17114341567)) (node (lf 13134604257418583777378) (lf 1112473779482869768) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 9408965512754617893054) (lf 1071931485487398920) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1035923583082487942) (lf 117661167542358) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 128106595147913) (lf 9150449838557864919070) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449976939) (lf 1071955128343183392) (lf 7449976939) (lf 7449976939)) (node (lf 3293455) (lf 1044919782925271066) (lf 3293455) (lf 3293455)))) (node (node (node (lf 97317584773257) (lf 3277149) (lf 8707755012281399296048) (lf 97317584773257)) (node (lf 132503030833321) (lf 1008901983707070510) (lf 132503030833321) (lf 132503030833321)) (node (lf 6510272537) (lf 7084387489496965791790) (lf 6510272537) (lf 6510272537)) (node (lf 2007251) (lf 140746078847027) (lf 2007251) (lf 2007251))) (node (node (lf 10404369013426501156891) (lf 116561319952468) (lf 120952453726276) (lf 10404369013426501156891)) (node (lf 16711622825) (lf 8264925054926368129048) (lf 16711622825) (lf 16711622825)) (node (lf 140202699579599) (lf 9298276011418640646208) (lf 140202699579599) (lf 140202699579599)) (node (lf 17114816699) (lf 1071986465699643500) (lf 17114816699) (lf 17114816699))) (node (node (lf 10625612834976808796184) (lf 878304193461829676) (lf 8781713150650979549278) (lf 10625612834976808796184)) (node (lf 96716463925156082222497824) (lf 8486340029205837201436) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 108203214755541699262988326) (lf 990866690986631176) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 141304359002353) (lf 8781641045777941495816) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 128104447402121) (lf 131955758227542) (lf 128104447402121) (lf 128104447402121)) (node (lf 1695939) (lf 8264952085320225423400) (lf 1695939) (lf 1695939)) (node (lf 68726792478821) (lf 990888681219186736) (lf 68726792478821) (lf 68726792478821)) (node (lf 3457315) (lf 8191147090228696973344) (lf 3457315) (lf 3457315))))) (node (node (node (node (lf 73735) (lf 3359031) (lf 1153009474127560736) (lf 73735)) (node (lf 1417261) (lf 138554572824700) (lf 1417261) (lf 1417261)) (node (lf 14966972615) (lf 131954818482216) (lf 14966972615) (lf 14966972615)) (node (lf 8855504637150434525356) (lf 7986610236) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14295670931) (lf 3309933) (lf 8781713125362212110384) (lf 14295670931)) (node (lf 1532083) (lf 1144019868133081152) (lf 1532083) (lf 1532083)) (node (lf 9224371956933029675162) (lf 9150593965840568942644) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 7852564565) (lf 120958292295760) (lf 7852564565) (lf 7852564565))) (node (node (lf 6241394717) (lf 1135014318682636312) (lf 1153052355081388100) (lf 6241394717)) (node (lf 35738221977629) (lf 1080987066072563736) (lf 35738221977629) (lf 35738221977629)) (node (lf 8657838173) (lf 1144050658216755320) (lf 8657838173) (lf 8657838173)) (node (lf 141304224719069) (lf 8191075019440519381000) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 123708011454617) (lf 1008913530995081268) (lf 123708011454617) (lf 123708011454617)) (node (lf 565315) (lf 8412670146501176623132) (lf 565315) (lf 565315)) (node (lf 1621361843598311464) (lf 1112497969947000858) (lf 1621361843598311464) (lf 1621361843598311464)) (node (lf 9482770506747171700928) (lf 792718201376342042) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 1188972292462395396) (lf 3522881) (lf 9445723845626832846880) (lf 1188972292462395396)) (node (lf 11142328850567662002214) (lf 954848892573876252) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 14430134419) (lf 9371729710346070769708) (lf 14430134419) (lf 14430134419)) (node (lf 140203773452463) (lf 130849266171955) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10671562903) (lf 3424633) (lf 1071965570347876412) (lf 10671562903)) (node (lf 1466535) (lf 1144031962760986710) (lf 1466535) (lf 1466535)) (node (lf 123709890928845) (lf 8486457139288823463994) (lf 123709890928845) (lf 123709890928845)) (node (lf 974951) (lf 130853897093200) (lf 974951) (lf 974951))) (node (node (lf 52228882915351) (lf 878307491057238046) (lf 9445777909713082318918) (lf 52228882915351)) (node (lf 4362592303) (lf 900812294920142876) (lf 4362592303) (lf 4362592303)) (node (lf 140752589668512) (lf 1080990369707769956) (lf 140752589668512) (lf 140752589668512)) (node (lf 141304358985967) (lf 990866690986704904) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 15302295724) (lf 109964250579008) (lf 15302295724) (lf 15302295724)) (node (lf 98531217821735768159698950) (lf 9298275991627431346204) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 128108474212521) (lf 135800424005664) (lf 128108474212521) (lf 128108474212521)) (node (lf 3227913) (lf 990876586591420442) (lf 3227913) (lf 3227913)))) (node (node (node (lf 900812294652502150) (lf 3244363) (lf 891809487940780080) (lf 900812294652502150)) (node (lf 1369129474381430824) (lf 109962438246440) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 122609976631447) (lf 963880282963492908) (lf 122609976631447) (lf 122609976631447)) (node (lf 141303419314353) (lf 120954265763908) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 88520954929289) (lf 3309953) (lf 1062977062656868412) (lf 88520954929289)) (node (lf 8120705081) (lf 7895909108658213191704) (lf 8120705081) (lf 8120705081)) (node (lf 69825498701855) (lf 1135017070146060352) (lf 69825498701855) (lf 69825498701855)) (node (lf 2056315) (lf 1062971565098647603) (lf 2056315) (lf 2056315))) (node (node (lf 999903581552459926) (lf 109964250382376) (lf 1153051255569743952) (lf 999903581552459926)) (node (lf 12819226783) (lf 900815593455075356) (lf 12819226783) (lf 12819226783)) (node (lf 130307766132963) (lf 74770817638408) (lf 130307766132963) (lf 130307766132963)) (node (lf 70927023841345) (lf 8560181037701221892104) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 57728186064937) (lf 16107765955) (lf 57728186064937) (lf 57728186064937)) (node (lf 127556839325832) (lf 9150539910550412492830) (lf 127556839325832) (lf 127556839325832)) (node (lf 8255299691) (lf 135801497681968) (lf 8255299691) (lf 8255299691)) (node (lf 3195163) (lf 8191345245313766752282) (lf 3195163) (lf 3195163)))) (node (node (node (lf 11812470929) (lf 3318163) (lf 999895880608383024) (lf 11812470929)) (node (lf 106114751733905) (lf 109963243552820) (lf 106114751733905) (lf 106114751733905)) (node (lf 8120868889) (lf 1144024268192858158) (lf 8120868889) (lf 8120868889)) (node (lf 2023635) (lf 108857020432435) (lf 2023635) (lf 2023635))) (node (node (lf 102815008776339) (lf 126456924602470) (lf 130849266335812) (lf 102815008776339)) (node (lf 94905178124558541550665754) (lf 9297969744653746339864) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9371954918371161194654) (lf 1144030867007455316) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 2072701) (lf 6493947543058389352456) (lf 2072701) (lf 2072701))) (node (node (lf 10625756967207516209176) (lf 1035935128222482476) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 96718788228421268019740704) (lf 7822284264148849655836) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 131407277777063) (lf 1112516660436992008) (lf 131407277777063) (lf 131407277777063)) (node (lf 141304358969569) (lf 8781695088973470040072) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 12416524425) (lf 1026943873429831776) (lf 12416524425) (lf 12416524425)) (node (lf 1925315) (lf 9371756729744811786280) (lf 1925315) (lf 1925315)) (node (lf 1639378441399517284) (lf 1112511165563125808) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3457321) (lf 9445525687243228184608) (lf 3457321) (lf 3457321)))))))
set_option maxRecDepth 524288 in
private def p41274 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44ac874801b0a660fcc37f840907d201943e5887f113e471c892841d22524ac43a1865303161e8a98ac653025a291a407c80f08224c4e20d9122a60f0b9c1c8480f84424bb420483e90822449c8108707258a0db489587cb10fe227c407825d0466107489487430bde191c32990e9238e449220cd139225210648915139881e103489c52ed882242d420892ed260d4c4609684cea61f112c25a52b18a6a4ac2983c411260d4c363a68500a6171d0c32353098d4a1cb2983d1272572006c874530587561a32981c48d25bd4c0617d821ca5ff30241848bfca5fb226c30152fb85e20e4297cc50d09654bde1778392a5eb038402d4fcf822e3f3a979c23325e30d9412e52ef8a2a05ea976c223224d4bae24c810c9067229c41952e9906e1f32973c4450156034401e47f3914e1fca972c80d04b921d64648874a5c7219c970c52b08614b7e2f78402a5bb141c21852db891a140296bc48d0e864b5a96cc48d25af14c428052d58bde085a969c52f08614b463578726a59f023439752cd802e4ae2965c2fb259317bc10e52c78a5210c2962c11d00cd4b0e04692c18932041a95fc7cd106e21bc21852bd802e019295dd29f10d94ae61f492aca56f1b243628504a56b1b2436284faa567005c01f47e1914e1f82958c7430a014abe1fa83ef0ca615f432052ada5460192955c70d044e048c301919500cd4aa61c3838d059d4a9e1f892a585420052951d1950c05474600b81e123a14a863d3863b0f414a7e43f880e8a3f147c94f85110a3a459a94fc51f229a14248aa451f8a2614a428f9144a53b082c072805ea37f10148df529b838e45f294cc52508614a5e43f889e8a070bd407444ff8a060fe427f46398c7218cc2015295818e119a90ac6c506ba48523a9c6c50ea54a4e3788726a523023400a528f807a4a363e788c70f754a2e15c82b502bd4a2629984d290c7218c1f65287873e006c21483af250b495c433528380364a06032927f885249f63e6883710dd49ee17680a8a4f30d5c1c951df8d86477a93bc01f00ca49d63e3803f24e722e43df46dd8d860bcc2e086dca46b1b0c36e48d3a46a234a938c7d124df232444d51b18d8646c2936c2f9236149ae2e19260a4d30d5c3c2839885ff0a5c07682fea4cf0a5c17f526585720ad40aa52639072235646a88d2a4c31b0c17b86d6a4bf12240a080f4a4bb0b141cc525b832a0e5a92cd24b00c9495e4648844a4ab46643e15253873e493600d924d00c5477e2e391dea4a3032c927c43908d149361d7924b8f9a20dc426524990a622e43e9483f907e210446848179182205a414c8d5105116b62d69247839e162a922c83b06ed490e2af868ca4231b0c908524182824432908c2f7242148fe36185bd0dad48f636192108fd30a5c1a380ed0d760b9405a87e8a4770d541cc52398d860bdc35285c30dad48961b08644a3c71ab491251a585de0d5c1408392903b079c15891a50ff11fa60a282b123c61fa23dbc7b710390a9e14a82a6a46f1b14375874ea46b235445d47ff915a1ffa919d1a7054d48c641e88bf918222fa917c6ad0e5148b62db8668a4571bac39352298ffe22b446152278c1e06f2912c60b0e4d056e40a88bc82af055c162815aa44709f433452218f8a23243f7521f8d621ca290ec7b7107d486e2a3856c912322b444852198d861a9c90b82b70dad22be36186ab05da1b5a3dcc7b9115e19ba90bc5470b1520564678814a42b1bdc3a9481f8f72207c1585213907a1ff646087fc911b235444652118d4a1b5a907c685059d1f6e12382ce8f6b1ed43ed520d853e1b1437b868ca4170d14904c6e305fb0a5c17e52078dd61d42902c5e9042d1cbe24981068e571cbc339872a967b2cf45fa83131801480e16f82d917e9480636480c30872119a8ffc6c30d4e2c528fec6af0e5947ee1bf8b178562469441c439b8d862c5a1cbc39b056a0e5a8fccc1718221d846094d4599e235143af8d46a3ef052c8fac08d020d47ce359856ca3e31e1c1ab8752a3df0bd4106489585e2061c074438b87160e1416747b18f6222528f6c89d23d722e442351e985de08348f3c2c30725479617986dca3c7230441143d1874e0f428f0c6c323bf0bdc36e51d9a3b20b143aa51dd8ce61a0c22a4807915a201a8edc2f5018603a28ecc6c508ce1a0c3a74b19839e163258ac2f70db52c4e5898b15163211bc59051d785f21b7258bc2f90db52c4e5888b1708e22c4a588c47508f62c428eac1d30a8e16228e9c6a70da9474603291cf84b647363e288c91019472e1228644a3930e7c2a8801907611ebe03287c70f5e211c1d851c78aa218028e2c2e70729470e3e491c1914e21da8dfc5e9080546f607080a8a377125434651b9805246de11c8070a36b126420151b3804600fa8d8c6a50db146be1168a6aa35b0bc41cc51ab919e22c28d4c8c7109d469e1588813234b235440f51a3805201c28d0c20300b9463e1b186eb231d467e3e1919d918e1f3a8cdc0df059d466646387dca32f1f7c46487d0a32b227c43f87caa327129c34d8712a3230cf414b830b05f9463e36284f50ef21d4a8c6c6c7039e0b3a8c5c35d0dee0c1a8c4c2f1033603a28c3c6c50c7e46160e9858e9a87350c2ca8c30a307073c2c442a585a60a5418e82a4a303030c2334d2f8d7e1b046974c79867a0cfc63c517f80620f528bec5430ae9) (q (ReplayFast.packedGroup 6 0x1b0c36d46d78d861b5a36ac6c30da91d5636287548db31b0c36c458b8d8e162a8c2c6c72309163e363858e8b0f1b1c2c342a58d420a928c1c6c72305162636385888b1b1b1c2c643d3874e0f4a1e7c3a7079d152e1d5854aa3031b248c044658d921192236c6c908d9119e364846688d71b2423552398f1248e28ffc22f240934be2de91fe914f1aec697487d888a133a147c8a710f903be14790b520a64ee4077539f8456085a077d053051e42d49cf810f074e388470e80ef011a1cbc0a48147002a00cc9ddc2cf01c64dce15580a8a69b495c3de47cf845606ea3e2c1fd037504f603287c511924d32077cf3d002e007c829828f216a4e7c8638e1b1c3e3eb4853839f01de019499387c30f8a231c46487cf0f7a01c403792b3038a0d2c09e881c9a8f108420148478e6a351a3dfc49126e503be1cf8f3d002e007c10f93812192175c07788b90f7e211c95983b110bf07649c740ef8fa6217c03780ef07d94e7e096939f277301dc9dbc02f276b03849d9c1fb00b14ec6182868ca73f4e7c7d68f3d003e005c03187c3118e1f3c03793af82624b3a9cfcf3d003e005c03187c3118e1f3c03781310282430c2468533083e4e4627e84631e7a007c00b80630f86231c3e7806f026201c411987c511921ef47108e1d274a00f401f80d103b2069c1c18389050a0b3c5ca8033078a075a454c5512189213e1f783f9099d1f3643f88a8851f0a3c82990c70f9a14dc1c78077108b04b407081ac8f9b414c01483a11c36387c79e8017108a429a147d0a7218e1f34829939100ee429c00d810f00520e841478209275e210c463884f077211649cf853321854ebe1d793ad888a4e560709394a73f043c7108e1d08b2430c0708077273d4ea61c4939c851f01dc853801b218e00a41d090c50aa20ec442388b90f8e1f4c14753918036431c01483a120a6386c70f8f3d108b4ea486281fd275623243e28845272201929d5c02907421ef43e88851007a00fc0378071077202dc1a581c510394ea61d091c9264e210c10f88c7109e4e041dd857321914e9e378821aa74b1ef43e8803d00de4e8e068813103494e76015939c851f0194038821f046607ec14593810cc109261c18249051d4e862a6939383f606ea9c8c3b1043e4e3e2a681ba8f9b4e4c9c793910f994e7e0d281ad00b2053c0a68389273b00b41675397825a03845705395a72e02aa9c8d391085601dc43388c90f8a019c10f812d03f6291c9ca81baa737175c31747cda14e386c70f80290742006c92680630f9a1f0c3e28837118e232442688590f9e1ef41d883b90776468c037855103920d2c05d881d1e7a01dc22c846f218614cc0968a42903b4acc01e82e110394e66211848d0a6613f29cbc00f00b14e569c085b70cc14e3e9c79393a0a64e2c827538f80520e849c780772722429c79e801b00c649343e687c5106e232442c87bd077211cc01e5391a71a4e2c79c538f825a28f29c5c01b27154e3600b938a8f8320dc3e0538b80c64e263e6883710de10aa9c3c1290e5d4e161198216a707082403053818bde091410b537f8e1a12ca9bec02325654dee011933ca6f3080c0dd51ab856219bc8d58820a6ef0804167537587220b9c17880a8a6e7123c34647af80361eba20cc419082610548a95371913e1902105c20b059d4dbe08e81171f21209e1588841104d4c263d193090f491f7e46487dea6db17c410e536ba3ea3f629b4c20303794d9e9b38111023e3eba9b3d00502323e2a9b2c7bd26c723243e24e259c4a389c16753618752100a994c01726514d7e854870521654d7610e918b853e462a9adc9c513a61d844e7487790ee229c424535988fa12d2966c70725993f7e08b81231fbd4d5e37a8752a39b005c0f08065239a09829aacc3318561d8461b5353a39a09729a8c54d03794d3e178931301d14d363de803c860f0a7c1ad8306a697047409181171f254d2634085ed0b16192a9a3ca9f152e1d8454d5345853e0c1a234c6c908d14d0e346889f0756100a97ec8c90dfe4bf29a0c36d04b94cfe3e288c90f7a4cf606a803ca67717cc34643e5882e0f92961c11925863eb299cc23325914cde07081a4a66b0dbc19b46d38da61e92408c83710214cce0d481a526630bc41c9532f855606e2996c12322914cae09492cea65307848d948b1916219ba972c08d015d1fae44187ea9137226c46492e4a64f006c2a887aea64b148425853238a5a05ea1f2c3e5082242d2990c3e708964c7e21884b1263b21d4433531b9136232443353198f9a20dc4379298a5e71e8c9798646a57f006c021d2bf00c90106021800100814c5e06881aaa62b112c9295313858a0e4244ac0bf11294bb63e487f302fd471e1f4801b238e465403452518d924942944c3ab0be2100a3eec7dd118e1fb2927c48d25111fd641b87f49f9f1b24927489f8bda17ac34643e5a5da0f9420891270e1a4482407c36d02f50f96976880f113e4c5c98986ff07ca103489b8707227614dc98a84931f9e04b426b8445249a43b298ac6ff26294c5e37f848d0a664c5609684d2913f203c1f9889f2626088497686ff081a44dc87687070036019489d87cd106e213429b83e5075e111409684d0913f0fcc407822125da10241f48411224e43a4383801b22564c5c20e806522521f2c958887f0296227c7e591c7022e4c5489253178e0e) (ReplayFast.packedGroup 6 0x4f541c481a68df343242eb87cb0f861f1c94b92730df2180c38290cb071e06a40d3807701a24f0a37cd19d043e4cdc79e801f00e208cc10b84010df204649fd46f9843e4cdc79e801f233a01c41198215042e1be420083fb27c643242eb9391218612140a088211f5a24bc18184df0eae24ea11ed0c927b242d4087823d27724fe211ed0c9218e175c07790c10f961f0c94b93f50c02180c34c87050e06432c1c7823d00ee03840d5423da33a043c8608e1b1c3e3cf400f8071047a4fc4a02d199090e20841d2800b074603e433793fd90620bf29fac7c3233a431c86485d701de430410f93fd1e7a007c0388233042e08549fa9403a186121441093ff873e429a9fac40107f61404093918aa7b3431c2eb80ef21824fd49ff93d90742087c99b93f902324b0c7d690c3011a121441181070fa21004a00d38523454ffe9fa83a10bae1f0c4108483090e4fee8fa8faca7eb3874710810f27ea4fe403b80e103f64fea9fec0771c3a388410f81fb037202849fdc1ab00b24ea61c193a8a7f33cf49fbc01700c54fd61d085d70f864fce410848727e3049c7d653ef8a6e102470e8e21082e106c85a90c30afa12343a184fb255e190422e924f0e3e227a464c0e100b103be46480ef07d204b4863841b21864f2c24685330f961f1c94b91eb0c061bfc2688445214e4fb600d83aea7d717bc9f4c42127cf15f432253e5817e039c1af8241059d4f8e79e93e1803e01ba9efc07703464f769d48058a7b7089495e53d9a57a4cdc79e53d7843e4e029eac0db01c60b3a9e7c421079d4f362b085790a954cde03b9336a7873cf400b93bf803e00f297ec01f00e145f622b83b8915320fc38940ef91924f2c8be813101de232486387cb0f864a5c8ce919900de01cc0038029003e08cc11c90b51e7a43242f792c911524f0c96448a985f610840988fad231603ec32583eb0afa180445490a6a2fb23249e688c927964f3c29b92fd218603bc464812d218e1f0c9939199235243248be93bea7a73eb49e0c08d01554efe8618e2100e2468c039801d003e42d40a08f3d08423eb4397923f079e0f5c9e090a6a2fb43248618251025a388411985ef259245f490a8fad0e5e003c91f93bf08420f3c1ea86470b5619a29e7c8c9279a23249e593d3218e232407792fd21864f3c864812d1c421f2c94f93d500e2468c039825d003a42d40a0836508423eb40d481a70e5e48fc02983cea7ab1f0c8cc90c7119203bc97e90c3279e43240968233259247648bec2fb22fa1224037800701f54f4e86388c901de4bf486193cf219209440968e1d1c423cf403e92bd002e007c0d281a90f8e01c403780d106ca0bc49398233028200ec8e68fad03b24314964872f0606003c04882cf27a315fc0eb53cfa64e4f2a97ec8c925fa4f363e89363279701949e2c01b214d4bf609688c901de14cc24693c525fa01c400080650f964a7c12e836501c2069a97ec533091a431c09688c901de4bf486484230a0208cc96492cf23154bf624685330bae08e497e85010e624a5445288ab26c61f649e4c065278f000403852fd87de4c3492792fd0fa14f161288f3d00fa4af40d487cb0f860d9494f919d04ba4c3411c850121920d5c3a19332a78703fc46f53c1916a43129dfd0b5277b00a49c6c45907714d26101805ea64f1f0c8ce87cb0f9a4c862eb8239252a01c403984e300122082986c423083e432485a92d78472468a958c14124be4a6e003806ea52b175c11c862ea3b34b3c7d6517d826203ac0a0918b218614cc24684230a0108162be83d083eb07d410282cea27300a41dc4b11803e1f0c8ce807091bf00bc467c3a700292336447887f0e252326863821f044a414c0779381083a432240ec0171039231e33d93489183147499048b988164e3245bc40b085522d61cf93268fd3058c3f448b388464ac2458c423261922b635f929a91471b148ec489789022c42441c6bf22f915de35f85768aeb1afc2ba43af873e0eba1d9c39f07650eb61cf83ac87630e7c1d84301852e0c02367c6bb0d9d1cee35e873a8e6f1af439b473d8d7a1cf239cc6bd0e710efe1d083be876f0e841db43bd87420ef21ddc3a1077521062c98d1a85530a5415443b987420ee220cc419081644e241bc42325ad20c64208830901321044044801908220023f3c8410fcd1fde46087f68f6720dc3d947e3906e1f8a3ecc8370fb1208e4648822801b2324006448b9106122a3f2c8830fc906be45681ae911322b44444887919e22c243fc8cf119921ee46788869057233c4154803919e200a438c87f11bd20d643f88348f5b22e43d648539172214a410c8c710411ea646387a890c3231c451485d918e21ea337c8b70cdd216e45a866e904b22cc33745e1912e1782245c87109150fb643083ec904721741f6482190b60fb2158c82505611fde41182b08f57208415841af8fee06ba006c7ab00191ece3d9800c8f5b1eb400647a98f5200328d1c417234549b6361926c8dbb1e5c36e52478d8e491a2d6c6c70b5948fe21f9294a40f1b14903521985ee48fa2d1c5a32431485e3639216a34b1e148d251f18d8a47c2901c2e32405475e36191d6a3a71b0c8e951e58d86479258ac6c31629475636391d496331b1c58c43d5874e0f521e6c3a7079945fe1d3917e8e9f1b143a747578d8a1d5a3a8c6c50ea1110e1d484428db7))) (q (ReplayFast.packedGroup 6 0x196ca02c5670c3d500e11991fea7ff0d649a248559e7a2c449fc428f89d20a3c42a53f590a24d8c03153f3a3521eea9f8d1eb04794abe3a192aea7cb180444e91eb07614f7e101805889f71d0c27d53d98df60c1a9ebc2cf018b03140648014a797467403753c38fc21f5403753378afa0f328dac42323694c5e03887d7253e096a986c7a90f7600fa979c23300e147360178014a38f4d341d84e1fa73a016258bc01f236d252698a90a6925f046403348e380ee0e3c0d14863910e223a385cfad0e07049c8fa459d8d0611a21dfc243059d03de18193ba81df192c27f803b8ade115c1df400b81de4304863800b07ce107420d90c92186021c01d813102963eb408c80670f8646748cc80f701ea0bec003933900d900ee20e90c90836430c043803b00ce043c961403b87d21074864841b218600ec829808708121f2c94b929f0c061bfc38290cb0a6a22cc3a189cb08024bcc7d68653023243148e390a68077021c01d8603113a47ac85383a5803608f622583ae80771c141d285352195002e863800b010e00ec11e93ca874708cc9cf423d826203bc86087c3233a4664039806f0466007401490b525920e9c17d92911f5a046424380f68077431c005808700764f2a044c83111b9021e11293d720a500ee00580ef2182431c3e587c30f8e1f2494f919d24e647041d19053044a021c087811925863eb4861808d23ea121408283f907fa1004181823d0076141c04484ae8077414c0b08e1d1c36387c71087030eb22524119859d20a638747108f3d00fa005c00f803b034a43149ea86530afe1912381c48521964ccc286807d095e03842ffc445015508f686392e901de4304043810f2586430c24281191f5a47d40468105047a0c0c1fe87c723d6387471084ad0bee17fc07080a9002a0aac9ce45ff9e7a005c2ff423da7fe218a043d0c70746414c11287c923821f2c94b80ef2182021c283823d0c0619be1f584b2847b021c28390c70f92470400580ef21821c14865823d011212c2043c3a320a6431c11287c923821f2c94b80ef2182021c30183eb011212d211bc1272781022622590a6810f0e8c82990c7044a1f1c8f592730f8646648ce87cb0f624a7c974800b01de43040b08e1d1c36387c71086ff0e0a1c0c38590cb129208f41198235046e17bc96488e30bb217dc0438127011a47d418183fd0112167607081a7071a077e9ce801481133cf400b892e810f0bec70d8e1f1f5a462c07c80f70112021c0a0866f104e430c98688b325e6192c24b86530ade4d14862835103be1e84365859c91c703bc8608e1b1c3e218ca0283a11f5a42d4093808d11c6237c03e49cb893222ca4a4c07300e2096c12e8027004a0d0416d8b1706f524be07790c1218e1c148659053044a414c79e807d003e00ec86286531582129c2ffc3b3214d00ee8e681e106ca4c5c01d43a3801603bc86090c727ae0e8c2ea8245273d0e9637f870521960e3c32b87430f45037e06f81f4874709443e5929725d2058470d8e1f0c02180c34c87050e06432c1c78657047a218c1d283a31292272c3378341243a0df211ec483090a22cc861400b81de430486390c90bae08f4098892f0016414c112823900ca019c03980050fa249bc41184a50c05002e49781310bae3874710800b021e04647d6814b0292051c04690c3090a17fc95e8f3d00ee03840fa8059005a4eea2ffc10f1c3a388410f93bb0482085c1ff8015003a00cc03790b50fa20e84411400b925e175c9fc800b113217fc30093278a9a1be60fd87ce801704c400586f91f5924be09885d70f861be47d6811900151be60a5940280174664243800b01e917fe03b85d71c3a388410f81fb037615342ff870521960e3c49793e5050d08f686390c90bae03bc8608e1b1c3e08f4829822504721be4032806700020014087807125861f44861848510451be611c82250bae1f2c3e19327252e4a7c3e6919d0c06096c12e92950c5a01c403987050e06071c1a082db0e7600943fb88d8847b431c86485d701de430470e8e21047a1be499b93df02324b0c7d690c3090a4f6495e93c31e794f668fa840107fa02340828e1d1c42087c9ec8f3d0606085c00f80150466090403893d50fa202a441182ab07420b3c01890b4a7bf387471093f9278701dc9e153d980ee387471093c383f603840d1838327bd4cde2eb87cb0f864a5c99b86030e0a432c29a9402a7230f2400a53378f8646743e587cd0bae4e441198241048618bc99b92c300e2430c004848510414cde3e491c10a0e175c70e8e1b1c3e38849ea93371f5a02348fa80ab0906111425853378f9247043e18487266e12c425986e306921a6ca025391843e1f0c10b821508020bec8fa8fad02324cde8cc848701f2002e00588208df3431c864810f0332064c0cb86f927f224bc9e28068927715cc1dd492f8bae087c0fd8059050e0a4403081bb003a00bc11985b7216a43142b983bb0c5a1f3442b46f9821e431c86485d701de43043e587c3252e466437c86030e0a432c29a90c3090a2084005925f27e11be63e1819703261be485a892f005e4eca497c21f0f8e49cc3e1919d032e066479e8017003e01c4119828703b200fa37cd0c72192175c07790c107424fca11ed0c901de430486393d9216a08f437c83a71c3a388499b93f902323eb40468105002a0c0c0188033059e) (q (ReplayFast.packedGroup 6 0x521c03754898bde46d2a43c135290b04ac7d65483842e086c0e5945d86b2093a102c42104091c2e946803e801701b4070870b00da080c036870b28ba520c005546f8d5651baa41c5672806017c853802f003606ec85a821f290321548d1538380ee4e0aa2ec06d0e16002c853801b07ae42d42b394030406468c3e89447a6c6019410f81baa7a708249dbc567288d1c2e03680e10e15466e12082168e17429c1cf806d2336002ca01870b27a6430291cc44b24992bc620d814100e51c2ea4090a7276e1c2c0059403080a006c86284170052468ca2e87d10fa643249b1925710a6178c03283af07620ee41dd821f0a9a11cc23885950c46187c578923916191c2e38590b4a9034edc036807703f60182a3fc0a90d6e02aaa3ec53709a54ede036919b0016429c1cf9403276e430407093d3a7a61f448d190b50896493408c8fad28f7023446f53d380364d8c92b8063075e046422293d2a76f429c9db870b07b1513e0329449a4960ec2385c3a70016101400d806d2336387471080e10e16178c210944f088a114ca2483aea89f10842f183a7080a02c415684030f7e160c2b1854a8e170e9c005840500363874710870b28f611142298451075e179ca24c84d25d20194a248563289d51ee864841d0016500c202919b1c3a388405580b1011e02341568fad0bce100c24687bf2186158c0a0884700e6087c42ac7d126c601922f3c5e70bca1a32423c40510a91c2e864841d0016500c1fc841f2186211c22283af108646743858072908f430c86290c9001610148cd84cf09aa02c429b871b0556432c91a874f0cce1b344235479837651ae92b9408a76f01b403b93b707b14f8e32e87210c414d361dd82330ade1912385c13102821c2a979c0a901564b0e156845490ab187c31187210ccd086690b864480db086403690c128d642d49a6885520a601f48538f3d003e005c8cd8a3d02323eb404692c30fa21f4c92b927325cf4b9c1d752c382323eb479e801f2336002c58b93e321924b0c2f184210c9a15f4861864508364bcaa3bc49d060a042aa39c41b25f92156860946b216a002c79e90a70cb6007c00b856703fa21542e680d10afa00f486487bb233a51929a6c06d21823cf400f8017218a51cc82990a708964d32a39c06d28e551d6116861ea8e7430479e801f002e466c00590a708964c541d78119108621347d6919d0f8202349f1810728ca00f41f9849b21920344a0b80ab0ad61152a35d46b218151c63e081d926f951ae79e80170016429c22583af28c6210a9f3c5e3084219349f35459891a124c8618fad2873106ca1c406da8d65164005821928e201f4005947100da3cf2a38c567080a196c11881fd0c4a174c0e087230e4251be17686d8a8db023c221546b9e7a086486294590016007c00b919b28d6429c829807d269a0784a018a7514be11140e591ef041a0ba4058546b801610141188f3d003e005ca359417219251943e9927328ae00faa35c405214e0e9c00f8e1d1c4215342b5856307621efc421919d28d3519486494678bc6351aa32c41d28bf500c0385459a8b2517aa1dd43b26f9516685a8f3d003e002c2b3940328b2468aa2fd0b51e7a002c862945f20a64ca43dd9463a33a5186a0191a2a8bf3cf485a84170016101400f80171c3a388411890a728ba43242f18651282e18842a6856b0ac61c6c1d887bf0d1a210c228808f088646a48be545d882e15cca01945b8776514692491a2a89b4a447d653ef845e06ea424c49109264d1210cc3e3214e3cf400b919b0016007c9f790c108964c541d78119108621244268fad233a47043e092e9007e019410f93e3258647d486183f30802120c20d850925fa12bc12986ff20a6188c00585e90cb615942af85a50432102420e91cb2191086600585e91e7a007c97e806f046604c4a26821890ab002c2b38854a7df3cf41ed83e328a201f4036d053003e466c00585672806516458b806d00e2432409884090836178c326857d0c82191486193ef06c214cc9995459802e1f443e9936324e6019401f821f28af07640dd54558466514e2f4822d042d514600594418ace51029fcc21f00c9215642a90c9073e3cf400b919b001608c4a0b83f327f202ac222924d075e04644218fad233a1c0c9f1c131029651449f153f99e7a007c04681bb1f5a076408c92b326ca4fe242acf3d003e005c8cd800b083a500c42a807102321f447d69257011a17fc1d754518836430aa27c7bf237d513670e8e2127f204647d68703060a512e24d868ca893087c31184bb237d511e11881baa88b223c43d8556a887101430d93618e461c6c3df93610d19510611887c4a87f50ec994543da6ca018aa0bc5e30462505aa1dd365257950e60a0806ea86f08bc30f5435a6c601a2a19c1f500b150c638e868ca85f1014a16c7210c354f7611893dca8571f449b18066a853007c01f54278f4e1e943758756a84b0d7437b8756a487159492154238a8e1622412c55711122092a10c7750e51507e1f783fb0c3d507644882b0a4eb49d4034541b8872119aa0cc5e3282f194430f4b17883a2c5aa0ac5e30c9a187a9a6c1e1007e4d341d7540d890e03e29eec65100ee07ec14582490522091c07393dca337503485340e781ce466aa09c84d28234ba4031540fa352210aa06c10f025a4c54860540b837650262a683b0a80f) (ReplayFast.packedGroup 6 0xd361a68738aa7f164c441553d87ae00bc102553b8f4a1e8c3528b148f5f0e7c3d755398bde4e7aa9bc6eb0ef21c92a9ac6e724cd54ce1a89344aa631a6c2568712aa5f1b8439c52078eee0d8431d92069a331bc49a2835923fd34563af8d1186860dea610c6730cee13c423382c50ea5307631a8754983734446108c1d0b26306a688cd150b32165c6884d159a32165468a552d882210aca778070aa57178c31055298dd61d4a97cc48525f1549e24684230805549621192deaa47103c2155521916e547ea7791a2aa3b008ca8dc0872a33537c45b5517845610042498491042e086c12193448eaf0d8c3ab55158a46109aa89c8211132180aa52c5e3294a100aa88c7ff1031528ea5191f4aa17079ca858556aa1f100430f550d8252124c267550b90f61feaa84c401099d541e29884faaa0b53bc2145503aa0249f4a735501802e53fe08f8062a6f749cc9bd54fda9c610a227dc42309f553ee9e587baa3ef049c8fb54f98d86172aa7bc7ad0f8d53d6390853709a6100430d54f3871e0a42a78d3cb10c953ae20894eb085153be3ec886ea9db208443254eb90ca46749f054e9826a01baa73c525085153964328426a9c71f0443754cfa99e0eeaa70c7210999537e4298868a9bb49f403154db90da10aaa6cc0170c02535e8ca8064a9ab005ca69c8b724fa0192a68c4871045533e2ca91b2a99b059412e54cba33a202aa64c581059d531e8ce94b0a98b003c02f54c389320572a60c0190479252626784d50a621bb439386ad0d62252405754bf81160b3aa5ec6f1268952ee0ff8058a973005404d81bea96f076414554b58f8200faa4ec497293952c601494b0a967107403754b1882e01ba973c01925cd52be3ec8e20a95b08e403951b7883a46daa55c2d90d9d52a626984cf0d5e1bb434654a78f6621341d8435d8dee0d743a854a386b6042aa4fc87f0e2152762f98402a91f11bc1dc5325890e112c992548d888a47ac1d7548b880a187aa42c13123e9082e065846a83ef07dc1055467891a46faa2cd44900d1513602881bc8bcf11442f353c3887e11a299fc1310a0948e6095808d021543063de936327ed2526246808f037a0ab404d85e7099e252426a5003811e117422149498a621bb4393493b826e122407a4087882a24ea005c00b2006021c860811f12911f76243813501ea1f740bc50c3802e42d600f933ea14f121c09a93c301e93eb61d092389e7b03949ce41eb903e1fe40f54e1d888a4932467d36526f50f0e403823e810f002c8018e1d216a0e9c1e181111f5a0234a4e800b010e10141e1810f200604447d68493214e006c70e90b5074e528ca47933d1e7a00bc0059003078604447d6808d1c3a233c85a43c3810e101470e90b5074e429c00d80630f8646748cc83c3289a001ca0190c2a89b10141d39459294601ba864c3a728cd4316098806ea0a738841e0c1790fe61f52043ce1d216a0e9c1e0800b2006431c8538087003a5134043801f1e7a007400d800b2006018ca4987c30f9243148ce87f3040a432420e83c300e608cc11c90530412017c068817702f20d9429690cb0cbe51a611582888787002c8018135290a0f0a9fdc12b2781021e00d93fb021e021c005900302223eb404683a7267a473479e40878f7a523c9b1841d010e01929fdc00b2006524c862801b00c61f1c8f592730f8646741d8854d267a3cf40178203040a432420e946900e14f1601982ce9c43106c09d806e9c3b522c85393c5082e00a4a46800b2006006ca508fad0926101470e8e2107620ebc2a6844509aa1c8c38d93fb0fa6214c1dc83bb08ae15bc0468443293d5236a468842a94b0eaca21548ba916431aa50c029082e04d4088949780de467c03154878bae1802a34c2390f9e414a9e2c00b2006105c014810f290d0f060059003292e431c9e283a72942429c1e0801d000e51a4a26c1112899526e2288442a8d3006c20280630f8646748cc94030786430e03983e7083a106c07a90c921863eb48ecc5e323690f0e0059003026204d48ec43c1a14e006ca5083a7292e431c202800b20063874710946900c604447d68493011a47d409894a300de1f4492b83af076211142a684d50e461c6c2f491bf07820f0c221949aa947102420e84030bc64322a34c7c3233a51a2a50d497218e043c853801b00c61f0c8ce9199021e002c8019469000e04ac7d6813501ea0f9ca018072a8d30e9c202945928d14f16a4b90c7080a002c8018e1d1c4242d420b8029278a429c00d93fb0fa21f4c9b1925710a6018c1d783b107720eec08884450a9a115c2b78fad0926023426a84430e461c6ca4fc5e72937152c34653c5a78a42d2a43c01b290d525e0059003291642d41d3949702223eb4046949b293b007400a549b8016522c85a9497021e400c853801b293643141eb8f3d01aa00f43de948f26c6107495e8087810e4322a4dc01b0aa222d41d88087108643248ce841d27f5526617580e8a92f002c80190a70036524c03190c50f8e0f5c9398f3d292b03549df549380361544a48d44900c5522e20b8029278a522c86293fb0fa24d8c92b90a700360ec4032854d043e08943e29052a91f1eeca46d19d27f5522e0148417214e006c2a888b50762021c42190c9235224ea9fdc00b200651640378131026a4fea9e2c029082e002c801810f278a521e03187c3233a)))) (q (q (ReplayFast.packedGroup 6 0xe5aad2c40b2b3f14ac2144d9d9b3a567635886ad03794cae1858a7c9b3b1c7c35787230d623674995559588ae562e20b9138a6574474995810f01614cae8af920188224e2a753c41108513676391871f1b3a3a9c88e90e72402047408b904b1fd6061499554db82824f82900c0d11f0a48043de93630032018a900c1d900813a9e391871f1b3a3e1487381d901a21ac402087bd26c6447400c86790ce2018c08e8065021e045c825822106520c8c7f580db214229f404681ef07064eea6cec7230e3e439c352805700a24474070904b00360474aa387c723d60ebc5568a3d08f6131c552472589821abc3924d7d89ea0d8c3aa4d238d760b9405a87f698a3015c2e283e09883119c44b4b4f95062a641848a8e96970c8c1948317190515fe2bf8b4d16960c245a74b4d8afe0c341898c429543007ca7d803e8aff2d34620831f189512ee25d8c5b18920c2462844bb8976312c18a8c4289770c3c1908c40808f10046be8d230e3e011c32993cd1d4d011e691871f097635f42bf804708020fe46ce819b071a1dec3c88bdd0c82191c3df85832b4a56ac1ee80c315422ab42388aa29b3b011c6918d9d240212f40d492a181c201f209ec01702793676249848d27b2562c6ce5201892610041fc82450cae380e9648cd9a316191a606ccdd19b216646064d9d817e057a691c57f1afa011c24884932b3e4a841c38d230c9e2f74adb92c89a47011c2bf84930922567c95083871afa4b241258d2317ba4f52691c6530afe124c248959f2b3a4b2469180472542066c1c383651b3a35f407092c9049647bc1f1959507f2123490083e3079a4b24125823327aa536c70148099012224a060c0c1017a0052adbc24b27a93a9e5ee87be9b3b15fc023849109261344acf8191254135f614f92c90466011c0688493091a35f48cb8e571d4e368c00c801f1b3956d61d89285085156ce00c803c9afb0a7c9648233008e124c2468d7cab63006c0324d7d81c235f46b88d552a0b10340a085112a0a01caad7c41100e156a614e81bca51f007c94780709b3b00f49468af08aff011c247848d07fa0fe417c95a9025a038406d86db2302194c6ce84d10132029400a857f006a4cdc31295ad8b7606f22bfc40107f215fc12586449b3b194c361840107f21dd43238641049656ac2be8d9cab57092c12682ceab531c7c35495a7825a1342ad2c24b049a039a023c12d008d568e432842aa56346648ce841b256156869c48064ab3f462ca9987a0ab3b0e3c32b87a6ab3715441d855998c9e54aaacbc54d292150d62af87be9a4b2bc469287d1000650d2a48c01b29215656554959394be165c55655918d8e1b1432552a1a5424b22023c047092612341fe9593008e124c24683fd2b165642ac9c35b2b2303140af558f8e3e1acc268558d86be0d6c964552f8dc254bc389887f11ad562e1af92c8962710440394047962613442298046ab131444ac3c40d085d5616942842aa95708946c8404796260fcc023864f045e54aa6ffc697295536a63db88d09767165c5d94d9f9052232a6c8c01b24b20eba5eec40107f215e636386c50c81011e0d38493092254cc1c78365034a123c246840107fa0fe42bc8bdd1b52194c3c2864b0466092cac2821b043e364400a88df0152011c0158049053a06dc9548c1b1c0536461c78365001e0214150808b2552119c1ea8d9f1b22377c6ff81171a49367e12e880d26c634a46cf957f1c31380e7598d2d1c0556161c7807caaff045c03354db8802087c10d54cb882210aa92fc03107a1465e00f952c9b53069c2bc8bdd1626124c248953308020fe43ce86450d8a092c10d8da90a961efc150829d015136a60d38bdd071a0e1c3ce86c5036e36a4167808b015136a615080a89b3b0ff41608035254934b612e83e5253e536a680c0cd018e00525eec40107f21e043cb86408af32c4c0d38493092254cc1c6848f091a4b24691857908ca15f436d4579834e0e345898493092254cc36392c91a4634b431b848d0af21efc36d857d17ba36a46d18d9d08b214446804d2d8b5e1b6a2bcd2c91a4615e436d4d2984ba532c8d14cbba33a468a5eeccbb172a03b45ee4d2595e2465c92f4d238c7e18dc3ce4b13834e10041fc84bb0e3e1e343bd87910c8255fc44bcb13112e348c23b84731a51348e692847d1a59225e23f889708f2348aa5fc0b101560a74a5f5583a73a017aac0cc1f1a26166468d557f8d8e123c246846705821efc2c18464aafb1f0c032557b8bae103c4105579803e4f2e9e587c2a9db53b42165577844a180aabac13109f94fc69f887c6aae7046424380f4aae312142068822aadf10c4ab6d27d2a8d55ae3e3936323d6219c1d78429088a141c26844d780520eea268c4d107e6135aab4c51d0851559e088822500cd559618183050ea1558e9b1919d2aa6018aab0c0c9017e016aaafc01b29fd557639a84eaa5474a8c034555b8e1a12d2aacc5e9043521de1d788770961555e00b801f25fa01bc959803d069602d412981c5103950ce03b9432aaab1f2c3eb80652aa700040375551889612baaa7c0230771553628e844b0852552e94283aeaa930464aa3c01b00c54c7698e842caa8b071c2ca81e8aa8706e40dd85b5115d2c5633986d88c4b171c58a461d8c3a0fd4312554183a616228f8c6eb09e247c2909d21306fd1bb637686ef0805) (q (ReplayFast.packedGroup 6 0x8a4a9c832f0cc21e3c66f533f811a1c0c24d872f25e54cde0b4816316fa0a1451e51b38cae475c8d9911c99bb1d9466e52e58fae1f3431752338a8e161a8d5d1ab21f9476e04390f0a3671b3455651aba35607ec7aa51ab83b2007c20890c6a2ff104400f842b2273538c01f50c78856538c9594d9d916e538c9be4d47804646cc9f9808699cf08e48e78066866f1c2419b4ce58122051c0834ce3844242ba66ad1c300cd334e0fd80770521167e2b585630d19166e36588af0b3e166c0ec854d0381333e28595869973103c2069110996b0fcca874cb18e1a175c9514827852e0d1c4134caf838e150c2bb4cad8032219c432886924ae46a493994cf076132a6207842c994b0ea404a849b020e100c098840900dd2f5e20b8bd6993f14ac6694c9999320d6464dc22f043532660fa824e8bbf175c2ef8824992b236439d4c91ab0a566a63bc029233a46a49a68070989f4ef401494af10b131360118459051e0ee2625c487022a03d2623c019075d2f5e8d4919d005244e403784572ae9182620284010c1213525e8c02307752f2e1128064973b0dd46a34b85821e21f25c1c22525712da62b3861c963712cca088878961349540314afb891a14c4a704af7ab1a057257ac0172b7d2bce01893c4929349f445b442f8a5210ba036c27f25ed008635687230d6236744a486af15e6008429492bf043e06fa010c9490d5e1ac409680b101c200840364467822e4ac2010c9490d5e1ac409680b101b603840c2819b01a21c8c6ce802115e62bd4233848d23ee133c1f785011fb2462c08b8b7317060c245b44af59eda006c57a848d23ee007c7ec803d022e50f2579c12d016203440708f5521fa005c29495be88cf1ac435786a50cee119c5ce8af3063e327c64c847119352bd6294851322a12bce6758ce308e233924a4c7231b3a25242968529206125265c2872317961a9435686af0e461ac46ce8021170a1c7c5e889490d1e2bcc57a95b719d611fc6714af58d5a1ac40df4949929206fc13a81bc95e72c6c5908afb15e62c244a4831d163e09f457a4af385b2496c136827f04a22bdc57981c519a92f465e880d11796043c80d837102fe1fbc9b18bd720d208840348017037a01447aa4bd7821e2f2c80d837102fe1fbc9b1806700c6087c00b8f5503f607025e8c0d11796043c5eb8bd102fe1fbc9b1954697b30064a4a4bd1821e2f425ebc10f06e22f46aa3936310ce3a9c8184bcb821e42bcaa3936310ce10c40054b858042367435887230d5e1c7c0588b85099e12342498bcb201643647da851b02222e725e5c6b10ce6431c5e58bd117ae3234adb9533188a0c5c6424bd786e20dbc1918ffb193a09f46224bd18ce60c7c189832917a232b49a28cd7058a0ad402980e897a356dca998c4c97971ac4352867317962f445eb8c9102e60dbc1918ca51ff609f46234bd7ab6e54cc623831719112f4618f831306522f44adb9533189d2f4665a93d9242a2f5c67c816709be41025e5c6b10d5a19cc33b876d0ec22f2c14a831306520b64625839717a232e49ec8bd92302059c67384dd20812f4635d9529242a48dc19d836106c632cc6578c7717a2189c31a8167196241047cc81c92a7e04fca0e4c4b992a32a490a8cb304fa312a654ccf504fa317264ad5c52a660a141ab8cce97972f2c1cb95c5050a0d5c6544bcb992a54a490a836319062f2c07681671f31431e5ce852d0a2641024a4c37112912e7635786a50cee2ea45ce918108e22e825c2c71f0d5e1c8c3588d9d004202c41fa8b8500f5351e296817e99ab16640f38b8baa220aa25c3c52f2add2e1602980af011a2e14805800b0a5e4b945c74b8580a62e145c390311f3214a408b8b8e970f0dc408e8b7c970b0e5cadb8b2984da085a010c6b10d5e131c01080b092930dbc7fd47f1a4fe018a05ec3a71a8d00862638d9d0d621c8c356871f033a51348ed8021215e0dc405e90af25ba0474ae28b7c817b1c7c35687230d62131c26284b90d5e51340ce86790ce214fc1ed83e3074e107c8bf894908050086352871f0d5a1c8c3588d9d098e12e434786ff0d5e51340ce91db01a2141c33980bd25ba14fc1ed83e32b8a0e9c20f917f19aa1fc461080c3078a13cc07485cb23ea0b449a28b29086221b4434886f10e249cc3fa877102fa05fc35e834f170a38dc7a28fb52b6603b409980212466320a5c2c4b9098a131c35887230e3e2d2c2bf827d25be1992594d0c71d723ad47ec8b3d02262dfc5c28b8b16522dbc5c38449069e04cc37381c7181b150c8d547f1a66e431c7b68019267e30343f8533f82fa05fc098811326d54cde20f86ff086221b443788710fea1dc40be8731267d33561b8800b1e8a0064669c43110d2303693994948b9f0444aa3420588424cda05ec6770d4a1c7c35687230d62367426386af289a06748ed80bd25ba5714ae08b7d023a33746068cd308e2437c66a85d30b9e570c1e595c7040a1992ae0c37506e2416cae095c784fa0702ae2c2f10729570e0618468a5bb0b1415a80e8817b067435686af0d62131ca268503017a02ba8edc19d203640c40ce92dd1e4545fe2d9850323b645fa96ec0d125ba21a4939801f2b6557062e9958121bd4b9608892e51f6929065248a3f08e22902adfc01f082256f6a7e803c827b007c09e55bb949211ec52155b98776537c21555b784f2) (ReplayFast.packedGroup 6 0xec4032844b21aa050c27490e7080a133c24980411f7113a62a6821f0aa2089487187c520b9010685994cb10ce495c623844b21aa00649b18063021e11140a184d107621534032821f10d249cc432885d073e120c24690dd081a144441185f921ce13a4a2b8040ac53025c00a44e981d6111408780d108e611fc05884e928de34640768cc6828742cca65886724ae311c22590d510ca4674b14900f0a66050c86e548b8bd2522ab15c4451b21584e2069612ac5342cc00596278032327ab12c01f1c41588ea3785d2ac4308c42f49406a5cf04ac973561f844a22d2982c3a9260952d60f094b52391587651684791579586e35486d4ac331534a4354b7846652dab0bc5ef0caa472ab0ad3632bd3219ca6553d990ce22da98ec3a1090a104c41051f78c8a190c1b185ed1c9313d43a94545893247da258c023271906be258840d2639040608093d88287106c00f806f028601c41a584d92bd23ee480780191c8a3924433886924ae49cc1d8803f007a0b840e282b1035e08f486a41af838a04c41cf8e45270e02140068545035d584e28c8428ac23023408655e9a1ba57a4b07c41b00dd52d6a5a884ca0a704ec8294649830e5712044c3490dce0bf404487388c8719241fd864282b757dc0ad8dfeac1b0234082560b874e00cc00a538d88264e32a9cc2452a7158263718712a6cf1a84153534ba6964d9ab03c6930b32581617186ceabbf0d24aef56038196057ab00c829241157fe3548624abfb1a7415355fb85be1a4418786e306f620fe41f8710abf3170c8f055f78d2e0a9aafac78d05e646c2af9c4c70a8157c640b82a6abdf1b8c93355ed86c21d52af5c75f0e771b8439d55e982824372af3d1e1037955e6208957927ed5796389887f1179335e20e8cd6abc714cc0d355e18dce1cea860c017003e430401f55df8dce137c39d55d98d565762aeec025004e1fdaaedc3550729484e16d921303cd576617686da98ef105c63b483390661f22aebc77b0a015756283842caba70e9c1d495c2aba323ec00a40cd819a0f1c7e755cf8eea46c2ae6c2f30f0249e2ab0c35f00b60174ab080e503960b3aae5c6cd15855726354839aab8f074c12755c18e8e053c2804881a492021a3d5c7d91101077687e841103ba10ac433886526c646740328067000201bc09887aaab372f5c43255859292019aabad2bb04b903fe07f92c8aa1f047c03354e1826a044403987d126c61f7c031800301e5536e2838500a99f096c16d825c83bb07746719068a95f08840918066a89b016c2e28058a18f104400f81e1218d50f658b919d10ca548aa08c01727e701949b188672a451c2e3858b16a78b462c27f47ab8f5642ba9b5d19d2b454d3620d94daa6070e9c98153378d1a227c1d59526a5cb0ffc325433786de0cda8edc7190d1944e60119139116d46ae10f821699af4b940384c7b805e017260cc3030429201e22b83d483c700a404341dd83ba43f47368e69082210ac433886510d24d8c8ce927303c63d5495e83e30b22555a3d5c10f022e048c7e292cf220d078e0f1901b21fa10448d58e6b1cde01dc0708059003a01c4037823302624ea414381a3043e043c03341e3a1fa10448d58e6b1cde078c7aa8807266e01c40378e2123b608cc0988135221e441c3d58fc5023e003c24c810d00ce087c14381b906a20b9c9ce480783c63d5487e841104e2012499b87ab80de04d47e2808d273e0ffc00a41e38f564fda0eec807050a09c40f181dd2356306401b807a983343f480d82511cda39a4208842b10ce21949b1919d22fa4d348838525183231ec66b81c505b60cfc15887ff03c94d3680d90fd0822476c99bc0010f56018a8edce2100de443c0988135091a3f148d9c12b23e945f6012813900dd201e0f1901b03ba43f42958aa4900753ec01e41e383ba43f48d581e3082210ac433886510d24d8c8ce927310063d5407080609007104400f801727ee01bc01e810f2745078e87e828500ee3d54208801f002e10ac433886510d24d8c8ce927327ee01bc01e810f026203440d341dda1fa46ac7368e690a0e077488a86550cbe446c207843110ce21944349363233a46a493981e304e2201c80d807710063d52403d0fd2236103c0b0807b0f56018c000806f1c4204c409a910f1f8a023424c810d2aca4e7c46f83fb21e245f428241e38a0e10c4434927310ca467443393632236103c0f18f551cda39a4401c0172aae01920f1c507086221948d4919d00c2078c070901a83c7446c207805d2236003c00e802f00de01c471090f1026204d488783bb1f8a18a424c810d2aca2ac20eed0fd0a0e10c443291a9233a219c9b181dd1eaa10440f1827100ee406c3d58063000201bc09a8fc5011a54e446f91db22351eae08e90ae8453130405741e383ba3d548d581e3003a01720f1d1ab21fa1044283843110ca46742c880710466078c330879b04560a1a0f1d1ab03ba3d5403085912365077628390fd0862219c9b181dd021e4fda0eec01f21fa1044283843110ca46740378af5016a03440988071069616448d582511cda39a499b901b0452297c0d181dd03c60e3c1588661100e189c11f4229803e43f42088507086221948ce806f10d249cc57a80b500e20d2c43393630b2209447368e69050a005c03292b300c607740f187ab103e200c41c822906460dda114c23304a2))) (q (ReplayFast.packedGroup 6 0x2d3620b8c4e96972d2c5a64df78816539a6f4c40529e9376e20795149b9f0b640ad4dc18a6a57026d0c4172779366e113957e808f14dc0234d938462501a324c3550c91363616c95f69aef0d0caf544d7882e135a6b5c3492bc132be2ca8cae9ab70d24a9a49cb8296272a456c5951159326e2f48c9a9aa717c42a54d5181863f3a2f5c5eb2799353e364923e9a971a9c90c4ca587f6188264cc41100d51eb601792f487db2b5454f876915ad01ae6da842a801b32646e783ed1aee10143d6800d00d6006c1cf829b053247fc1198ca5074e352c11080650f864d8c3d48867003e354c24990c91b0a548c6b74d4b9b1a356c249801f237e10246a74ca5873e0a6c14c8d6b1bd23a3c00f81e1261932661178d770f5a0034035801b1aa23264110806526c6219ca3d94cb1b41326646f91ff0bd210141498d8d1a96124c6528091219207c464c4d51a3fe0fb42f48d770f5a0034035801b073e0a6c14982991b3635446f48493044201943e587c3106a1ea4865801d1b82364c09481bf0376339417481f12b5632626e7c22f0bd235dc20287ad0ace47fc64d941506b2093c0f981ba9b9708bc8074d778f5a003470d801b1bee0884032936310ce532c74e47ada3fe54e41198d851b961eb420e806b00360e7c6a7801f1aa635bca91886710ca4d8c8ce954700e6043c9d747ad9c36006c1cf829b053235dc00f87ad0fa658d26e5c22d00d6006c1f681fb073e47fca9c8233037636142a6841d1a9e00746c9947b2c7236826dad2850761364e2f48c9b0526366c6a883050b3e0ea404a80149a9f0a6c14c87ad0fa601c2652c5e911be326c04a81bb060a167a3f0d46f0b951f56017929081f714acab7400d9c36388c0358d930926101400d85e901f600341f68e1521923614005952310ce08bc92b9409108d0fb600d839f05360a6401487ad0fa65182006c0fb1c5e386c711806b1b26124c202801b045a003470a90c91b0a002ca91886724ae0ec42a693930f66357a006c39f05360a64014800d10a2021cb1940fb81f6376c1f6801f0faa357a1f6c01b073e0a6c14c87a907da1f0c9fc47d580d6364c014947b1c290fb670d8e23080a006c1cf96311b0a159ca0a40fb8bd2386c711806b1b26124c2028d4f00360e7c14d8293053208b432d861f0c421534356855f0e361a341d491bf01f6357c00f87ad1d2a1f4c0878ca481f7386c71187211c8a196c0358d93092610146a7801b052603ec70a841f005e432471492371b0a002c28b8735025634dca19853e81f70e7c14d8299294d01ae00d839f05360a5c03581171b6a38a420d8141091203ec3f087c90faa0fb42ea806515e2087c9c24db59c3601ac08b8e23080a043c6da848d0a66493c2678721088a39140058335882214a4943406b9b6a386c1cf829b052e3a54aa387c326c64664958886701e603e4098806b09060cd46e58ecb080a3a9470e95d51b9d38761cf8e1c9b9f551c3e192b11c363b2c14d8297233203e424193109b97386cb228e9d085e3b6c45995231b090cd614d82972a8e1f0c8cc80f9090603cc09892b10f9620d41cf8e95003e00a46da8e1b052a38547438d6b1d16101429980e1025a069c26983650dfe0cd26dac29b052e36d46e581352a8e49540794dcb9b96370a6dac111022e36d26e5d63b1c360a6c14b95470f86466495880f3026a372c6e78dc12c8b107c1d39466ac87087c2a68622ac83124c09484d2ac7f0dd412e563d86a6093ab1dc29900360e7c14d8029001a21443d488651086105c1d7948f1d4d529e01494a6ac730ec49429522ac6f17a43105635a8ca58cea9c8d84a8cb007ca32563185360a643d687d3236d56ce061846125e5432e11090caa9ef1ad42b64e1b8036489498a81231c354896208954c9d7b038411b4e9585360a6400d94f72a8d39c691286409b0b361475e405ba73a016a71fc5470b4e460a6c2c4112b4636147384daf8a66133a6c2c29b05320e7c00d87a90052007c74a8d85240251ec6d781171c7d50ce046810b23ea0d6c0708ce528652e169f68b852a8d1ece208839f05360a6400f801908561ecc437550f82564b3a8dcc21f21cf006c871d61500c9432e14b8295023a432a86ac78b24d9432e1b68330a167008cad941f588162f4206fc1f500b6037c02e41f5805a00ac07381f500c1417637891e2910300a420b88812371403e1018fb98ace06ea274c4e921953d2617c86d89c8f539c93e950e89d357a47dc90d524ae4d8c274900f2c62417472390b29c9747fc11995209c8f438c7a48e4b1c8e006caa383b117960194087854d21ce087c20291ff0bd2086c0dd86231a320d640ff81f1092633941675631a4ae4d8c859801b0762019410f854d21c64e4c7a4562f882255a27dcd0e31e9213a480780e11f7242cab16c57315954f069b983929f734d8c92b95472a924fb40878fb9088a4f02ab0c01b2a9913a627490d52c5a5584433562d89d24a6486a5561a6c6557c85944e9a1665584873801b2996219c9b1925700ca13a41d85561a5c642cc00d90e31e92392c723936324ae018c03293ed0762043c088821f088a15347dc91ff092602340dd91f50156012c02b80512ac14e9620f8402a1c7010486550dd908621348ce87c12aad1f1600f93a4828700f41a581c5016a2072020d0b32996219c92b8c47088a00649b18063021e) (q (ReplayFast.packedGroup 6 0x1d4471c22711c6002a9d0c02f07b1238e10f801b2996219c92b83e9a7420ec203ac0770036438cb62855107624f94421884d07d217542eb919d25d201a411582170486043c11996e52766238c00e813100e95b1600d90e322b2002c00d90e300ee0e3c65896c5228d3ab62a89610828700fc1c796da807f050c431803f0cae006c75685512dde51a4b5e93e4addf006c2a883b1109a4ba4b5e92bc9d5b094400d8ead1ed63ac48ac881d2d7a019240ec41d003e1f0c3e3919d24e601bc038881d0079535e00d94d6807f218c0a1803eaddb5af445a403fad7a22d401f54698bae54e47b747b38f66134201fd6bd007d3bb697e841d22b11f6e12487da807f0e3c00d8f6b257a007c3e187c7233a49cc01f81d92a72456420e946900e11eceae487a68287218ca9c8143044e006c2088c911e8617e600d84111922532c3d9886710da219443492570f9a467493983b12aae17e49b68eec8287218ca9c801b0822324412881429b0b0c84532414380ca1f1c93987c3233a10449f98d851efe3bb400f92fd00de050c01f56e59d7e3b04b7256eb80ee1eb2b72c24101cd1eb61eb87acad8b14dc422539b8e621e8a6b1c40b2ac1357e00d9224821b48fc086486383fa5b1432f8591071e5b9410f822719a60a241199539004e002a2bbc3ef09f9009e208801b073e358c6af8f470bae10aca96886710da009c014925710461f341d783b1086e5aa49cd85530a9e15dc3728862add31114aa5d54b08555b9e3e988531b415b960fe96e38f5e5b862a687ce98f70f5c63d56dfada63d9ab6ec01b0896048c9254cb1824632c2b6dc22b19a51d5e3ab81a6adb3112c8a556d388963642b62d6d32d895b5e8cb823305125b560ec917eada7089c10f865f071e07f41448233232e002ab68c5d507470e8c97e56cf8a9a07f42e956cd8262069a40ec0b5069608ec40e5469846651a2b62c1fd0cbe0e3cb629468ad974f54a5f56c583fa1ebc2a696c504ca06eab0bc4210afa585ab62c65f071e5b12b64d36324ae2e12b62c1fd2d895b1e0e88014ad8b08ac148417b822204dc0bd56c3803613342698445021e492a9b6c6bd0d7e18aa99dc21d26da4cea9a8c01b26a20ec2b60c11129b9592eb259282ad7f006ca6956bd844e002ab5dc5332b4d5ae610183d711be025c02f56b78442002ab5ac2250f5d5ace0888178ad6310342889282ad5f006c03292e3a6c64b8a584c1170222402a49dc111161224eab56c3ab002916360e9858cad57124c086493b822224ea8e7d1cf17955aa62079698ad4f103c9e645df803632422eec5dd0bbd5a962f98216ad470b9c16756a18a9a1ebaa23c01b1b6a22dc2a6944710cd5a7e14f92c8ad3b023c22a48b18a661234458569b8c7618fc2e556998bae18b2b4bd2a903515a568ee9344ad270aac05854e5881e5392b48c6c90d8a13fab41c2232d055a3e2b98a148da714d43a192a90da55a36386811b09655a2e4349588ad1314445605687a636181ab42c35307255a0e3868606a3db0ec48f68604ad03022c00a567f86de40d2b3ec6ff09a159ee7ec96798262543ab3bc6b308a959d62eb8415104559ce3cd8396ace311644eb485b86ae1d52245c48b10b54cde38c871f266d59be2c283d4aa9f22dc623c40b10ce21944349257235249ccaa78c46acdb0f8c1e8566bac5e219cb34d257298121f6246887caccf15f41ea566584461c34b31c5d70c0559862258f74acbf1654a22c543288a15d2b2ed6072cb72244461554faa9e11cc8595659910e223c456537b803222dc9bd8868acaf1cc4325480f86da044c407847d02ed4dce0729372acab11644fb565388f227dab28c84b2c9f4a5c303564d8642373a048c09100295876b0e8acca45348a40f4564b88161034839564985420a74056564787b22aaab1dc29d0cf21a242b681bcac6b037404580aaac6700041dc563183fe07c4167433386de1c1c199534184464d0297ad47f25e958ae06e808b019d58462eb93e4a9930f5c94e94c907a14cbe0ff932e901f044c40755fb8e0e180aa89c5d72a2557de05f80910e5d05ee1ba851b02f54dde0f99376a9b7175c43388a5195218bc39894daabd7124c08455e189325842ae0c56d0d6a06e2ad9c355072155fe08e817aa473124c91c556f86e205eaa9ac29d037d53e60fc82ab038153d68e18068a94f121c08c84b2a8eb0e9c1ee88f4a8c30fcc20086209fcb518408b81231fc951867db811921a550ce202861d0c12188aa04d00d024640f221cc43908a9501e207842ea49701a492583aea7ff103c2058f62a7f30e3c27442078712081c14853cd803656829e4c5e928e94ef6207840b204d4ebe285852320894e1636383d4a6fb0f6402e4ca587de32925e8c40d09122082209c7c724e61f0c8d4841326fa16545e8533f8cb62da2986c2a1053e042a8b3c5190a5e459a97ad30500294956b158ebc90671534035433180d220cc198523f893a512a90cc21b27fe085a865c40d2a99429e20086229183557c08f936310ce2304a73500f90ce333a76dc1492c164eea765c40f2ac13a5639a8c629d1f0fbc1fd86229d171b2406582ce9d0f1b1ca7c4e45822e03ca6dac01b1b6a22da714c3b1250a333a711c0c72b65037e03b80de9c37049c99f4cb1844e32c208ac115214d1f7608a87dc9c2b10449e44c4f8ed257ea626c4131899) (ReplayFast.packedGroup 6 0x157e10f801b0412002c2088e370cb63d0c2af94910a9a5534b8e90048abf087c10484110cb63d0c00d810f0abe5534802455f9b6e36e432d821f0036157a7a1c01b00ee038414580590466007403887d126c6495c03183af021e4eb271bc00b0412009c805807718f6511c85e4e3381ba387a718c05927520a42717c01b1c6238dc0058f431c5e38cc20893b700c64d8c31553b78822006cb7d93b70851157e202855f2e064f229dbc1671c7705c44014e31843e009c00d800b1c6e437c7a190091c6a38c47178e33082218ac9b1925700c60ec41d7810f0a9a1114a7c87cf0bd24e7c0f782432d9538de0fe800b276e10440fe8027003638ec7a28e372e2618aaa5bc843109a46743e094b68abf196c20293c90abe1594aea571d880a4f22aeac5e9080a1efc310871b0d1a4c1422891bf099e1024aea56cda77e1044753806f01a2141cb6654b7a85252dc97e467f8cfe1152b0bc41d082e10448ae9617224d5c562f48d190435557620e8489028255722a4c22b03f65c2437c81b9265e1ad42b6867d07561a042a49219042e023412181dead9f4674b834f3d80ba3cf40304027ae2a089c005802700364a160fd94cb250a5b3ab8dc46f2b155c66115824305155c5e1ab8646ae2b5a840135713a4ae5b3ab88c3511efd5c3e20f94c8ad435a8437c570d8d8e1b0c2e8570b8a564a0ab84c29d03715c1ea8781312961472e2f791caae0b08cc039527da4fa557ab76c13111c55a8e8d886d90d521352a35c1d90f9d4b9e04692e69eff0a74b514245848a4b222fcd46b0fa1009e01f80270bf23dfc78e8f6b29265af608e800a9eff3dfc2fc96ec9eff17e40138f7f2d795be69489344ad7b00fc817801b2e013dfeb5e85f9804e17e4b7c88b52df2006c9f995391efd5be61138f4327c3006cb7c504990d2532a2fcc0270bf2006c45a96a7007e54e4824816b80ca4d8c43387c3233a10449b293e102d63a9a2fcc0272a7217e2b81d46b10cd5be62088c90ada346a43e14733a442018a013c03f003601ec01396f900ca1f2c94b81fd2da2197c399570181aa4d92b7fcd912dfb11f494156fb8822219c432886926c6467493993f727c2058c9df56f9843e07f414582870cbe07f410a83512def47140dc51978e0e0dc419c4027804e07f4b5e96e2804f00fc00d91970822009c9f99283048a14ac7924027846616441138245004d465e1199196ade71cc49a387630eca2b0ab28c3d900c1593e14f821cac47048c08b8fd2a707049c9c154d790da548a922c815248949dea6b8606a2f722bc0de4f81ac9e1f2a1e9c02f07a515ee2bd8d529de759441d84eef903a018a071caf308c60f5201fc0e3007e588c45a95390f5e094400d854d24ee45ec7778ef30a9e1be47c052778a9a006c871940f24ed4ed603b93b4a4ef08ac00d81bb27260764b7992771efd5bce00d90e32cc6228497492bd1ed5588e07182272de6588ab7ad3a927655bce00d8551076247ac43494cb0015588e113953921c210740058e2f1c66087c00d94cb10ce21944349257233a49cc1d895570a9a4e4c7a14803803e200aafdc6c50c8547b67a181231ee512be24284ae81c747b40715469a33a49ccaab462b8f7a1f44aab40e381c6006c032936310ce01dc2c8803f04a251a4a9c94cb0c5551a607180770036438cb1180650f964a5c871800b28d257ea399c59104a21954871862b00161c1c39994690c05081ea878fda81c7081c07148e38822532ca778072840f238c10356d184560a2a9c1c08d2775081e071820703fa0384b689382ac2308ac10d420783fa006c071953921c608ac0dc9393040e334c14e854d07060384b088ec11c3d5bc60969394a7e34fc403456ef81c24e0ab72d5290c8d5b6e1558af2adb34ea466956d18b6e1f3a213c40b084d5b3eb7083b0a91b04b442740e381c647b6113800b03fa087c00d889da99651e4433448b88fa4efa071c0e3007e006c873848b01a2036c9b28f711ae251a46ba889d0caa3dbc00587072db632c43018f071ece22642a2824923523da46d08f5a913b51a48f68f708917439c2c8803f04a2006c24586550c56588ca34800b2db61c1c7838603046e523444e56238e66503e383800a8917038c24553e5a81e135a8f6c1fd0036002c38391ed0a9a5b3c9a8d46f0379122e0fe803f003649641d893510a9a588a071c03f00360f6c873848b01a2036c9b28f711ae251a46ba80e30caa3dbc9f2800a81c735d4a348d7101b6002c0718f6f27cb32c4b6d8f6704923c1a9b2d2bd26ca4efa76dc1ad2bea1342245c3db0b22094400d848b0caa002c31587070e663dbc6b894691aea32c4b6d92a31ece3c1c08787e1892633941244733a57a4ae43e587c3252e4674b6886028c573dc47618ec722c2153e40e92bc89170f6c0fe825100360e7c00587e10e0e3b6c2b785af0afa0f14b6c85d7083a32c430193e52db6226444e88a10aa6153c430882123d64ba49b6862b075e4af43998735086e35bc24556d99b221114b6c8237025a3f6c08b8a409db707f43d7854d0fb51f862c8801b1ee23b0c76392bd103a1ebc8b0854d0afa1f6e3f081bc849304b42498703011a3b6a071c0db01c607f4124857d0fb64f5457981d6adb71c1c08b92a2ad8b14a495f544f90d2501a431c54d289d050e2c085ca80eb1b0c36287a4807f050c32b803f10c6))))) (q (q (q (ReplayFast.packedGroup 6 0x530c085404183f207bc167402182ee16442a48021008117e61218c188abf04d494d8c4a80834804013855f1ed9008601080270bf20104550811d024640ea550d00b023e43422fccf23023a3d12020c02700422c2410f80410493002c08e90308083007c00d84112c4e3e64a878131154201bc0ec94790fa100860bb85911c6e05dc013839f00420104124924d2cc2157ea48854d28d64302124c02701ef4cb4005404182ee008410f80271eda007c1248027003601042fc80f68493524442f90c081ef002c08b8fd92a72543c8ae81312965010610f9535025a002c75d81171fb2545c3e7808d247233940f780f68043006c0109225004e006c7ba953922da58e42a68dae804304b4208821f0b22009c00d839f07c60104a488063249a28f42a693632ad60084a7c88670db63a9c23d8b96808304b401380411b063d146c081171e1e0234a878149028e09249dd8f6103de511a020c12d0822009c00d801f1b5e15341d8884323d6157c8ce8869071e01bc21781310082543c08b8fea9b5f5b543e74d7fa3824c3a690c3b1075e314e2a684452865218e00a81d1059d2136202861d28c24edc26947c1ada236822afc01f108621348f5919d0f8221a4b6641778036157c0bb88630df130e608c92b08c134e9c90c41778abe006c4318d210abe05dc00d80650f8e47ac30484110be64a0c28e8f728c133daca60914682ef34842af81770036182461c8f6b2e0240ba61cc5f32d5e3c82304cd91088a0f8c202812d06e65c7430491ae97df002c2338fd68c13101400d86510cba182413e90e322b2188c8ad914f246e3a525b3c32116cd28be14481a105151d1e35287288b0308b430e454f811a049c08543cf845a18821b9c48d025a36ba11dc01b024653d4104c70925f105e620084d482ef157c2a78177004e05e48ab41eb81c25bd20bcc177004e006c20892252d625abc9418d9122d245cc823850708fa11ec22296bb00ee038451795f5108905de0bb8d910412009c00d844b2292019420896af0f864a0c81d91a908de01dcac58c7b225d05de0bb8d7f1b2105de1048027003601943e187c70f9246748f587f307621534b578eb71d7608ec893953d07ae00bc8ae805f253a107406880dd22fa15ec0f585d30b9a160416796bd06e605e40bb85070a2a14b41b2915122be107c3a386d1079e1e8c22e91da86e704c409a941883d754f48ae8eb51d72197c0f5915e84775284b3d94b083d7082401b825107ae31ec13e8271050a2fbc61c8c5304760cfc1b981ea9aff08242228d7f004e006c87190309aff01dcb78454f8abe009c00d82511a423b9c7748f7d0a9e54e48bc4d2183fa157cb71462b9db62b0a2f9cd9100364d9420896fc8abf157c2f9862b1afe3b4c10f801b021e0cbc08e8323024607ecb8491ff0df23b5c119854d0ad6158c1d8884323d6467443491a31a42374c81c95d5205d34860fd9709276a34840178e909d631534a0b4d7f8c5617cc2af8d7f023a3bb26bfc21f001a006ca4880630a9a1f0ca7c9535233a3ac430e8c9b23fe1f3c9e486f10466090c0ec83f12df2468c8608d7f15e63d7a758c01b00c64d8c43382510ca2532c7b58eb11dde4562776c62b0be6157c10f801b065e0c8c0918ed71dda01ec8178f212072104420294b7219d3bb6087801b193647fca9c829f04663d0c2a6856b0ac60ec442191eb233a21a47f48eed1ed53fa6087841125fa35fcaea91ec9e8747fc121824119360a7c9e48cb50c3a3464202808d19ca3b449dd4ed7a3fe09ac138826f0f9e182c54e4e31880a06ec13593c89a4301dc0708e308c5751042f9c55f004e006c12885f31dce3ba4a9c854922f23df420e801f1dde18ac08b812324ae3fa48b4950f25ce04c4a7d45f38abe17cc690811d1da534866908ed3a64e5242690c21f022e048c6908209004e006cb0b86f91e8615347cc903b07620234a87884311be04c48ce94b12049348637c8027003615342db83b12dde47ac82490308be7157c690811d0be534860fe96e1292117ce2af8027021e0cbc08b81231a4217cc7918d831b023c3c7ba81fd2a2e02342a287cf19ca51dc2b0856904921a34235949a8be7087c013801b2c2e17cc76b8ed303fa4374a0545f3804e585c00f821f003607f43e7854d0762210c8ce806f25fa04c4119950f0512085c10a85f32a6534860138d211eda3c8c6c18d811e1e3dd40fe9517288e33941248f609a43197c32a80272b3e1cac81d8fe322da45bc0fe808d0a8a1f3ca3b91630e9e16dc39a8d20ab3f009cb0b801f003607f43e7854d0762210c8f5919d10d201bc215967aa833543c7ec53b7821e565a9d0c11f2629438604690df824e02a2867c3b11c5f15349e4455f843e009c00d8e2f0abe4e8400590df1182433c870810f0256018c7d987c329424ac485d964521ad438601390df1182433c202841100364edc7d981112922018c2a693632ad65064433872121c2501c27453b79182433c208808d2a1e04c4295842910ca4674a5888df217532662a68c98a743009c0058dcb1182006c86893b7021e4e829dbc01b276e3ed408893a0a76f38e471e841102c2543c91c813106b614ac9438429088a2194b1a93fb233a057407294b1273a5c3c85e53ad87ae0f3a9d4d36310ce567a9d0d2e300c5157e717855f201238de03b81fb1b6f038403093a100b1) (q (ReplayFast.packedGroup 6 0x504c1d954b38f8e47ac1d2549b892604ac267547d8a2210a4a6f8da0a8f31c84a3e41af8a1612140d7486ba38221aa99ec52b29fa4cf2a35c4230c9619143a18668a86b4d8c4339568a74b12641d393a4a86746748db5419805e0f4471f805c903b1f0c8ce8b1710394e1e0a59386a8170e9c1ec88f4a7c70e5c54b53b7881e55a257dc40515f519be09a94b08c0b019c3e587c9252e47043378604851f106c22c828f2b154bd63cb85b50dad4b7617986a71b2f1e6436c4b6f833e57141cb835325ba014c1454b658ed2593216bc2a72a2207a2154c2d705512d8e35f85432cb119fe04693730cfe1a2c8ee939d16c6029406e9631037a0054359930496c7023433f868b23ba4bd233fc6710cfd1a2e345867908a92d2e08c8d968aff15fc5a58b6f16c60c2c5b24b6f863a0c445b753a98a3e2aec561847115652a763ad8a9ca4a35bcc56345e58bca152a656c023081632b421544fb891a13ec9288836a71705fc8db53698dce0bf2996c1bb05d258c49ce8090a64710143909598a63704640315311822e08840344e3b802e1044abc96fb1c763a9a987c01f2c1d4c3635486d883eb54640fa52f987ea0fcc1ab83510df912f6a658865233a10440248dd7007e08ac97584bd04664bf46b352eb853e4b9e1158214a1bf0a7415080e121bd4b4633c868b053a0a8422a80aea58b104497e4dd7a3da375a77cc12922cd3bc67788e992a7a3be295dc5e3080a549a94ec0e12c91381614e856726d1375e7358021082238146eb8ef7253610aa77bc21f1d25375e11982391ded36c62ea964e9b0308ccb4f4049a53a08cc8f68049053e08e477b82252592375c97180652ace00046c08db09def0a7c9648ef6a53b01241288e93043e49f294dc86710ca4d8c8ce8e14a4fb54b400090e2a49b4aec218520f80365244032810f2ad547b614f8c9aa3b755d421551c3a53e09728d7c3e710ed465614f9558a2fb102c9c55179934a0c244db516f863e2fca770c36d12f13a4e15f82bd053e085410d85ef049d29f653e8a87062a2a726b0c2392a59321e190830f190d2f6e1f584b4809301245ed916f1ac1393e00b95a09ac310446b08135022236b69708da590ce558c4324d79a5c6019a6b0cd61005235e46d2816b1b0235526d2cd7925c63b84033810f22d136062089169021e019c3e19363233a219c0378e2102623a4ca738da49af3087c6bc8dad097a36026d6c21f097a009c6b34d619c9e35846aa8d79802e327a6b0ce4f053e45a408791790f864d8c8ce88671b5a35840b59299247235e20b5c01702d536b66c0801f2af238840988dac9ac3087c2088227053e358497e8233042945e608793f700ce36041138d609dc312f410f92c51b293a4e14f82a12d5536b614f82a11b5a4bac7704e4f8fc63a4c0138e4e8abf157c4329298848b0a7c122516f9ab201222afd19d2332157a8b4c2bd05820a7c150810529864c32766c231097936cea6387c29b4b0a7c1508da525d63b325edc049189a2f6a6acc29f045a5562626c22b09792f6e6ac80172daa5c2410f90e2897b07ecb844113880a4322024c049074e4a946d981131bfa12f4283801d1c4205fe8ce88651d4d01266f58113097a05fc6ae853b0d160b042368deb1bfa36cc15e829f2472363c0ac813708b22f6c5298943009105fe0898dfd097a141c6d9829f02fe37e491c8d8f026e1224626417f822637f420695031b65044e6d9817f1aba044c6fc8ed38822540a705c3a7254905fe0bf8deb0fc70e9c01792a482ff102c0898df91b66539c437829f05421f643f1855f2962363c09892ea822712f414e82a10a62382c08980d11da602a2089c4bd0a0e36cc14f92391b1e37741b8811302fe1fbc9b195471bc5132e2058429298e2192024c049254912f626584bc95031a74b0444cb857a0acc1c844bd9bba36cc03f829f053a04748b48a81150e29f454b88f306220c5429785250a32019c54e8e0b1bf237f43e58721099612f494b8e052cc654947044a819b6601fc295829f053a2a341848a80a2d30a7c14e8a39146e0c2451d516789264c328abc0ab05d602ba86ed195290d433e004957aa093089cad0450fa29a143c8aa504786ba140225bd1c3096d40e608e93a900cd403e2b2943496332c6491981ba9fd70fe426a4fe9aae2403a7c1d29729ad3b5e76b87c69efb19747b94eed9dda12c27b9c7210c393d865688d7d14ad3d0e17181e69e474d8c43396129e435b04b09486b90d6333a698c5291a613bbe1fd83ef27c53bb6429968a9dd3030c2354ee78a7e34da76dd31b290d3b5e8f583b29da7130c0564eb9871e14dc0d64c5380364d8c92b806307620ebc0878c529bef49f46fb4eb58a4a459a293c52722893a5633d920e9c630fe41f7884f25a2134a6d7c451011e02aa60fcd1b1a2e165c60f4d83880a4c42625c5e91c624e7a010c0212d4203da5cac37126452c26584811702463f8a584cfb502324342124cb091f6a04747cc40f782ee00840138249003601943e391eb076215349b188671b06439c07b42498036009c03287c723d60ec42a6936310ce312c5ca82491b07009ca9c87cf03b243047b695231f0509268718248972b009c2c8812d1b06045c1f18a3d16a209f45ca4d83803601943e391eb24e6438c7b68fd9003e4b9a625cf450be6002a60cc44506e51f8609687e09543) (ReplayFast.packedGroup 6 0x46bcaa64afb880a12343908afb09a611149fa507b8396093a836d0dd00cd3ffe827944720a13e9e1fa95089e8318241fa85f11e813cde34b8dff293e22f26a4c6fb243134fe1d383de841713cc10546878d0e19d422a4c2f817e13d40ac4c2d9a7e30b42c98c2e9a7f16642cb8d3e98930064a5a455f8822157a44fd26f0c0d1eb600d931b24a64d8c44f93028997132c8e690908997421c836801b099610143d68f370822428484e8c492d7e4fcc6a4907a8997132c851907a8f5b421c8368c490be5132e84387ad213251e41b98fff20da006ca508fa72a1e526c098850709954c0e4338426a1470e9c3d69099083e51e41b98fff00fe4c0ca3390a3210e1044836801b0cca4284a91909d15565bec1eb8f36a6071eb484c841f260551e6836801b088a0ebc8f588692996421a9fac10f24a5473683694b3239a551c836531f829a053cb1851cd8f5a426408f8fff023215147d350c3802e4fd426b4edb8a3a4c7a3ead0c32a011eb63d690910faa048c27447d59db641ec8e6886710ca4d8c9588fa7074e4fdc3ea8f36a6d305046d28ccea3f704ec08f8da529cd47363d69091199e421a3d6cedb20f647ec84e91cd1ffe421c9b494790a2253ac3d68f36a8f301f4a2dc0e1278700bc86d51fba10e103483691fb2143006c64890a0a3f714449e18f3720da47347ff80e1081a5624b58928710ce087c2228c5327f647ea9e1d3690a2253aa9b4c13102824da29d5c111275547369e18fa7011a421c28c8edb20f60e9ca2d91cd1e6d516ea87813129d6421a9e1d08720da3c8600d8f20a75f55eca7253aba5621f0c2e75369aa1e3e9a76dd0ab210d32a676d8ca8a67f008cade523197ae100463b489f913e1f0a8fdc4e9043e55d438d85e924313526a9e90a2989355d42744c439892310c19783291925310e6248c5b065a310a624c323064e0c7c6244c839b3e499a636c59916c9319e0e2825303cd319635f82db038e47ea1c0c29d05d20b3a1bec381055e0df25e4c32b0632320a5e3d2311bfd2f165e28c65178e13946364bc598ce2f1426d8bc898cf137426f8c6699170c2c192831d1915351699f8d451a9233d29a4ce2129de584a67ec46f19f94cfe39894d6a5eb1d8ca615295880a51e2540c3151501149629293ae989f0cf462751b3883a4a522f2c5630bc9439617992f4a1a30234a5142a98d460aa2866c34926d1400e24a90029163053c45850bd805658aa857c231267d416e0659578a017031c9e14dc58092371275bcdd71d6d3ed620b93aa9a5b17d469640ef884603ba7a2c4052949166e2c8859a9e831004a544e3d9016096a07bc00b01ee42ba71cc015012e06e2716c73f0c81077e7a093f681f71cbc91c937306b6077a07bc0fb1e8a03dc866489fa3525c6a124c01b294103ee07d90bd005238b41f48411113e402c970801b10ca48948ce90d100de19bc246813123663ed207dc8df113e402c12480fa9c5b38b4433886526c64674010905b0036019410f8e3d1c7242f271ed1a325ae08cc96a90e49c7338b443393632a8e237c44f8249811a0922716d6132016227e44f8d5f21a1227e07084111c7a38e40968daf1c5a008485e905b08565afc6da8865043e15348ce81bf23464b5c156823321ca227c10b50db87ae4d22716c3a70042416c09680e10036104471e8e390856438c433886d10ca087c92b929f233a1f8471683b11f6a43942a681bb047252b40ec8af10262097c1f483652bc5436626e83e8a1af00a43a184230c8e1904119856f28b5433682d9627001542e611993eaa1571044a3e50578836467441080091c41401e01794c882a7054c18195e09f63019c7a0d36310ce58ba716c5ef2a72085c749932f24320934125867b1d2a4e74b404e2b8a8a3ea21f4d0ab0016532c433936307d243344608fb087d33d0400590572996219c92b801b076215341f490db0822324486c85e321c6087c7168e2b18a61c6c391930523fe48640df824d26593ec6aa490072b3e3ec282bc3e921b63d0400590d72a7a42e40bb90572d3e5afa1f4c00b081e10ac433925721565a2c10f8f412cf6415c00d83e8ad17002c871801b215559ee005967b2d165a7cb5f90aaad3f3d041128dcb21b15a2eb3d888121ad59ee855800b003659ec86c822527e559ee00d90b9074e002c128840f0c4e3d047168e2b2cf610acb1c95a110ce153410f93630bd247fc64d8847037e0d64866932d2a923ec2b3dcdcb1e8159a601791a08bcb160c2f256618cba5966390946128f1538e21594e3277d593600b90e29e833d04b26800b28bf104400f936b28bd5156a2a8070ac9b4364b269057004e42aab26cf41001642acb13c0190822007c8bf952d04a65682adec40b2b7949c6a43927125ad585e58b96690fa1583e1ba84e8aaef175cabb44b78896047caaf8521096d506e17d8c9aa4bf1074a5650c5a18a543a1e6c3cd24be506aaeac01908165532acfc4110a8a5584855557989e6506aabac22704424282ab8d46f01514926924958aaad70884b6e5563a6c62f2a147c141051d54d60988702aa4b46a4ac553f180364fc2a8ccf9f02824192a7ec63b06c21d42a7dc2d505ad33f623a8cfca9af35146a494d6a9eb0d7c1274d498ec63522a6bc75b19e535263b48d48a98f1d7467554c38eb61d8467654b784ce0bbcb424ed780363b5c03454138036))) (q (ReplayFast.packedGroup 6 0x30225c6cb3f0b322e5a5aec0e107c52cb63ad84e895432ed42ca8b46820b2a840824af58b3225a2302cc2d1a8635022cec2eb053a0e9c5799628893712b425589e884270754b144211895a12ac559410185d60d4410883910456040474a82412d4904061a882110142126c0ae83510422571430281010f360bac0528391014208ac2ce81b50a6203a45368213273e09b4520c6c30d92290256bced11dd62b5c71a421387fe084cb148045051518161758351055a028424d829d260a58a49ce8894820302941a8821105d60e44050849b0202181436286c305961b242ce95332b8a29b457a865d0bd21e740ae8615256a4e941fb9629006a01345c78cfd17192bd6052835104220bac1c880a10936040430286c50d860ab4ae2872d0f3a09bc9cf815d07f64ad2302c84f256a05722cec391045606ec37c850289371674175835104220e4411582412d4a126ca99459d85d60d4410883912b8a03447bf8e952a660284a8791f504560ff42008499042e58a41378267003a1f3c2a68a6d0b3a141c3c994610c0a2bd48298dcc95eb414c6ea8db915af089c3868b5c8c0b29b41f48ecf1dc6089c38686048b3b29b436286c916561672536ca6d1c4e04746e64a6d823e048c6dc459d9ba23b3c75588c11cc5126e16582ad053a47d41fe86fb09362bd4b14868d036e07546a94211814a067c0c390db01c2025c0c8819b01a229b41088ad72c1616745968123022e3f7c8fa83fd15ea2e8cb14459d8a8a32442ce9532992315149e24b2d81c229b410882fb06ca0a8c59683310036005c7a84b2d814a067c0cd81870322436c536821115ae087c57a91f52a665a940e888e52c512bd61fe84012c52074410b4ad786a23dfc36486c32d223b3c0918a40842329b4052819f030e436c15680e10322066c1a880d109b22cb41088b2b02462b5c7bf8d7b002e4d943618123044237ec1c793a895af2cac08b8123055a025c068960b1922074457a8ba3178a0cbc5628a5b09be2b5a5d1c2ad053a06dc5d14c91ac520ff48fa8fcd08b223e25d1c21f059607545d186fb23ea2eae09e8f08974754cc8fa8d53289508461a8829d0d8a48548c586f70f0a32447bf9305041e08447a09628965b06440c383510d9237747bf4b2b96562cb45d084e517552cb626f84dd17452cae5968b2b09b62cd2536ca6d00152bd637891ff0e5929b6052819f030e436c070809706a20bac0688a6d2c163dfc7128d650a3a2bd2536c0a5033e061c86d80e105d60d440688a6d1efe38946b28e190a3a005c99f4a6d814a067c0c390db01c206440cd80d120aa0cd41c781ef28de13a4976852320ba4ccc0ea8aa514da0f840db827b0b954cce04b95d0a0bb13a429181ef043e06ec052905114862acc0e884ad051641747ce52ed9e7e42dc00b8529267d4156052819f030e436c070819103360d44128933320a241540e8822525d9436ea8795a70de254ca82ac0a520aa3cfca6a90b6a0ab14745608a4315661e442568f9ca0a3025c05296292ba223dcae98fed88de23e27ceca4b156e12a45624f41801e075408383f909321914a124f278bae4aaa71dc1d727a216149be4ce3844a338a6efc221044e42526eec0972c1611b4341843d23ea54ca648c2e7053a1b14a1295ab25a9311e175829d059e0734b144b85839a0052402c1cb29e91eb64158804866b413c19a83e90f5a3c9c00c8b8520aa432c0054b858f5a3c9c005833507d210345c28f9d26d64d325c2c7ad188e414471d8fed1bbe37743f0433580161eb4793904f003210449b383351c763fb43d6904f188e41442088f27003215146ef8ddd0a6604b43e285f324ae087c9f684452d76400c7a047ad80163244a4f9055091a529471d8fed2996219c92b9363082203843d6904f20a22e1486d93f4a93f38ec7f68c912996219c9b1949ea94b38ec7f68c912996219c9b1853320aa527e2a28f9d2a92413a82cd4df2b15324664883e91c763fb419a80e100b200bca52800a9923002c10183e9081a416471d8fed209e006c648954d01ee527c82a54a5a1564142a51c0e11c3538ee82794a320aa377c6ee800b082214ac970886710ca4d8c8ce8e3b250e173caa38f27088a3e7408784932a1e4fec04690d12c6a04c407294b1059e582c82854a38016230482743358016413c00d8335244a41529acc48726b2529a7ffc6ff2cc50cd603e800b082201fc7ff9051209e04b407090db01ee1014a4f83e9091a0dcc94a8445066a13a2a4fc5112d6210a4943821f10ce1114629947d9d7a5c5286dc02f0036324486d90589fff01fca3e87ad876a413c00d85450a661eb407b8c9120b2080c7ff547da1560fa23d6c00b0822006cb748f9d28fa415408c87aca8fb104420295a706e61c841f484e90a2e4a0c10f9714a8f32bcc00a54498052546a42ac01b10aa388271dc00b2742415471d8131026a5122209c41329215126a878f9c988f002c45b8f27188e002a9fac40501ed4d9eaa69054a60717a41178c9b0c3e18842b585630c121bc4982868d0936100a976d1ff01ed473600c9449257946be36a91d30d4a186a86ed501023e4bb2851c13b24bd4286208884323d646748d488692962562c26e8428810f002c85090a3004e00a4a6588652352021ca9c90b0a147009c85250a1804e42b284ec1d5002942661899366a1231bcc3a750878896) (q (ReplayFast.packedGroup 6 0x2cc619d8bbb0d322ee45bc8b31177a04fc0d88b44827f1b8c14b813e96b70e2c080821496972dec5df831916b52cb634a869b177d2c261718c66949328fca3795ba860311ec524413f838a1af41719605117620a446a881f060204fc39d4ad797262e5a522ca4514921664519484181422102564c19f2ce5234e4698d6a95732e345c84841820212741aa960c82f312741aa8101021e58340bc43859082344a0bcc385008a067c1cb879307160404052817894a7350c4274179821e4d2c0bc821c8b3b0fbc7f54385821e12741aa838b020202941c2960d0b3a4d2a427c2ad012e0a74b1496ad07fa0ffcae98bc48423043c1088f9c8c0b3c2408b8f3e89ff048c19a438582022ed41c5849d06aa066c1c3860528de043cb0680a5070a13fcae9867714a6213c55c8ac9243e1a0c376841f08d12b2655b8abf88f62b4a55ccab906362a2c23d8a90957312ac2748faf0ece03b45484a53a8de2a345618ac71482140424b921f158a0c6c5964a4187f6087233bc3ef07e614021c2c10f2c1a1bbc1c291810cee1a0c3948a41151a2acc52a8ac501da12b418d8fae9483213c26f8ad508f62ae2427ca51099f11ec52c4385870a133c52e84db14a51bbe7ef83e88c9313a41f485170015181608780a50b3b3e9c10e44cf89ba137c55f449d8716011408080a505d60e447bf819f0336061c0c8960d043a29047d384ce8717011408080a505d60d4c1c8819f0336061c0c883531efe5834b428a41099e13447d3884f0f2215e412741d186a607447bf414380661084b374045828602842ce946f008a12741c54045808a2e3c0508143014a28fa24ec14301421274022847b0c0a12740a180a12312290a302c0531485127617580a502860284156849d0dde01122cec2eb014a050c05082ad093a01141c78d16893b24acae9892d08e211bc49b8d9712610e2e022838b033629221c5c2eb01d2014c5244143893a0e2c0a180450c0a354c1c1819b012e038469f859d0c9238d408b8daa8c933dfc62396c7051516760a1810115ad158608e81171f190e2e080838b04de050c10a44cf899e2d2c71344cf8246045c6d3438b83fa043c022810107161ad42dd85670ac20b1c33d86c50b3a133c396879d0c925714b068a6d007e2c22536ce1302463982267c2eb03fa0e2c35a85610b3a19ec04b8567021e011405284d10e4e0e3c2678ac90029133e1f883fd099d1676163810f008a0294175819f1a865714b14879314da0fc41fe84d48ac307f41c586b50ac2050c0878045014a0a742ce87bf17560a2c1a98f7f03a258a41f89305099e135438c8b6e8b3b07f42ce8bab8202050c6ea459d812e050c087804502020a2c1a9859d1ba203841ed438b8376050e0878045014a09cc13d838b033e0e0c0db8bab09a22d7407095f51d0e0f6c0a18f7e97570e2c08081871b9a038410f80d11756048c08c813d1e012eae1c58101030e3734070821f01a2374c08b8baa9ba704f479f4dcd821e58321c5c38b07e201141758d17ac522b2602680e88717043c052838b093a4d2c26a83fd0716043c02280a505d61344377cd432c5112760878101012e2b221c5c10f02021ac41188097071648e4085849d0e590e2e0878d17046206dc358827b04e61814052829d1aa64d2c74384cf1f4e0ff437787bf0e4e152c109838a9a2f01141758d430f2658a432495c507ee0ff4ae983571bb90116080804504f62b5e1378214959358340c38ac882f30fd40bc4abb946a28e418c8a4a8ba31744549831714e11746197831b14cd04169b7800a808b0ab40808c9b008a066c1c7946f0ba2040405081872c1a0e0c04b8605020a1cac55d826304ce345c7bf8ed11b56046456b4d1783a206ecb56856c957704049734105808a0404050819f014a04122e8c1fd0ba617440db8d1705150e165638abb09ca2952022c2eb008a03a2082cfa72c2101166e681050202025c05080a5159215241758dd303f6025c14e970d070a174c2e885611a2e1efc1458045002a0fdc1f893052ba6133c26a87930dd63776282853e9ba71b64afa879909a10e160fd970d053a09e40db8f3d0ba60e1436c4dcd8202326a6a9cd531f6604747cb4d53822e04448044ba39f86045c85647dd8d861b143ce43d387a64d7c07b43d38e121c1c8834105820a0f4cae283530202354cb8c43d3ab8a0d4c0808ba2820b0bac08281fb01d104161c282eb012e0284302810101a2373436486c72e1a3b446e980e907a6041474885211b56528400187dc9b9b0a741c281012932373479e4dd584da0852302c5912bb218126e8c10526952dc65cc8b7106322d42302c1010c0a37361368d5384f2085267ec5850bc610845da864697672ee45d98b4495930d5467e460582021814564827b04292cae27f8b2b07d12e4e59f85971725350e0268c2c9a8313542a04bc588861bf43464bb58d8a0d5c7bf4ac98c0a2f141458bb5036e2b22565c0972d5a58a41d3858a8c0b18145e2826f1a2e298c2cb8aca9a2f0d4c36381d31efd1816302826f159933f608281548c0b04043028214992318342034c2d833e03a2302cbc5176a06dc13d8a0f2b0218141099629079301341e48034978b06d413f828115922ed608096e104ce2e8e13982149083210468b4b8f80a6462257acaf514392cde5c78b3b16920c6459b4b8f89fe3f7c5e2832f062e) (ReplayFast.packedGroup 6 0x16444d88c0905a61d6429b8c0512ae1df460585111aee498c6884957853e1d646e78c06894b0a7c4ab84ab094a53b24d8c2d30eb21ddc3c48a8a913f47b444f89b1148a294c0054a8b9816301c5e38d1094a70a7c14e8a53061a45ba529c29f053a2ce41848b3a948b1a1433c800b113604b439649b1913e37141b6800a913f002c39d889f136229063cb8789182926c639d91ed048a198c44f85910d0a19e414f829d03022cf460a8c130f1e1cb460884c908f6303a0c0c759057a0acc14f829d0f0a1e443cd8391186e30245fe8c3318560c4c6ff8b491176060446a95df1785227e15e82b3113e1e5c3cd8391053e0a744d88bf317ee2fec18d8b390902064457649b1862a0cb46028c07167606442408aee913f0a7c14e8bf5062a300244dc29f053a4bfc420c29f053a0c3c1908bf28e77091433285f51bae3b146f882bd05660a7c14e91950726002c308836f17ea300418a8c14848b091439d82a11082360444d88df1d01226e14e8029082e468c98b87d10fae07643f3936324de4a7c75b825d037a019c005854d064e181a39dc2450e7621047578d8123a235c2420cd8124f909164208eb70e7609146f88e010822177c6f1484f8a9a56a2420c5f50ca2375c6f847e7853a076491381b88e771954326873b0ca63adc3f38df11d8a35c400b92bd003e1f0c8ce8841281e2e0a420c29f267201c23f3c29f259208cc3f38d8908224a6c21747e7a57a1f0c8ce92c48e77193475b86530caa080cad4854d2a7a1644313829f0fce4ce439d47e79bd637c46da8de28e771cec42087e71c2e36d470748419de25afc73c47e78e0e0dbc44d86068e773a04762800b23461c1c44f87d08db32a141848a9287671f2c1d99297088a59f4303467789f20d8c06587530d0611b2268c01f082210ac267d52d030e44e443281c505c246740f3806f0ff210f61a580b5103d0f2666380ed17cd0ece00d925907650e2e37e9304870b0d4c137839884270d1417e421186ae1d4a0e6c6f52375061e20894e282f304d46d2413f83e206ea080c26f28a5012e1f883ff0c4501167478677214e140201ac04505d600d41618391033e066c02581cd20a1012e1758045006a0a74025809705860e4407083930f22066c1658901002a2bcc1ed8aaa81d311ec481404b80960bac022803505860e440c881870336067c1c98101014a134407487972c1a04fc1088a8f06363ebc0768a56827f0bac0228035058603a41c9879705d6011401a82c30722066c56740e981d204fc1758045006a0b0c1c8819b02022a441758045006a0b0c1c8819b033e040423d8a8c827f03a41758045006a0b0c1c8819f00960e4c3ac8187033605e4256869b063604fc46887e704250bfe1a382fe8427058409280ed099e29520bcc2eb008a00d416183910336067c56280e9008a0bac01a82c30722066c55f40e985d6011401a82c30722066c0528ab705d6011401a82c3072206440cf80a509a2066c559804b05d6011401a82c3072206440c38101014a12ac0748bdf198203b418d960d1f5d03a602584ab05d6011401a82c307261d641c881870202029434880e902f2165c109831b066a07840708f3e842702944d88213197d05e60cd81788603137c1a7873a82f31d6425586912c0a22f443f8a8b027f0c6cb0440e99782300c1a380ed06361b8c64196088097012c022803505d60b0c1c8819b0322067c05283011485012e1758045006a0b0c1c983910322066c3cb8a46806b04fc2c895d9027e028404b8179008a012c01a83f1002a05e404b80a1027e0114025838501d20f2455c438585d602940808179012e028409f8385008a012c01a838b0d6a06dc2c48d4309a2324421e4589967e2dc45af8b5104a60cd2025c59123de012c02b849d9252005201ac13f014205e40228035157229141c3c0530db103a60748aa1175d03a60748b410b262d0a074c5970b322eb201ac84101420e140528045070e2b24268813f0b22025c0bc849d06aa0b1c5da8101036e03a42c4884f009a00d41e38b2b16962cdc2cb8b77176e0c645ab484f814a213a51fc3f725c91b660cd80828b13485c1d3939081d31ad40db8045070e2b241c2813f0b2202840bc8ad72436508cacc839701c203a21c3c13f014205e41c583870d6a10f21c3c13f2b020e1409f8591093a0b1c5da8045020202941758a530f3a2d741cb4385871605e4050813f0d6201141c3843d0b1216448f7804b00ae2b2c1c24589871605e4050813f0d620e1c21e9581171e291a21ec591036a2ecc90b85470b1233f490d4387808a04fc2c880a102f21e441cb83870c1619a21c3c59105d6038410683e3157104fe175813f0d620e1c3c686d8870f011409f843d014205e424e82c7053a0e1c52092a900fe029451f4a498ace172a520c045027e10f41c380a102f202941cb819b147f290c23d8a3e887b067c3c98396870f05e40508ba902f20284080838b027e08540528301033656dc3c88bb886030c0451f413f82022ed41c5849d027e025c07480a5058e213c017843c81d302840528179093a0bac0749189070e292221ec2ad014a0b1c14e843d043a4cec2008442887b0d54ae18ee9087a2904280413f96b602840bc849d06aa0e2c5da80450202067c56483970eb21e645b080a5067606dc5dd8b3116ea2cbc5d88b9f175e2cb409f81b11681)))) (q (q (ReplayFast.packedGroup 6 0x2bea548ca911f122adc1108f8a9567006c5594ad780322b5a576c01f18912b5e8e39428956f2adc7c84acb856a093a2c2c0330b0a0f4255bcab71f2e2a447c48acb1f32587c7c64acb95963e3c1d38f8d00365684206840f1f2a3e6c95d92251f252b2eb5f8f8c956f2adc7c64abfac2a019a55bcab71f1e5afc7c84ab7956e080c63d8a9100fd2ade77e801721c63e42559cc772af92a862a6942e8e17007c3854a919f1a006c5488efd250a3e42548caa11f1a3e4400b8ab700ca4d8c43395231f361f1c8f58ab3080a2a447c94ab79f2254e47cd8ab71f322ae6a918865233a519255bc2271f152ace75883b095232a447c84aa19f32009c7c645fb890e046428e83a10852219c9b188751046019c2fd94a69527006c08c848710ed2a46208851d0852219c9b193f70246005caa690009517108c327930a95030a541a091a712d5294e3ba9528948b0bcc36b4a4185e61e6498649b186ae4d5a454c173095622a468a496f86be4f5a4b5c69d06420a9a4adc6a91e91255e060803491a71a845c581e89197424491b8620913f0fac2849550897b013c34484bd1cad226e2c8817690c3130c22a484f89821152344c84f0d12013a427c027009d2106626804e8d13356475b4679a33e4c3a268c74326110f1e0ca8cf28527044409a8a30809f0f1c0278df11aba37ac6eb85f51a9a0a4c6f188410b22006426843c79c16013c03e8df10822357400f8861009203c433c806f02621a246c7934d1bfa213c299848d09fa0f1c55546899be2012477c884e8cf3007c3e887d326c649cc95e92b3043e0764b84404f9be2375c44d8e011bc617d407886890cf215442b6963b141a344c02792a491370a7410181b9043e378cad4854d1be2012494e8349088a043c76b486191360fec15f82bd053e227c6f5842110c1227e6ae8df1113e3bb46fe489f87f60afc15e829f0846218244dc3fb053e1f8c6f5821d1be208cc749821f253622da430c24f0439213e6fc8de3262a043c9684841857e0acc106963a90730afc159820d2e1103c641c8ef701e120e6078821f053e20e2418cdd71d011f9e7c1966281e320c4078473b96224af2078c7e71ae203c414f829d04564bac6ac961104d63adc2ea873b038120e6b84826b042920c662680f08fcf12f4078473b8a9a5362389d1f926aa1d7c3b4876b1a750df600d8eac848b08e420e931681e30df46f882451d7e03c40ec8239083a4c5c00f80291ae21f8c74046858c221d6c4e8437d81e207641228dd70bea198c2e2820306fa138c6f18e73081e08e400f931686fb0afc15e824f1b0e357411c837d1c79138e00c917e894b103c2eb936d233a08e48d991b700e60974a6786e10686433c27195dd19290df611c8dd7053e467443091b725ae5aa400e8d6d0ade08741fd83d0855f0dbc12e415b805250ca078c15b01e2091415f82bd055e3afc2528d7106fa3a7c389824f0d0a395a389c7e70cc51a16ad482451d7e08e434282bd0a9a16d438986590c1e182c3a88ec5187630fc3ad8c3c8e2710741cf8eb70bae521c44c88a110424ba42438da321be557c6e244a583c23abcad4854d0ace3adca4388990947467458b437d9cae0a7c91c8da30036364403284450f924a743f98dc5001604d440742af848a0124157812d048a01241a4829d054202bc222837d1b22359a1becd91282239ca157c2bf057a0acc16082af25a2043c7d88e2486930a7415091bc855f0abc6eb8ed90e1a048c03387cb252e213c30342af9bae4b44087884f20d9056e1228e091be2375c2eb84a3252e21b4a918df081e303c40ad8334830320ec1be415b848a03c46f88dd70bea198c2c8873b0d0a19e40ad82af1bf21cb43868180855f37c4096804881e31cec122889f1bae17d433180f106920aba0c0c89b1482060460a4349821e0afc15e824f1b620d22251c84f0c010d266eb80670f964a5c94f860310820982157c10f19ce3902078c5911bae09140ad80f10bae39020adc29f053a294c59e87970302056c18a831b1671056e14f829d17e60cb459d40f18b221d6414f829d01e2056c6008bf316761e143cb87910f36302c6038c09180a1b8434b8dff095657920adc0f10b22375c3ac84a50e2620e42518831055e0d240ad8c130f0a30d241cc7590dfe1e443bb87890c06256c60b8c131132356c6ff8bd111a520c607884a50e2620c49048c1490631e148669209186d128e3ac87970efa1e5460b8c111072128c46547138b221d644168831117e23446ff883918261e4438948398eb21e5c3ca8a411822147454047138eb2304c5a38c330f362a042558c28894b1d6414e8bf516721e143cb87910f362ffc5fd8bfd17ee1b9c1a4869109560bf46cf871281e301240b08759053e0a741b280f117e60cf42528bfd0dc60bf441588d710760dec9018bfb0efa1e545ff8bf70a2235da252c33d0eb21e3c3bb878917ee2ffc5fd82df06f620e4251c8d50a2235aa078c591009205846eb875905a6129419e837b107a20e441d88bf1052235443f8dff01e21bfc3bb87890c0625ac61a88991ab62f446b540f19bae1d6412282bf057a0acc1608e41081e128c7128a8122ce25bc5a48d9501e2544a251d20912de2d2461995130f2a128c61544a58b2201240b08245057e0af415982c1053e2cec4d88c0912ae3904712840f0949255e14f804902c2) (q (ReplayFast.packedGroup 6 0x48e749958c221e2439548d18dd61a943ba8726904f0bbc140926890371d6c3709530901b166458447b58f220b9c3a8c26f2d091cb60cd92fa85d71bc43964159932e1da44ca406183fe018417581b8812300ac04840bf817e0d8c27a8159242a48e429e40c3818602fc28247158d3a0a9ca888c668deb04b483e4633ac0222ea18fd5f1105906060c1807e8133347c04c8c971a1e18cc687847b014a33fa04ccd1f1a1e026423d8cfe8133347c6878ce10eda1204587831f0d2e0b7c04c80a3054e2e6c40a81730301026668f8ce11a1e1204587831f0d2e0b7c1538815107602640b980a3173502666708481161e0c7c3b682df06f60cec19f833d18fe32f414f809905ea308c107825918c50c7e18f8b9b090211ec58780a319fd1bce1778273072518ce2408b0e89ef064497d44ab85de09cc1c8409993ca11ec240847519fe2c3c6838d510d920264a3c44998d4e439221ed38900cd0f26af781250fca20ba189caf307a90516076814485af03b437940d98d420b5a05cc19b235900e614283570f0a2ec410f83652b6e0e4cae691a524b605840d0819b03160b4424c86330dbe1bac57e86bf017200e43a880d9190a2dcc6028b0119920a540e3832d2bfa0cd4409843d0016493412e40d981b2120456d40d989022b9c57c40398d7e32245828c07198e2f545bd8cd1052a071c05a869d09560cb4afe83351026206c3db843d0f6a234412e80d90e2a203401c956281732bf4319828506ae1e145d891a524b656dc0cd818b09320e4c16881a12b9a02e41898b0310b50c4e37a86eb0dbe058426c87490d7e042433286670bea183c309859109a60c4c5a38b33175e2db457281c70a861a84413888b0aad0c4e18984f717ce0f2459086f3816a0512189c31b062632aa27bc4e900162b8429180ed17d22f3c5f686a1213236a438a40b995fa0a141ab8785234a2ec41c982b70c661bd437986eb0dbe1a0c92d95b70336062c24c82b903422c0c42d8b6b09b21264084816109a62c1c27b824f163a2b7c57f84e9066a02e4574876715d502e600580ed028a3edc57080b927152bfe18d831315fd2b86274800b0a463eba56fcadf08ea2b8258ecb1d09022c8a413c0b5104d2c8e23c8ba0963b2c743f4848108f22f8258ec1c7039212045f84b0789fa100c1d3846895fb0a141ab8785234a2ec492d95b70336062c24c8afd160718ec9644afd850a0d5c3c28bb12b9a469492d95b70342066c0c5839309320adc31986810dea1bcc5db8b030dd6216c26c824f15fa2c1c58e84e91a62002a57ecbcd15fa2fe258ecb0709d22e9458e876716452e962408be3184a32045da8ba4977b120448c4bb78c6a30742c783a7083e100c5b5c6130cc92c1e1898315176d2b9e5b58b068ea32f545e9848115cd18ce142878506ae2ec48d2925b2b6e066ca7e8751031612643194b6b8ece0cb427446338c66087257ecc7519462dac57e8bb5838a1fa2581cb031996120466144998dee48548c587512582126400780130c72184c0de866900fa16dc02f4bb185ce0e4a06dc0db00692de62db83d896ef4994ad941d38c82074c3234acbad5a162a43ec5e30c9a1902228c45108a64d0a335c6591ee515760d982168ab31564335855c8f672de45bb41ad835a3c1a3b7cacb23fd1d5e2a88ef28a8f006c5e541ad835a2a4408e8f00897304ec527426598a64f620d6c1ad1e12048c78041ad821e2ec4786887d1dfe06b45da8f0e835b3c3443e8eff1aae355420284b91e2614dc1c792952cc219746f4958f0e420fe4200848d09221efc2a387b30eae191413281ac89733c3443e8eff0eb21b3425c84452c363c0c1f18d1b00360ebc32891eb289e3c4225ccf0d10fa3bfc294840506e63c2cac4886710da495c43884b91e06006c1188d2089733c343668759080a1bfc391876f0daa1cd478886510bc6346c69983e1097202f243ec87d1e1e587c781487d977e101478192bf2d623644283887d1e152ec66ab8d55021e2ec45628f131e062ef477f8529257e2efe1108f00977b226c7814bb19e1e2ec477f8bb5807e3c0a5d8cf0f044a439c7814b9f9a6634d43b48ce8958b4a5432c8b9e8eaf14dc3d187b30ead2b0e5628ac30ed22a5a5d6c51117512eae11295a0975349fc5e54b9fa01e37a2004d19d0bae208400491b69727219c5c8c21f18a52e3e94581a6971b34ec69e876919dd2e2e328952a97070ae415a815c96f32de462d875b18b12de63b1875f18dd2dde6398c5d0ed231c25bac35106a64b225b8c2e705de06f25b7c3ff06a20d4c10e4b61803201aa5afc07f11e52d6e1ff83ab07520fdc2b485a51c5a1a325abd21f037d2d2e38b871d26092d2616182b504191fae0e48629110505161a39267028a1fac4174b45838a095c0f34b43800253c244cc225290e2264450919d25d246dc0008bca968304ac249950f21a20572275c4eb04661cc43234b3f805e0f5c02f4b3d845a3bbc8df4b3b8c12188259cc7810ea12cde37182fe9597072c565820c966307848bf4b2f908647ac5eb88690a0e109a596c2392a412bbe5778b2b844a2c4611080f695f7340485e4aef84422bbc800800b00363262577c21f04422bbc802800b1abe4002577c4050bd24654311861f0e361c8c6dc9305042e326c3048303092646fc5778f17265a06fa577c63d201a50f40054ab78a62) (ReplayFast.packedGroup 6 0x304c4bc87691309304e1d583a9182a26ec4e8831d0ec626a46098a26982b0eac1d4832b064a1d6c4cd89ad13a6304e35a920c981f303c4c14c1197d2302c2cb8c0e978b2f144b84c0f94460c944e74c0b874e42942b990b098132ff4602860b0c1e0e9c48683ab17ea161ca2983a304d609bcaa18bb4980b30145fe4c0784e2514a602c7cf180709aca294c0198020f644ed4c01874e16541ec895e97ff164c4f04bfd84a212f41f8890d17ea2ff41fb930297fb0e9c1d585871ca6399cb478e7497f7352c0dc4bf9943a28545fbc59712d11b5e1ff83f1247a1b5c353861a97eb243432883a707b2277a5dacbb514312fa64c1897f0b2e254a58ec3ff074e43bc87d94cb163a21925e9c75f139d2f164ae876912d92ed650b876913912ebe4df89e10ed2278a486c65b07460ffc1fe83f7121a0aec16386c30d8a15e473a8a21143a1cd43b087631cc6280c4e692b7031e0e525c5c27912012d7e50f8a1d0ed22732597cb2f1405243632d83ff07e224341e74b33920a065c5034b2f943e1d9c50e4b018a0e4a02486c251097a2432570ca210ec62872486c90d07fe08b410d490d8cb60fc41d486f124864f22467ca210ebe287a1efc1191f510e8e1ef890d0746407c1d384e9023a2b8488043df921a233c1ef8b3307462cba1efc3df121a2f4c1d18b010cb6132c0418bb511d52c061ef83ff17a60fc4a0243df80360f7c1d18b3315b62c04a699034965f457c7c2937b20950f7e59783df13bd2cbe1ef8177074e24344678b3307562cbc328858713ba15cc8b08cad1f0d2cbe8af8cad1f090f7e1d3890d07bd233e599890d07462cbc80f8f59002e2d7c467806496bf089c2744b2f804e132c1128bd3121a0e8c5974b33874e43d45af8b3322822ebc01384ca96670e9c1d1902916020e9c87a801b074640a474d8e9907fe0fc41d583f716664d8489994ff263244aa5afcb5f09960e9c87a8b8b004e45025c5cb5f09960ffc1f88d9296bf0e9c1d18b5f20512cbe04188ea921b0e8c1d3890d20522cbc5804b33874e43d400d8bd307fe0fc43118b8b0a9a450cb1c912a965f0e9c48690f500360e8c8148e9b1d322f4c1ff83f107560fdc8958021244a4b84899886726c2314a580cadb09962f4c1d18bf509d124365e983a3074e2c0400d8b2f206a3b1448684cb02ee2ccc2c894a107b23f745e2897a921b2c045e98013176a25ec4758d9100a6111448680ad08fe51bc4c14b2f96022f4c2058b2f15b625ec47596ff00a62432597c40b16020e8c00d954d00920ff41fb83a702ee00842c883d917d227845fb8dd9207e00a4597951b076241342a686511e892fde205801b2b4a14ac4338865250e495c8d484710762164c1db4b0187460ff41fb901f2202102c295842910ca46745a694b10cde444c0988fc91602543c2a04bf5872e3b825f9c9e117e311d44eb4bed922212044f04be98022475c8f0805e97cf0ea41d38903090211d447095c311f12f8e00880132ba12f86014885497bf005c9474bd582ee44625e9cbd3043e2f545af822b09952f561d183a720525afc80f4bd3a2020e8c81a8b5f099608c40104b5f89d20e8c128836d072e2d7a5e3c99b062a26b2597c3a3074e40a41fe83f721422cbc822431986320c2c1878984863325e418c89d092eb25d44bc8311133525d6185830912e92efe23c89c28bff597445643a3977e0ffc1d385ff00ee2f4c2088bc71eca4dac1d14bc797a60e9c5df85ff00ee2f1c0bb859107ba0084014951b195a3e1c32889de97a70e9c5df85ff00ee2f1c0bb859107ba008400d83ff07ee44ac7b8823117a650a46a3895f0f7645841418c7697a7164400d81d9037206ec457854d13c20ec42cb93e4979b43048618595292117fe5e68bc717a617fc20b801b2a9517fe5e38bcd17a645f40878bd5002617fa5e9cbcd178e2f4c087812d1f5a45325e9cbd317ab4a845df4bcd977e01f40708bcd17a72f1c00980ab088a2b6c6c84bcd874e44ac5e3810f24012f1e5e68bc7177e01f473e8e792202004c070947f260a51dc2748adb1f922f3e08b8abe979b2f1c26583a721ea44040878bcd0006049c0968fc915b6442c03387c3233a46648d192d7281a08cc965911e979b0e9c87a80630f8646748d1823323fe338ca694bc7a2020e9c87a8bbf00ee3d641ff83f1178e44746c98bcc978f44045df80771eb20e9c87a8bc7179b4464a8e9539223d2f1e88083a721ea2efc03b8f59002e094473d8e7707fe16447da936300ca087c113939f27f209c4b6b4bc59d920ffc1f883a907ee087c9cf961126060c14135859f03752efe5df8bc3874e2f061ed88f4977f502c00880e127bd2ede1d383d8976b094456d4bafa27e587c8a0470b83c21c2a5d2c9d113520c244dd4ba193ae574c4884b9b93d227bc5bdc3a9074e120423a89132b86279a074c0e92ba12dce1d4801301c24bca5b6c01b04424f2c0324b6b924e26b418d89d0968f03ac17d918b01e604c496c4b3380424402591c2b924b92c8601793ac963b4674a004b0f8926044a584c53310892c1e26680a709a52c16058969d01512c0e00c8e289603566c75342a1854202542cf4aff871e01ea57ec1d3242e190257cc6c70d86307a575c78d1489125e24b859e95d346543df4ae7903a4fda570cf59117243d256fc47f15592b6e27482210995091611282450472))) (q (ReplayFast.packedGroup 6 0x11c44f945558ace06f212fc68504be0b4635286c307fe0fc41d583a907ee004c8d8946f24da0acc9b084550159097e16886850b7a097c24c85f507460ffc1f883ab07520e9c5708973240e461c1b0861f0b9654a410781b10aaa1db450184f113ee11c442789ec8aab283c50b89b9134e150c16983090d4215524b9c3a304be0b445708c3d12e625b42e289e092e71d8c4b985c513c930f61ff83f10c3e316450e4ae185a21a141d1860b15c21a1430b825f0aca0ffc1d583a9241a086a168c2d104be25744e685c5137d213e357884e8d0b0b4412f83a30d0a30f4611cb5f0b8a2eba3a3ca250ebe288a342c2d104be0e8c5e289690b82257a2dec2d104be16f44ae83ff042e0874342861112d11a161d18c23231625a432695648b7b097c1ff83ab07ee593c10e86850d86170c2de8c3d28861bc43a3468587fe087410b82d104be0e8c62686852316559432689cc8d0b273c4e986851399313612f83ff042e0e8c6268c59144a28743af8611144531663b48763144e18445104c4d87fe08741fb918b2aca193432285b313bd31261d1888b0ed21d7c6be8a24988f0e8c4e889cf0eb61d9c4e98d7d138930f61ff83f10b8616f430d4c339866413c1ba900098670dbc1b88fee980b01f460249618ed2240a168c10107fe0b4417786d685a30b444b486110c1606ea485cdd71cad1ae602c83da85a3097c08083a312e225a432682d112da1d6c3b3897312c60d5c3aa84f112c249e4178847912150b4608082f316ad097e168825f0932040483383a3215a0dbc4b482ef13990b466198c3d05a2012c35c8c3f9a96550a35cc3a309320404833825f0d722f141748bd3133625e419590ac8f6f11c44e047b5832e240a35ccbd313a10b4661e825f05a21ed424c810120ce17d41d1860f0f6e0bdc1748bb50d72288c4e88a1113521a5c1b785430aa91ae612f8c3d0c1e1edc17b83a30d72222c4e789558ece2712445c7690ed6281235cc3a3187a097c30787b705ee0ba424c810120ce1ae44454709923a1da448746b987560ea41b78709139e266c882875b065a0c544e98927135a130c35c920c9117126485647b784be0b443da84990202419c2fa83a312ce2f144ae897112ca22bc1b785430d3225542aac55511161edc1534c3d84be0e8c17982ef12da30cc4b8875b12e630f401c88e8987b097c61dc2ef16df0b9c0dc425f84be2dbc619c6110c1612647328e6707ee0fc41d583ff26c206fc64d8c018de2487a5b7c3a30932040483390ad06de2dbc4e64bf588e2270a36bd68514260e4a12fc3a304be1b5c5b78b5e84bf1ed46008bf5182a30045fa84990202419c1d1825f0c7630cc80c8bd313a212641d183ff002608748c59215215a4e1c384910498670e8c1ba88f3181226fa12fc49917ea43ec3da8101074628fc11983a721de419c01495af0fae4a7c5e9825e985752dc8ff4c018932040483383a316de25745e9c36f21592dbe0808b5796de0e4a509c35104391ed61d583a70b160b0c15b856f0932040483383a3215a0e4c1b78c32893316445e98c01093230ac308860b0f6a0eac1d38a17248e06ea3dacc011856182c30880f117a6164408083ff07e20eac1fb8a130b321ed436286eb26c22d5a61ac6350b0d1ed63058611074630d43b18c3318761ed451f86668f6b1ed40df4c3b87560e9c2c58c37856e479a61ac3ab074e286c923897298670eac1d389c9248e2572509c60b07460eac1d38a0b0b0e162c31a82b70586284c1c98763138d30ae24c8c0117a6164408083a307560e9c61581d91866161c2c586370c6a30d460183dd186e1664508875b142530de16182b7074600445118a250ebe1d744e78a050732068471d4c3587fe0e9c2c883ab17a6300424c8c2b1866161c31b860f042d30ce1d38a170b32282c5bc89dc985712646008bd30b2204041d18c2b142e2ed450c89670eb61d9c1778a1b140249a40d088fe98570eac1d3858707560e9c923863512da25c43ad8972893316441d583a70932162c15b9234984725c43af89728933164460084990c22182c90881ba893316445e983a31432126450d875f23ca272224ccbd3143230042c883ff07e2308c4e484990c4600e447f4c2387460ea41d3876b1402475cb0d891913d611cc4fa8c1189e21192600c59117a60eac1d38a150b160adc36b8c0097ef2fdc50e4bd397a616441ff83f1235e304260bc59512d130465e98c01943a1b341d14bd38b220e8c0788bd31802305c02581bf24221ac46118c251822164c3b18a1318531b143759304984b273c2c989c6984730042c8856f020230543334c1798022f4c2b7859102020e8c3088c110b2628443b48667182a271a608cc0117a616446088bff1812240a4b5c2d312d53056a5b91a5147d2ffe5ff89da982357e4600cbd30b220e9c6004bd38b2204045e98666981f014c0564bfd8b2e27825e9cbd323fd129e253893097a72ff430781b92a86182c08083a30c762f4c173968497a72f142cb8a2317a628925fecbfd1a96182c1d18c0f1822241c482875b120530462c883a31812300a607c63b23fd30261d3805507b9301648289030ed223ca601c9e113c61d6c4f24bfd8b222fd6080866693130e9c72985731ce924360ac898882032ff46018c0917fa3014305860f074e24341d58bf50b0e0e8caa18101178a30448568319181e) (q (ReplayFast.packedGroup 6 0xff41f885c7099a1aa4a37926b0379171e03682d107a6242400984c30b8e22bc4c345c78b8e4d42393c06d05a20e8c5af872728de24f2393c8af2bcd156616883d3121201b426384c9138a27044e6806d0ab211ec4e7921122f51566036855908f6273a2acc5c1137d0b461e9890900da012c1d183ab05a2131c3568727138a15b437589d30ec227342da89ce85a301b402583a3075615645af86a705a215b22acc06d00960e8c16889d103ba1c1c1d590ad0ada1a9c36689ce87a7156403683d3124227422e3c5c7137d0f4e1d1804b07a524f61d182d1137e171c0de45598746012c1e98558925b477c4ef47fd87520e9c608455992421564484806d07462d7c18c893d125a30ca18cc3a314461d8c513806d16be0ffc5994133930a0e8c5118763144e1b1416f86bb00da2d7c0788bd3140e012c1d583a912e206ec0dc82590d6a15b4982920d0b22168436f89bb176a0a5c19e8319038e079c3fc87fd1052207c41e926704260ddc48681330c7635f44a74b33842e0ffca7e86f7043524f65e98b32925b09f4482455992421562492c6a908a9156602583ab124a1a9c2ac856c924b51bc491c1bd23be278a490c04b0e5524264908923121251bc49b492180260a8c0548909126e475c7a486a7126a170c0de4909924201b4493804b07461da43b68763127224c449e95370d5e24ac23f89090a8224c40ce88e4924301b449383a307fa004c57a892d126e1db43b18931127a24d426086c5231e1bac078892b020e2484982918b0d62249449183091f5211fc09a890911ca0674800492d80da249c57a804b074624b4498876511a224f2496c06d124e2bd486a8909098224ac1fe83f107520e9cb5182b908d211cc4964af587460ff41f88013127213543b4893712b655c2036caf517820664009806d06ae067c9e08af51782066400983fd031e041c036918b07fe087457a8bc10332004c1fe818f020e01b48c583ff04c6086a036caf51782067c036804b07520e9c61a872b0a66130423289ed1236317623989f6986b2bd45e0806d00960e8c61a819907e20ff426a8a4118b72874510875b143d2f065e0806d00960e8c3958c3587a6287a5e0caf5025a01b44808af500da012c1d183ff07fa004c0c5819b0e0602a4a3f829d05ce2f045018935136e252c0768fc51b323ea49828707143e1baca378a210ec228725e0c35102020e4a5c5c3a3002602a4057819f12b62cba57ac3ff15ea085c036839704da240257ac39700da2e2a51fc3ff07ee15a61a9971680db01b45d1839680db01b4025856905e616a457a827b2b9a5a1451f866495eb0ffc57a856905e60ffcb42821696e31abc05745698ad20ffc57a856916e252dc5b7968496e315a41ff82168ad3012c0368569033609ec332801100fa2dd4101805f176248b40de456984f6012c332806d0ad22f041d1801100262dd448195d107261d845b889070dd6478a5e0c27b00220e9c0d08ac9289a2f022b4c27b043e01b402583a30cca30d436b8357234a18ec5d883ff07560ea40de821d0ad2483261ac1dd00220e9c0d08ac9289a241438390a50016535479c4c138c760872342c4f5242901b60368685174709ec1ff8af584de085a509c3ab074e30d2342c04b0cd201b648083ab074e1a1413c8c370b16012c57a8a1524b624d400983fd2b6e062c08383ff1746304ca5b8a1300d9304e60b8bf7141a1a9c5224af584f219a2342c04b0d0a0a14334468587fe2ca4025898119c641a4113904e893328342fe8a1e84bf2bd4506410184da4e7a025c04b02020e5c24c83a70d0a43bc025825f03b20ff41fb8013182606540c581a1020e3f0c87d88b710ca46745eb92412961304e00883a726fa51d236bc6d7182628243ad8a0698271d843b38a268daf288c512875d14090b5e4a2893113660b5c48b4685809604041ff868505ce1b5a570c3a707b525ce2e088f4809708bc12f81d91f72012c12f822f12f227340ec849907460ffc85695430376086c4e7860b05f6304a3f4c3ab074e18dc8c2455581da3ea2168c9bf111616ec5af404b893204041d1836505a2155483381ed009515662dd89e283db222c3f4404b874e04042aa905f05a2012c10f906129aa097c0ec81bd0aaa040416883ff07e2186c24c90670c9a413c16d85f503da1feca37887b12e61564508497387461da4187874706ba26e2445c5b70b6a2eba2aac3a306de0dd48008ae104be096416883a30aaa233c4b987470b82222a626cc4d144e1d945034c4d8ed61d7c504488b93c61d7c4f2455595c20b441b283a307fe0fc42aa861b0fd32d7c2dd89de8aab0b44570825f0c9a1fa4a3785548fd30e8c1ba836f04ae0d941d583a7121a461ca7e95ed176a1b7c37b84d9038e2f4c3f4888b0ed231242788903137225344fc81970176051449b47e9944624144dd8a07032e06340ce8939129e1fa448f4bd38ed61db45114ae18746097c12b82d106ca04045708c4d121a2f4c5af4c599116288c3b68a06989b475c457961b187b004c0564bd38c76199a570c3a304be0964168801312e61d1c457961b130f475c05642d1893204041d182d10d432f4c83342d184be04041d182d10d0a0a7435886a1260a1bac378898704b2413c18589b90ec626f24c3c9731306184450e49738ec631644c346a19bce0dbc709468584be15560ec85548b7b) (ReplayFast.packedGroup 6 0x2ba22dc10f002655c20f2cbb503ca1afc08783a318b21684393836516be0c9c3b483ab07521284229920d13720a5c19e8229014a247416e816f079203b44a68c4920b618ec4fc890d016e0724168c7f7105a482a114c327021e004c4d380a905a657f44098829166e25340f6c363031230ba0f2c6bf0746168462c836516be1da41d4845523ba1adc61094fd134e27e4486829505a657f419f81c91026207c05d894d02b30d8c724413388e6275a036c5c71399012e036804b0266043c00980af12b602a2085ca1f0ed6280a036d46f009704cc1d1872503ca012c036815918b226e41868013021e0ff408583a705a2429410584f513f211641f4406d8ab6012c1d1876903ca1d1c03683a716be284c5da81ed0b2628445bc8bae83db012c099872513760c343a390ac809707940098133021e0ff4392810b0e8e01b402583a307560e9c4e789ad0d760a5c0f68b5f13a22dac0ee8a130d221c043b38bb5138a155449f8c4706c619dc27a86270c76270c3a9890d0ce607242b689c7184a150c44190ef221a223c22d888683db01b42ad89ce83cb01b41d181ed139e274c3ad89d103ca132403681ed03ca273c1d189d30eb627442fb8133021e004c11441e5874601b40f689cf13a61d6c0f289d083db0e8c09987250e8e07b43b189bd061a1b3485641ed8746168403685f70266043c025801303da1caa392c133021e01b402583a30026222c2fb88d10e4a1682468c3a300da222c2fb8133021e012c00989cf13a61d6c4e887258de209dc39245f78bee4d6a445c06d07460eac1d4920d1116234462c89cf12aa2742468c133021e012c009827716e1222e099810f0e4e462a392c725015d1d1e099810f00da0e8c0ac8747139e27443ad876713a62714393918b0266043c0368747074605644e889cf0ece27143ad89d30e4e012c5af81dd0e0e0ffc2aa893f1826311a2aac55513591d1e099810f0746056462c85a10e4e462c099810f0746056462c85a10e4e01b45af801105a235f432a8c3303120634a268c0485a31d1c3b489b905a225323a3c9bb05a2253a393c3fd0026042c34281068b431d1c3b48763144d05660ac855b8ab607960258277026601b41d1872b053a1ac46148013021e0ff408581e513a626b43b089c5098202ac4e285a10ac21a860ce88f28b433ea40768111127e062480041e5853a1ac46148013021e0ff408587630bee26f4260830d01563ea416881e512a1156e099810f00da0e8c00983a7015e02a43578d51099213042ad876d0bee280c2aec6c50dd603c4982455b938611d44e244c98266043c00980af07a71abc18cc3a908a90b46186855482b304cc087806d0746004c4e78159124207b626080af074604cc03689cf02b213040258277021e004c0f680aa84ef1ac494941ed82b2043c1fe8013021626e41868fa901da25340f2c189022240020acc10f002617dc50286c50dd61c9c07893050d5e1ac4057413380da0e8c1ff83f112120f4c16881ed026605640f284c7099217dc36286eb04ee281439380f1240e4c14ace81fd125909de1d1806d12120f4c16881ed026605640f284c70bee1bac362876d140603c4982959d0b8a27620f2cb5f1846222c0de4159826607b4168806d00960e8c1ff83ab04ee15b433986ad16be0c644d38a230e8e0b4c4b58a1329fa20645da81590ffe07942ae8bc483cb07241d38257168a07945fe803707b90c6602583a303da01b413b83ab0ada1ab45af82d10ed20c64911890484ef04cc0f682d107a62424036804b074606f40df88d10b421db41d583a7248e131c2ad8a03140209dc2c986a091a304cc0df81bd03da0b441e9890907460ffc1f888d1098e13242fb8a050dd61c9ca7e8277125b30cca86935c91a304cc0de81ed037e01b402583a30b432d7c13b8668826707b416883d3121201b402583a312f22d7c0ee88d1178a168409987690e0e1d1c5098bb50d6a283c2ca90ac8d6b0eaca7b4133874607b4036804b12120f4c168897911a231645af8133125a24122d0c8d107460b440f6804b12120f4c4bc8c5900da2d7c2d086b5037624b448283a312120b440f6806d00960f4c4bc8b5f18b223442d086b5037624b44b048d180960e8c0f6806d12120f4c168897916be07740da81b106321da450785fd130516862c8804b074607b4036890907a60b444bc8b5f03ba0eac1d48bc505b623440db85a102662ed43b48701038e1d1c4c1920d04b226e40f387f910524642468cc5916be00440dd80a1125a4f7c468492d832e09f461948d1874e0f6c5d741ed809624b40f693510b6b0eac35385b50ad907b616883d31212012c1d181ed098e23442e341ed925a01b402583a30756261c0f681bc930f0e8c16888cf07a624241ff83ab07521aac906812d2c2230ca496d5f9125907b635381ed0ad925e61d184c70d6248ac2fb493d94061c9e3b68a1c8bef17dc5048763140917de3b687651449171e51087651405156e4ff876d141d15664ed8437874e17041ec42d180da0b444e383d31212012c1d1839d074e15644e886990e4e077438387010bfa17dc8528e0d1c2225e42e389cf0ece271426189c1127a06c44ae8599215a10dc4e485ab137d10de2a1855b110a002c3dc840b086e53b249ec9c707560e9c4cd81bd1b1a16b440c89c91112164c2a1855a8b8f156439382d107a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2dc4e78a2506ae042c1738393016e273c1d1822906ee2cba085c0b7139e042c18f8229016e2e2c4e7431f832a240a085c0b7139e00d4512835702164cc448e410b81a202dc4e78013120606540544035816e0e8c398810b0dae316c01a875b139e0c7c1bbc1a112050c7e1d1875b04520e5a154c31f05fd08a6142890281870b9c1a88394806b0e8c08587310dae02dc4e88a2304520aa44f8803508fe247a01ac3fd07ee067c01a80c30a7d0aa608580b713a20e8c3988c5b05520a1448242a98e620e8c0858c5b01e202dc4e882290d6e0bf436b82e705520e6217ec3ff07fa0b1c1a8838a85530684482422982160e8c3988c5b04520aa42e28c0285530e8c0858731055108a608583a30e6208a4154cbb7180508a64b8810b144626a434b82d9016e27441d1873118b60e9c2c882291422300c2d58a1907b6150c01b95450ff21fec446887b0fd622b42ab89970c4e17d413786648453042c1d1873118b616dc60141ed83420e62085c3a3017e042c0f6816513da51bc15489a90d46479496e85910452278a154c3a3021607b40b289ed0d3602fc8f292dd0b22277c114d1df0b5e0e8c50f86bd0dc226945068969142a0a5416a85430452574c4fb84350f72204c44282a70e0e155a114c445187907b650f875d1405042e05f86dd13c607b42ac80bf0dba0e8c3ae810b038727640b289d482170e8c3ae80bf05e61af41d483a713b247942c885a90b8627744af81c728de267414a82d50216275c23495d3041602cc488894105520d3c8d3410b85aa071c1d1875d13b2042c400847303ce24441288ac88217224c3f58751131502fe05b89cd086e26fa05bc3a3016e1cc43af85a1119e10dc4f140b786ca0e8c05b8a2702162d7c51181c3142202fc2c8859314262ed205fc0b7144e0e8c085836514460b7c0e18a11175e2d7c1d380bf0c7608a4486889310020f642e28b45178902fe05b8a270746042c62c836514460b7c0e18a11175e1ff44fd8b5f074e0d744dd847908e20f6c1ec891f13e200dc2d585c5014a2ed45e280bf135108a65af86270c7618d44868bb50427072444141c387460d940858baf02160e8c1b28b5f074e2de2085c0b70216278c2dd8bb6821702dc0858a1e82cb004c4ad930d03ca49ea085c0b7021617044f1410b816e22bc49140d98b82586a05fc595038e0c2406c40b787461dac0b280bf038602dc626810b29fa19cc9358212816f070c0b280bf06ee08a417e84370fd227943fe94fd0ce61b7c37b8f4924d6257c4ea89db1222275c4d789dd05b6071c34d80b70d8210d414b833d18190bf611483a307560e9c46789ed141a1ff48c3869b13be27dc50a91df0d8210d460b854328de269414a896b102620643dc88890e02155a114c3a30d4e3d240f688cf13da246c3fe8c5c8387059405f83a3038608a41bb82fd0792233c21b89e487930ffc1fb83a70ffa1a146be81590dbe116c1e485a303da191222dc3f7176e10dc2d791f68793189c4ef895f13aa276c4eb89af0c6a1a6c21a829716c6277217ed1df13ca0564339926b13bd08a61d1876b05f9084e11482128387059405f83a30ed6070c17ec10b2bf20bf4109c21313fe07b60f68c3e85fb0e8c08582298b822762109c54d22f5070e0b280bf042657e40b280bf0426070c10f8c3f064a10dc11485910b520bf44c7896505b61c54a3789a085fb1a642fe82fc86ef0ea435481e515ea115217ec95f1316277412a82db038a150ca85422982ca084c0e1821f017e30fc21b88af13b60c944f2895f1316267450982db0e2a16544ee4213817e0e8c467899312961ff44fb86c10176277c8ef896928de0b6c0e28a811349070e0b280bf086e24a40b280bf086e070c4bd83c911e907b630785b483cb0ea426189248387059405f8437032e23d209cc3ab074e27742d6895e817f0e8c3b48365126e2d7c62c85a1017e26e437b94fd0272260c3da83c9120504e61ff91aa817f02fc1d183650ed21b8c18781e50e1204e416980a1134d04e61d1845b18b20a5c1b285a103da25341a081392bda13c44fc80bb05fa20b411487f68273116c62c8193052e25341a0836516be0eac1d3890d12060f244c18255042620b4415883b06ee04e40e181c90b1e2ed209cc1390fed116e62c8193129a0d042d0836516be189c31a863b176a24340e489030792260c12a82130f5a08fa1e4c27d00fd079614b836507461da462c85a103da02fc4a6834116be0b7405a81e50fee0b4611486350c762ed40e4890c8453070c1d18b5f07560e9c2c78bb50392071c4868bc506c209ac12741ed87462d7c1d583a70d7e1b045da89f90c6a163c27882c30ea907961d18769017e25341878341105a482205fc3a30b4231641b28b5f06c6312427a8c1d0c762ed4486836309ea0e8c3b486851372312431d8c79074e19dc60e88a713f2060c05f83a30ed207241878297123a0b7405b82d082cb0e8c3b483650026043c193845b16be31642d0872702ca2474a3f80ab231605bc4dc833d03da25341b184f5183a07920f6c3a901da0f24250845482cb043c1d1845b18b21684393836516be0c9c3b483a703da25340b284c9068202946a889a7045227e414a82d32bfa26e436080bb1026205437b881f107653f41bb8235121913260b2832713de462c25689b9067a03b41e4445b821e004c22d895b28de) (q (ReplayFast.packedGroup 6 0xf622e3c3a70cb20f622c7c58f068a2f0c00980112ba20164ae9847511f1163e1a2801117860164ae980b300ba24041d3879b16f20f642c8858f11e602cc48282e3068a00445e18059120223e447e85c718da239405088ee8b8f0c9c3ac86910d9e22f443f8783120e206c23c88f711c2373c05288ee8b6b25b42c989648b530ea496145a3a4f200d22d0c3ff07e2186c0db86208b1f0d14474419f833e46b22c2c1c71e85156e00d94588ab3287c4d2832113990c061808ba48aaf1a9c008805d00b216ec1cd455587fe00441fb8013074e074c565864089f7260419589a486030c045e344f18d861b143cf44c982b227da261ca1d142a164c5064345868a2402256c1cf0b66162a236c2b90592083217ccb9b05f211fc23e8a0485f3245c17c891c870f11b448a8387122511b6236838708ee27a2236c9f308fa279a22dc7970f0a10d61e4838b886a0e2c4f9848113f110d648b891d08ea24521e4c3fd07520fdc1d3846508d2032c280439587520e9c065846c871711e423b8a04870f11cc2378916868b0d14a05438586b2326a1a6c62906990dde0e5963c86a30044009831e868b171447a431f97ce574205bc0b70072274201ac039006a289a18dc49913010b5616a88d286030c84187899885ff0cf4187837883270d240c940e38582038a17ec35705f90be623d8b7a85e30a141c341cd8d8a0732173c2f118590b961928bc885af006c1d842d18eba0c02154c26910090a563528aea84e710842c240398dfe00e2131c017103907ae20b90d6832701dc0f540e38572038a0c8c4052cc106262029658830714c427d4165845e312a0b1cef90fc1051601796b882170e84b3a40bf9d9a4f72059c905007302cc1d180bf02162cbc01c8285028900e60598039072d0516008801312061d9cae8410b828a02cc01c816305e20e1408583a718a200441ec85ab03ae0f6c029853f0752570c0788035120e1b141ab84f5217a0b3a0b1c145016600e401a816502c60e5a0b2c10b028a02cc01c8397104e00441d382850d71058e1428906828b042c1d383db028a246c0858053120105160a2803514421ff4b29415988f2246a0a2c0bf143904961ff8279042d042e4ef80bf016600e41d1810b104e300a085c03513ca049400880b30072042c178805f010223d2092cba3016502fe0598039006a0bcc05f843713ca042e934828511e902fe05982f3007200d41ca8357144102ce05f83a3016e00e44e78767138a02cc29f40ed82822a42059c0b70746273c3b389c50166266c16c8295006a274c27884f5138624fc08589ad0dc60c540768479121d042e05d80b7139e1aec1d18b5f006a274c1d583a90dee48341ae94fd0c4e18d44868bb50696072415888912a7e11c44e386b3138103b605b803513a60e8c4e78767138a13c44e184f501da028c3db40ed816e24fc4e780b313360b6434e82a9124d02ce01a80b713a60e8c1d583a928de273c3b389c50166249c085920d024a270c0a284f5127e03b40b1890f014a1eda0a2c0b7006a274c01c946f139e0e8c3b389c501661c9c0a28157127d05161d483ab006a02dc4e9810b241a00e4a3789cf07461d9c4e280b3124e0ff41f8813101da058c48780a509aa14f2092c3a9075600d405b89d302164834a3789cf07461d9c4e280b3124e0e9c2788677230224fc0768163121d042e05b803928de273c1d18767138a02cc1fe83f10d6e3502059c0b7006a274c05389c1139e1ff45fa4039816e00e4059810b138a273409282f9137e170491a4125939a243c092847d1381049606c89be821702cc05b803902ca00d44e987fd13861a844e08473121d02ce01c80b303320594009819f015502ce01c803507fa0ea41fb83a701660b1415e835706aa0d4417e8a09137a254428086ab08da26ac4fe831521b102ce059803905e60e4a059c035174628841c1803905e602cc58a8b3881670ffc9c08263043a00d45d18a2100720ff400883f700260e9c8c5921506ba052c8e59381020e09e4139819100b2277c2d783dc80730e8c01c80b3024a042c3b38035028a2f8a092c28503422cba059c0390746042c3b386bb006a02dc1d58b5f13a627140c4890f05ca064c4d68297024a311c0c1836309ea0564313863b0c6a1954328872702be19cc4868bb50ada02cc1a281c9138e0ac4448953e824b02dc08583a30ece27140c4890f024a064e01a80b713a648542788bbe83130e8c0858767016e271401a89d302c206240c98727231603b201cc3a302161d9c01a80b70072274c4e282d1242a13c44e184790d42243a168c3a302161d9c05b8039138a0b440c688f285a302dc01c83a302161d9c4e2812582c203b40cb88f281db02dc49f89ad0dc6249c5b582ff01da20b441788170fca049425689c105a2243c052899b05b257f2168c347052e00d405b89d307462d7c1688d2280730e8c085876702c200d41fe801100260b9c08781450dae2cbcae883570072062c05c897d128a041c48b832f231626cc14b86e3068e2cdc16b882d09b2348c42d8c1d0c7628040e4898c828b0e8c3b382e7021e05841fe8013031e06840cf810711ce241c4708145231623c20a2c0b506ae240414b86e306360d1c17f8145105a1364691885b183a18ec47f81c911d90b9e173819903422392173c011002624c40ca95d084530d445d8410b806a) (ReplayFast.packedGroup 6 0x1ad436180a9056a1c64a3746b5838604cc2e186b1850210d2351c2bb058e0e4a350c13301660e9c2d981c305020c6234ec0b3074e0f7432f807c8d37014c18c41c38266004c2e18655015602cc1e981c3032e06c40db87cf00fd17162e280b28387004c0e181330b86195405545c58b8a3022175c3ab0d41070e0e1878f07a61ac4263810f07fe0bac1ff83f12b2e187a1e9c597098e04cc2e1801307a602b234bc0b3074e0f641ed80550b9519de36186a52609070e0e180b28b7b25d44d685bd1331165e09980130983170c054428182660e9c2cb828105820acc7e785c32b9e1a2c260838a8b8702cc2dcc3a70b65165e09980b3074e165c2d9c05307b5165e00986c50dd60ad4056455d8d3a25ac6d4871089bf1ad40dc449d8f36116a21bc2bd05f90e5611c83798036520216ec5b30f4a0e8a168c2d1128a136c4a142d189be13944f941ed816607b405b42b587560ea434d42a9875259da152c255248a0a920e1c1972be504e63568c28826704cc4ec813913be0b4416e89bf06f227943b28343056a0e8c3c489e305520c9419088dd12f6267490e81b10386257c16d837e86f303c41ca42d193be03c409c813305a20de41cac77d0d2e02da1bcc13305ba2762168c9bf13b2279416882dd93c22fb44ec83a708f627546a88bf085a31d941d1878913c60ad41928321061e25ec4ce89af0362257c12b820f13150ad63b283a30f12278c15488dd243a235c43f86e10022004c8c989d5056a34540b98175093a028c48842b585b60b744af89110b865722154cd7705a2136426d8941072a275a0e1c011002605cc0ba849d0142244209cc133016604e409281c306ae1dec05c89df01e2157461441c3827204cc4ec89e513be1e441d187612bea2782092c0b304da049209cc9e3007204e43c289de824b0494059413993c600e409989d907922fcc3cb89de8267277c099895f0272165c4f082b50eb21e6c3c78783137e278c4f286e1086e16e40e1834d0552262a15ac13312be165c4f080f1074600e44f18379137e1d8c4f28c290d5e0ad22cbc7952bf1070e01c87590d220eac1d488d710fe070c4ea86b308aa47cc25085f50e1d0aa61a186e100721d6405983a9074e35dc1548738886f0d0c37082df00721d6436580b307520e9c4ed8bff063e22ec44688d50fd635dc39c898b0553136431384650552275c272894086f31e3c05982830ced04ce059813313c20de412884370b2e278c3c783a30d4619dc4df46a38ec6095c4f292071315165e09989e113b60ea41d380390eb21e6c3c19607137e279445d8257111a23544c58d770fd213644ee84652ce232ba21bc6a313c600e43cd89bf04ae09644c5897b0fd227740db859716ca26721bcc13313c20b8c0088013086e1a8c4f180390f361e0c4df89e506f2127415a86a787521acc430437986861b8401c87590d220eac1938379107a20ec45f887f0d9e206c388859113aa17d48f946a3816603c43c786ad074630a44f28763137e0a1433bc1a1072d10de09989e113b610dc33b865513c519de1718011002600e43ac879b0f06581c4df89e5118a31b41a1921d133a0de40538327093910de09989e1056b27540e1c47108fe2e82099c50707520e9c3ca81c30072278c86a91b112220ae423481328167240421b80b3056a23d2059c67701650ad648083a707b200441ed944d2ba60ad2350c60b0b6e15b2256c3ab074e12b234dc29d0d621a322dec31d12ed0d4637586a528410c661e483d3070d0bae175821a81d3083c4db40b3920203a41d180b30f120d4215ac90311ee11c447c40e981d20c6447982b511f516ce49e89cc863302cc352831911f516ae17c8b9b2ba611ec2de455d8d5e1a9417c431f8d26164c367431981d223cc05987651202157448342b58eda240a074c0b301d223dc35785ab0022004c18c84c12ba20c7c2d982b516ad0c7e0098011063e02ca2d9c0b301d223dc35785ab07460e4c15982f31852240c3b089068b5b0aec16383908b5702cc2d58791120116ae12880b300961a242d586af1852241c2d685b311f51a5e3528c288cef02cc32ac3a9109d16ce05983a9109e16ae07488f685031abc614427b87560e9c2aa858681d3004400980e904f6574448080b30dd61b141d583a901e21a343528be684f702cc07491f111f2240421b8471120503a6483890101660eac07486ad0c1615b42db88f481d303a42d688fb086e240c14083a711fa23d42cc85b311da09ec3f585ab11fd09ee2d988ed086e240c14088fd11262004406847f11d6238413d8ac88b6703a421b890304de0d4c0cf847f11c110de21b88f48b5b0e8c0598761120624044b9829481d302cc00880130f261e34074428191d216b41408900863f1e4c3c6831e850302cc140879111ea171433345ad91d202cc1d583a70b6616b43c88c148b6723a41ff83f70caa15542d986408cab28fc32a82ef01661dec1c9465587fe0eac1fb83a70502099c32292470b6716cc47a46299442163e3148a148aaf0b2c15f8b4a868b283c2cb8a0a81672414059834500222f0c02c805d006e2404ae986550b1e1e543cb85570b8257641cd868f0d2e3fb44b189ff133e27140e385950ced1a5e1a280111786016402e89010b1e1704ae488f68cef0c84a7d458f8b1e240a32ac901068a00445e1805d11fe17f61d385ab8b56))) (q (ReplayFast.packedGroup 6 0x95c4e7427988162f5cad141ed806a012c32f8657222d070e01a804b20ce194c8354175895227320b6c6291325056638c93048203056450e40bb806a012c1d483f7074e119423480cb0e824b6201ac035016f02cc0368055026501b61d383db026500d6180803500da07b405b80bb0f4605d401c82790da20fc41ff81c30c3613c41d483a71d6e4c143a08465070e0eac0368035016e00e413c86d1075207b405d87a3241a05d41f883ff0386186c1fe8455160e040407b40bb817605d401c806d006a02dc13c86d107e20ffc0e181ed0c360ea41fb83a70a0e1dfc0b6844508aa14c429b81330b5e190420c82db0852219c4329257233a554c1d742db874e0bf20b6c30103da246c0f689ed08e6132205dc175007201b401a80b704f21b441f883ff038607b430d83ab0752109c3d1920d02da02ec4b88959061e03da0b6c4c1084e00d44e2830108ee243a05dc475017609646c840bb85b6130405d84e5075601b401a80b7007209e436883a903da109c3d1920d026616bc0ba84f10eb21a2498286df09ba0a5c27d830f02da0bfc34c883e82db0d040e1806d006a02dc3ac89ff02da282a27dc34100da00d405b87591432281c0b6c16d18c913761a080bb07e20ffc0e1806d03da186c01a80b70eb226cc4da816d09ba3b7c63244c187520e9c27284650981139601a806d03da02dc21387a3026200e413c86d109e20ff41d483f7074e13f4255c74108d20b04982442788ea00e40368035016e09e436881ed07520e9c21384650a6211544f64427898201b401a80b704f21dfc1fe83f70262115c282850702ea00e41f883ff038607b430d83a7026616bc32084ab09ca44dc8bb91510b1e547c21344ab83da288223ac475095613260368035016e141c0ba83f107fe070c0f6861b07520e9c22584c108ca14c4897914920b2109a260c1ed13ed12ae23a844502ea00e40368035016e09e436883f107fe070c0f6861b09e20ff41d483a70f4613342258ed5260a1d0423289f688eb07b409985c308e6246a0bac1750603170c0994175804e02cc0f6806d07520e9c01c8035016e09e40ba84690da213c4160930508ca1d043d1853500fd05d6180847502ea071c13c803903da130450a447583da00d44e64175860201b401a80b7007209e436881ed095605d2180c1ed12d105d60f6891b00da00e401a80b704f21b4405983a902ea09444fb847708e6280c4f6830108a905d613c80390b2207b40368035016e1d6490989f702ea05bc2398a0308ea07944f644c18b5e04ca255c3ab07520d0c19e8a21241a26da13cc1ed00da00d405b82790f3d12a612b899288eb07b449a4437864e22a20f6c03903da170409941ed874e04cc1ec80b300da00d405b865f03da01fc0368035016e02cc0cb853702660e9c5b983da83db0b7409985c5038607b42d481bc83db02cc0368035016e197c0f687a1060314dc03f42fda06245445a6912683db02cc0368035016e197c1fe83f10f06134c096807e838700e40e185b70265070e01c81ed038609e60368035016e04cc3d38a1d0b861ff426441ed807201b401a80b703861e7a092c9690b0a2852080c03500da0c0201cc3a707b204ca01ac10104f200e409980350b86116a080c06d006a04cc092801303da13041ff806d024a0bf4359803503da09e401c81010f3a0d5c0598437165202cc0ca80b3074e1cb415cc2b91f9e0e2a21bc0b3032a12ac0de42fd80da049401a8279007204043ce83570d8a02cc1fe83f107520e9c22a84d3032a028c35a93050e8211941c54101806a049403680b307fe0ff41f883a90d520bcc21b845509a60654080839084f301b413c8a23143e01b417980b3050a1e5c2d1427980da00d450383a9074e0bf44fd95c304f10bf601a806d08ea281a13cc481123d07b61fe83f1033f029c26985a8806b049403683a9074e290409985c303da16a40cf8a23123e11e44fd87fd08ca14c401a419f824a29040cf8a1d024a04cc1d483a703da16a401c853108ca067c2e184c883db067c4d2806d024a290409980b3033e07b425482fd04f213ea254ca1d00721d641d383d90b22373a17ec0b303420be603f80b283db287c0cfc0b303420a14b39412580da0bf41ab81ed024a0be43c3819f0ffa00e44fd8a2308f2247a17cc1ed05f2049417e83570e5a02ca0f6c2fd00da02cc1ff81010f0200e44f882f306ae02cc0f680b90b55129e0e586448937126c4f889390952281a24dc49b094e24aa2d5c91f08fa281a2cac0b307fe0fc414282790c410e8e009930701590bf617e80b303421ae217ec133016616e417e82f885730ae498942fd80da00d43cb80b3002602ac0ca82f30166004cb2480ad0d5616842b682fd072209fc13c81ba86330eac1d384c3248e097a16ec3a9074e16ac5cd82f9140a11bcae189f88503272418689b4838716ec09940d980aa09fc106406d8166004c1d381330502070c35082dd074617dc03685c101b20f744578c0e85bb070c140813301662b8402982dd0e420c6216ec1330502070c2ca86a105ba02cc57080550d4a15b4ad486770e321a6a2b6c3ab0b7615b234ec29f0de219da2cac1330d621a721a2c3450b32165450b42eb8d5a0baa358c133038602cc02987890d611a8635080b3032a1ae6092807e8d6f2dbc1c846b585661a2412883908d4304cc00986a10b86) (q (ReplayFast.packedGroup 6 0x9ec39f82b48177028c50a406d82660e9c1ec80b3014601b402a80bb037a03a62d28a14817704cc01a804b01660e9c05d8e5b07b603a40808537032e2dca080c0bb006a0e9c87480a3043e404c08087c3027346a426b4101ad7a019a05dc0bb036e04cc1d3869707b61b1c10f810101d21044283803500960e9c214886726c6019c85282fd0246404429b90ea8203102c09980b300a6028c0748507085221948d48101076d03a614e83fd07e20b740ac819e8177087c0518133006a02cc1d390f121fa102c1ed805301760edc1dd845700022c041c540bb806a0e9c878840b1cde0a7442988690852141c28e82ad0716441c05d930481b300d418c9114814700d42b780e9014603640ee8175222a07a409c80d901d200d40ee898081b3070c0518139026600d4025875907fe0fc41d380d9045e260c4c281e70c4206d434885b712a60f740e382e32c0a00dc91441c381460a742b78035009607b406c8b4b1cce19642b381c303cd07b605180e9027215bc01a81dd02ea44544c081e9836e070e0d885ca8147070c05183d30b2e15bc01a804b01660ffc1fb87210e3a0ebc2138b4b185215e473a807502da065413685ac8147165c0878139006a012c1d381c301b2028c32c90fb2b0a43ba051c597038604cc00981ed07e20ffc30d80a30d4e02cc01a804b074e1e9c2ca81950571070e2cb810f01d204e42b78133006a02cc00981dd1cd639bc0ba91150386172c0f48f5500a602b435986a705524c1405d838a83d315bc074803502ea44540ee81390b2e043c0e185cb074e43c47378e6b0266012c00b8b5b22361054ad090fc83870e9c01a90f1026602cc0ec80551eaa008c00b927482eb00d407481dd02720d045fb81b3130103661a081390ade04cc06c85c50c1e2fa206cc34101b206cc5fb412587fe0fc435786b30c3503a609983a703862de42b781c3143a04e44c081b703662fdc4b481c7134a00d402587591bfe230c3ff88bb11aa223416c854d1b9e04940f48251006e07f437f86071142204412d89cd02ea0c24074425b8ade00d4025875906ca1dec12e8a210c520d34336857483fb26940598a1f0ab20cb449a8195010507b62e180ac83870c0409983a707b600d402581fd0ca6096c1a0813903da0cd41a281c3050a1f9c432870d2352418c17c8035074e417c09980b300a6012c29b9595071507b609980b300a600d402581ed0bea04e41d383e504ea175c16d8239063e126431787310f420d9c4e887e706da4aac1b54499806a0e9c45587cd0fb221b4a9192d721d10d9e38683a70bea04cc05983e500a60d9c1b68327087a0dae01a804b21ee14dc8094367806a0e9c4e7890f1a5a097423c90e92a4a202a18fc035009607f4329827502721d64706800b050a1f9c4368865253e1f3425242db806a12740254275826602cc02981fd006a012c32985c521fe0a14432919d04ea127416d4275874e00d48d190f283fb096c09985c5068217d409c856f006a0e9c877906703fa43ec33183e50c4e10ac16d951e84b702cc1a0803504ea09f458e41ed868204e437f825b04a20c041a287e703d909d609c856f006a012c059865f130209d42e5425b868215bc01a804b07fe0fdc24c825b1c1e42b485886530c821d0c3bc8c2907d2280c38f800b0a1642a212dc4990dfe0d042fa81390ade04cc01a804b0eb20e9c25483010b8a1ddc3c881c305b60f94696842b06d60d9c433886d24de4a7c301860704b6176c456888d112222ec46d831f0e722892254c03500960ffc1fb90fb1cb643fc32986410e7e19144c0877b041e0ad48bc89cc89331bfc09c83010fce002c01a81331cb6171407885d7009656749828719255643da180c56f060110d60998c090165056601a804b07521abc0ac8454884f1a2c16e42df806a0ffc1fb85791ce90b6e1a082df05b625b216fc03500961d6416f89c70bfe257216fc1c9006a012c3ac825705be259418f965b11050d1601a804b21f6197c8304285806a0e9ca91842b081643ca0fec03500961e14059828506ca17d41ff83f7074e43bc33190fb20ce192c205823323b504e62b78133043e04e40f381fd084e0d1424c4427806a0774180c697026507f609c8341043e079c2b78301084e172c21a821f006a0ffc0df81fd1bce4e9c15a4435806a338a213c139043e04cc1a2c5c503750d062b7813309860d142e285b48603087c0998035074e4454856822320ce4e4c1ee41e7806a012c1ff83f10bea188c30f890b0c9e19645a589891ccd04e610f8133006a012c1ff83f10272079c09c834103b2087c099803500960ea4175871717ee5c242b38e670b3d079e2e38620827304e410f8475143904e610f834103b206e4b8484750602071c01a804b0eb20b8c0f38801118a1b3c34a8691143e04e44f680a50caa10d20f3c03519c6079a1a0c21f0682109c23ac1330b8a16dc26f4427826602cc4b485bf18110d061a0821f026600d402583ff07e20ebc31089690b7e39947338b4a883300d40258e0f1c262d2a1d7c133006a171c0254341843e04cc01a804b0602171c06cc591006a012c1ff83f107560ea41fb8bf70c421ab40da80d90af215545a5877b241a16f470740d9806a012c2ab8591026602cc4c48c0b16960a7c15980d90b790c062c8821f026602cc26f805507c50bfe117862285fb0474113806685b7) (ReplayFast.packedGroup 6 0x51246e5901885830b0416881fb288d0b46a9c81751e4a51240bb42c19c963fec57796be8573004495d42b59066522a154cd5f1fe90a9eb188e1e8537112c76d42998e42132a147c489051d0a16855901685034ff42f0427d8ca607aa13dd2b110c909d62a896870855097e2f1825b0cf6486212dc01123fe4cbc12595ab12de2bea11fcd49043507d6242850b10d612ca0f4c5e91675079e36395fa833f008c20584cf2a4505d60cf8175004607d40f3819f0042005c0cf825102ea17d40f4420b8e862bf20fac1f51b7636f42c8801702ea102c45b94d310ca51a443441fd824640020fac89b033d07b6aa6903c83cf079c80c41e9881601acaa588b7195a07d489c85430d3e21a40e392732a160b8485941e7aa360796a9c901c83af089c19a41cf891a541a0cfc175033e553c7f741c3916e219c9b193da833f067c0ba41b795de534a0cfcaef29a9061e091937e830338bc035417582ea54e401b818107ba05d48088027204a08c400c93bd204e5534a9190232a9601ec4338c530e42061c39186d515bd06060ba889b202105d680880191fe22bbc871416f80f628d20b6c011252105a6093960c82b30a6414d87a88273073c2d392168267004459e41258e421014426821f2d86483c2008aa0822b2bbcad841018ebe1d8c56940e98052105c08a800329410366a7790a28177118c80340b7865a0ca453840b3901208fa052c0112139028e60f91d52b0101b620595b88097560490b8c1e80730444a15866e806b00b40eb401386421572008c011026600d402583ff07e20ea41d3801300721e541ec85bb0c36028c26c846500da5954878406d814600d4025801100721e541ff877f07ee04cc1d383d90b5e1904283839d00da116487990e9144213849d740a3806a012c00880390f2a04cc1d383d90da21e642e183a91236028c0f284550a6214dc80b89cd02de24d2051c0a3006a012c00880390f2a04cc2e1891b08e627b2051c0350096004401c879507fe1dfc1fb8133074e0f642d7864107e2004c2dd861b0a0e01b4878910f223643f420a85310a6a10a4883901b10ce219408f9363235258cc031406d806a012c00880390f2a0ffc3bf83f702660e9c1ec85af0c821b442dd80130d860ff41d4831b00da082c232846925b214d416093050dfa083c0b690f3203a43fc8849059253101b60088039006a012c3ca89f6807302dc0088133006a012c01c85c10da2028c03689f7140611dc237891b014a27b2051c0110d8600d402583a9074e119425583c880db0044ad6813280270044099803500961e3435280130c4a56a40088133006a012c3c5877507921b0c05983a702b216cc1c3401380221a9434e86c3026600d4025856d0e2e106430b82b50b79004609983ff07e20e9c03680130022028c30d85a507b1028e008806d006a012c1d583a70c9e19642c34011802600440368133006a012c05185c70f4d028e0368133006a012c2e380a30266170c48c8a170022004c01a804b0f3e1ff423c89f48027004403680a30832004c4e480bb053a0a7c4d18309136902ee051801301762804036803500961c741fe83f7169630a436492b5143627d426d8e628177028c0098a1700da00d402585f50caa242c4f58b4b0d9211c44fa401380da00d402585f50d8e242c5a5401180da00d402580110f261c8400986c70175004e01a804b00221dec03687210f261e44059801304da05b421382df1695004e01a804b00221dec0518a1b00da1c843c980130177109c5a54013806a02cc1fe83f70d924ad42d68e6303160b42008c06d006a012c1ff83f101761e14310861b01d200440d98bf8802302ec1f883ff00da00d402587850c36168406c83570d8a16541d5801100260e9c2c38acb0e7e0afc98281250b2e040405940e981760fc41ff806d006a012c3c2861b0b4203641ab87870d8a165405983fd07560e9c73280e90b0e1cfc9828125099a441424d8101832a13dc1d140e980da00d402580bb0f0a16841ab8595014602cc1d583a91432268c074832d062a1cb449989b5032a483409283a281d3028c50b803500961d6403680bb0f0a16844d18dff117a205416c8a190d220a9a06cc06d0bea028c099803500961d641d583a90b2215942d2920d142e28644d189b50dc60c5479b40bb8266170c0368035009602ec2d08659007102ee036803500960ffc1f88013187a00e432c861b0f3a1a9c054406d826601b42fe803500da02cc05183a7017625fc13e80d920be4184205842b0272219206cc06d01b200d4025879b016604cc178845a81b3028c50b80d914321a44059806d017625fc13e81330b8a259c01a804b0eb2272412b899101d2083c31d89b50cc60c3c19e85910c665812074c0a31392286450b81330b8a259c171803500961d641d38a1b0f420d0c2e1891901d205bc193837b107a2de445f9607141503a609985c3123202cc4bf827d006a0e9c49981970302251c0b490132b0a404206cc06d014602ec4bf8a17026617144b382e3006a012c3ac82eb0eee1e443c78a0b14362804b0388c5243a036449981bd01422ef206cc9c9068600d4025875902e634441bf828104ae083c4c840bb8266171410f8475037501b6051813300da12b450a406d8176028c09980e900da06ea05dc06d006a012c1d583a7086a137c12f80d90176399c0dc831b0b0e)))) (q (q (ReplayFast.packedGroup 6 0xed407d810b006a0cd44a482fc82170b7c01a840b021600a411296bf086a0eec85588b710ca46748d494b1077204c422b950f0b52045c7e093991f8d16a6858939907d110d611296bf086a169c85490ab022e440c2a28fbe8b4f42ac2d142df806a0ed407d80292692042c11296bf05be0eec08e81110b4b4b84432919d296204c42acd50f1f510b7e2058035044a0ed407d8e472d7e17d42039109220617bc16f934b084d0eee21a8034868f100404842658e0e4cd2036d18b012100d6132806d00420ed47378035068e155407d84c12156443a01ac03504ca01b40108e6f08160ed4855910f098203ec2648dac806b09940368021220e0994036802103ba39bc0fd840b2bd24d8c033821f2c5e21946d2919d235204c48d1958b09ae08cc22b856f25ce06e414490bd006a5c421bdd38f05ad01b61bd8203288e01b413283ba89cb045c07b437b84ca01b41bd8b2d21350deea24806c84cb09941da93d303f609e407d806d06f60474a24817721590dee13293d300da15640bb8265046201b46eb85591cce47fc1218241265e4e74167808b002909966e585a7066a139403682652892419a132c40b076a006c1bd826489cb372c2d284e50b4e13fc83145a7965a01b2272c01b00da189c20595a11b6a087c2a684e48b4b01b4205855922fa419c21e8221215910969c3842505b90b6616c80628ab3546ca91800129b9155608e80f6868f133c883406d80da392c12883472a7201b2264c131026a543c7e2427980ee0384b2841eb823e1322036c1eb00da155488d9069076a03dc2ac827901f5156620585a084f342ac13c910e80db01b4101944688d3038423444cf824603da0f5c4cf0aaa446c0ee9107081642ac88784230bde07ac63b85592239168e09181190b2f38ac1f445559b9601b603685971c96077488d88b710ca46748d495212962135c11981310ade4b242aa86428b43088481c459780da392c8be83b50b2a165c07d80f7022e3e942a290ab2129165e703917d021e00a400d8dd7076a0584a50934900fe3e9484a84932a1e43440a883d92c623cf21fcc5e3080a0b7c259437bad7e45f4aa5821f023a1114a3e80fa80db0ed41bd80fb099e392c834910703ba445488d88b700da21942f78fc5233a31dca5883f92a69133e2058e4b0b1e45f427f908c86f70dec2678e4b2235133e6fb84ce86f7102c1bd8e4b220e54847238233043e4b521bdc029003637dc9a494a11c96101c1bd45958816163e58893cc8b0f034422293fa8b0b00740b64575860a0a822b8c4530bcd12ce249812b2a1e4344259456d8bc6193c32040bf846219442f180bf00ee07ec338867b0af253cc3948ca48acb2a3c0cb8cc48abb08bca0a43a3880a193c1d144af8a1612ba2acc8652a29096e117825a8aaf121cb464555aa1e462a27dc33d08d513de2b384f1845e13968ff8c9b06b241ec0dd444d8de2326a223c44d088e221a270c0a51595137e29495ca89bb20dc0e7813108ae4924a5844c180ee1302036c40b023201b426dc2210879134e08b83e8868f427c010911a8503048c0d7406d916e219c3ef936308160e8408c848729a24c6c000800300da55cc07c85710dd20d1c14044d1890e03e4001931a899f44248be84c9823a434a261c423246106062028180898304b40c98b08896703140ae44ad8a523e1a255c32114fd12a6aa6908c894b14dcb444469839e20dc0968daf029a11a221bc7170f3d042e2eb8225081600a496b823924e21f443eb8cd725364d8c937810b253e10b403396630dca0974a67875d0d3210da24ec70d17b64aaa24dc12d252909e6211848d0a6609e201dc423005246748d48071296208cc098864500764e6224cc5e315150246014919d235201c404894b088eb092c954447191b21cf222dc0170816367445b95a110ca094c65d44358816109e112843c88330d34268419faa3a067a20ac423063217bc11f427b84f6333a201c65f29e50ffe1ee8a5e87fb115c9cc43f7aa7244221f9d51b2a723dda1f8d693297d082e211820a829f0fcc1f7874d029e14121e9d0ab1ea10f26672938287772cb483443b7872e0dac54a43af880e0c021d5d32f07534e7400a43a7859a0b1c0aa92b68747178ca16439d8f221e6c269436b86d6132c1b8833482eb108c17181748717531408343878d7e1b041db437f88462f7495a437ba2c60c047f1436b86da583a0bac4230af246ec0f240fb86d654e40ba80fb1e36409c1b5901100364c9cb1c436b81f63fc45778411279a40421b3d29b2a450d3621182e281df01ec5554091826208cc077401180220242062c01101890d16008896e8687004443143418022255a19ec0111a010cb60088b84818300440604329802258a218fc01123b10c6e00894668633004496f43018022522217cc0110dd90bc6008952685d70044a5c42e38022527216fc01123690b7600891be850b004431c41e58022100a00ac011002906de3a1853a81f705d414282dd01f6009c800822703ca57a493796190df103ee008840b009206dc6df9001044e10f408785610246023407d9014836f006cb5f81b703ad0b762058f191e2e006c82442d1802207ec71c42c18a4a40fa132c265043e5afa142c17505823c6480d9001050a0b440f2428580223fbc168901d05ba048c80a92bb05090b7657782db80ce0b66a3187c285a3) (q (ReplayFast.packedGroup 6 0x522e2c5c50b8e328418e8cec8b8f0cac1928c8c8b8b3114635832118a9170e1b28c8b097516feb6d801485833ad416045bd803e106ca14928d00e116ee00c8b3087f30fe466745b9803e4d222dacb91257916ce1b195288b5f48fc86445ad94ca299c1848a688b574ac48a745a78f8e49cca14437b827604741bd45a58f7e044a275c411233a21742758b128b2f046c95844fbada63f8226ac3652735130623f8a28897338cc16744af9706576a235c01b0822439cb21806a88b708849e6445982461fc222bc22121c5104e90b864284f7046413d42a7825a0384249808d19ca43449b982a687f3219c43a84ae87e74e742d5414981c23af40938e1b029219fa011d53900450ed6a5880ed006a115c816437b8a3655ba178c5e305b708bc304861c81db04ec0764023876a008c26082db05e20dec1fc84930252339494a846b1b96124c01a96b7006a0fcc20283b507b243e487d910108b21b3462f8d031a0a1844b0d84d487e7006c1f943f985b600d4b5b802309820b6c0148417006a0fe2205c5e3045e47fc31e861e87f3101411791ff1d2607a4119863d00e24c5c18c87d103b2123c2489363037656c472d859e874700a422d42f1806a0bc4809837b05e200d45a690f885e30b6c01184c1080a00d42f183a300fe0bc41fc81150f8240b21fcc5e3080a0ed41ec82f108160fe40ab84b88817006c01a94a107f23f521d1c023098200d4326807f0ace0e8c0e183f7872e2a621f9d40329010dee01182b909810b6e01a83f7004700d42f180231e5a0b6c7f9906107e61014178907f0b2e42041fc8fa10b9e044420942db806a008c79685e30b2e0b6c20290610816087c178907f09622164a38885124ae0dea205c0352b6236443e1844523520dcc258907e87e7008c01a906107e600d41dec42f2629076e08c9358804700d4011840b07e610142f182f11ed247fc6d0823328a1008e2d28023076a0f6c20583f3080a00d42f181db00fa0bc48a7845909f62a8a0edd6b7287d008e01180350bea189c2c8800b044256c4a1d91cd1b221f0c3e381db0d3e46a49399445216611cc1de45a588160fcc20280350bc6169c87d93290f7646a425885a48b4f10142b3855c8b4b0bc487c440b8942102c2cbc64d076a0f6c2cac07d155515662a28fa089830b6c32684c10d8e1b0c1018a488983381412d41f783ee3cf224fd0131c4243e219bc123066d0fce01a907d093e3d9c00b83f2893f00d47518e9f04b5116eb73943885b700d420582db2a7241f222bc029006a38843378fd4881754e4205443b82ee43ea205c2db006a4204830840b1e5a2f34217c1230015102e01a82db07ef37d425e825a85b700d416d90f700360fce8ff82332d6e520216dc0350016088409182da87a75b7c7a643c3915e06e21c3c7b304b233dca638cf88697023c046849e85c3485464d42df8dd61de439442b182da04ba0ebc7792a51070e005836b2cfe3fca0cfc2c3242e39c20accb190ae60f8455440e9835a046430240b5844e089419a4035881600d44a4842b257a005c011840b07422194434919d2352056493991a329620e1c959803d04a6071405a834b2aae0b84158951d078502ce2b3948a806b00d405980e91eaa3ce40e1819f2a463d5a0cfd539033d03a60cf80b301d200d420295391eae5124b108f52833f00d40598f29033e3ce20e1c0b301d200d4433886526c646746cd94b12cf23c0a0cfc0b3006a067c7aa80e90816109c45b811710ca5b3c781419fa80649f40598035044a392c7aa4165822e10f2059ce4b02ca5afc0108029006a02cc6b081d71e6502ce00d840b116e552c6da88650d3e46748d491a32962135c1a581c9288a220c5d580b282cb392c01080350816177c2ca8f32821715340b240e9806a042c00b82df2a9e397472f83d3220e070c074819f07ed0f4e16f810b2a9e0f4c1f991092892510488243f3aa720f4e08582df2a9e116c83142df821622e4aea83b50816540c2d380fa821700a401a810b1e9e0b7c1f9817685bf006c01a840b1e5e2eac7ba91ff046652041108f3e821700d46b1810b1eaa00d46b182df1eae175c9558f38821700d46b1810b1e520b7c7ab944928823d4a16fc0351ac6042ca9c8f28821700d46b1810b0816392c2138f5482170ed408c811f1e0603ec2a283d281d3418c0e18f4e806b115c0858035004e0ed407480fb00ee03849da96ef0ab2561408782df1d7242ac2178e7d0982444a217c0350216009c1da80e901f6115c9da96ef0ab210ec205842f0e0e219c93793270c0d10ee16f83b501d203ec0858035004e384c85584c107d10b7e01a810b004e115c1da80e901f64ed4b7780e1001e1564ac285a7021e51fc0fd8077272a00ac0168251108229b416f84552776045c21d90d11f7d1566128884103f6087c11381bb1c2616dcb6c42df876a03a407d810b006a009c20590a9215617ec2cb40e9806a042c01380e9023e047408885a5215103a601a810b004e102c07492e110ce36949b18131026a0bf42ac40e985be03a410f8d7885bf00d4085802705be42a2074c0350216009c0748d7904a221041138e131f520eae2fc808d075516ae04980148b534e740b64457806a042c1ddc5f50a910b7e97182fc8217042c01a82df0776075cb5f90ab20ca15147cf8435822e0cd21ddc10b006a0cd4113958485bf) (ReplayFast.packedGroup 6 0x15e42b381d701c61d0c9bb87da83af193421085e30afa39c443e85790ace4f9c2f2952903ae294c3bd969b05e208049bb846106250e6e05083878c9a0cae1178b68863b101417f4317ab62019c08b8fc88227201c27340a1822608bc05042c180fa2a2454a8aaf189e2ab2050c0a1161e178c16084050bca108430f862301e24d82160c2c70581044e117856b0142179408982c7057a1692089c56b01422c3c2f282c115d2044c05042c18cf64d1464d42b3915e17f2129c2c104a60acc293902c861b03b480b81351f8109ce210802f0c4a09cc073805e861733a46348259184d0be624a849685ef22bc8f081c085830b04287903485eb4d1cb7992510eda2b52159c51b0a1a40aa158c8af17f5096e5578aa50ed62a52129c52f0a4a145c81b420d8f6618cc3898253070e096497a876719f5072e5a4846d041a46340e5864a84a7094c286852320fd094e844851720f906de5318a6f04a629e20a7cac115a21d7456740c1a43e17f2050c0a1029e0304210802f0c4a0acca9c81b7084200bc31285e30ad20a7446481b31d26096a14ec39125f652ea0a7c0a1029e1084050802f0c4a06dc0608421056615aca9c85e30ad21cb4582819500fd030606080a1029f00bc21086250539030621080a1005e18940db80a1005e03042f182b305ea0ac4a3d860905ea028401780c105660ac4210814e856306cc46482b085eb1084050802f0c4a06dc06082f5024e08bc15982f70c2a07a217bc0a1045e1084017814f8c4a053a17ad53900fd030621080a1005e189406081b781e2096a060c2b3014210840178625018208bc17c814faa564a9c12d40c181420acc2b585e5160a0e6c070814f0c2e03020a7c7a7036e1e7a060c61503d2108401786250fc616ba050c0a10c9e54e40a786a3018106ae2e88aba829f0acc050860b0c9e54e42fd80c10d861b1408084cb1b163b248638ef481830acc050860d0c1e03c42b585e50bc616bc11f90c88143030411785e3084254e405088390d16053c04dc09b0371053e1179539107202842f184210ad215e42df95390bc61084050822f10721a52050c5fb045e030421085e30af20acca9c883905ea1954053809b01420aac21085e30af20acc2b585e52a56518400a8af31ce217fc27c83cb025e053ca3681ab0b3e57643a5879f0a710bd61179539107210842f185790566195411785fb05ea19bc33f8a9885eb08bca9c88390bf60acc2b584210bc616b464d85c71072179421085e3011a13e48ff81b9094e0bdc17a879f015a1d0c31f83e3079902de18580b7150a0cbc532430b946e28d41958a4a818308bc21085e30af254e441c831d055603042b48af3002a47fc04595aa81830acc18e81b5045e54e441c85030bf6030468c868906160c341918317150d0c36533830d14d10c2e51c8a35061628ea060c2b3063a06d4155822f2a7220e428185fb0842178c2bc8697231647fc0e983592b560d14579808b0182388c06746978d12174451c8a3b061e292a344c68906690c761179539107210842f1831d0d2b06e4345cb4905de129a18ec2b3045e54e441c84210bc615e418e86558c2a4c0a18ec2b3045e54e42fd86550b5a310c3378a3b063a28da2d6c3350b5a352c344ca9914de09645314655aa7208bc2fd82b31072140c21085e30bea1d6432a85c7a31647fc0dc86410f3e0d6423682f72319140e21085e30af215ac2f2923f0b8e0234868960b079247fc06295ab055602a428181b88cab2a645478a830caa2b3a33bc677153119fe18e8a828cef2b343b18ad08cdf29a46c28a708c0b28ec5258325146916b62748565959e2b343b48a9886230c442d643158c0a32cc647831519e50c262b28ce906123272336c12320c5197e1148c9a8caf08bc30e46558dc6004a2fdd53900f90fb65cc8b6716f907260e4944482030fb40808a9d1535172e2e585fb0f660cbc1918cde8b8b18cc2e246458036492a31ccaad0eb62ac22f3c08d2c164e0a159c2b301e2179c210802f0c4a096a319cb8d25ea34e43af8cea8c4b1b249c245c58b8a13a22f3c5fd055654e49f7820d039647fa2e3c08d0bcd10de21b94310f3d0ace15984210bc615e42fe829d853a096a188c5c706224caa2e3ca7b063a2a1a16fd0612da641f2159c2df0842178ca9c85e50566171c2fe82ad01360b6c27cc5ff0af20c0c08642bf9d16580c27c81d285670afc1594605990e329c1848ccc864329f436c830f064229ea178c7a70e7e50c2159c2b3041a56a216fc4210bc615e42fe829d04b618942f184210bfe17f415582ad053a15e4a9c85e50c6601f4178808f012e1a340d182df25f2186a178c5e50bfa0a7421085e30af218942ff82ad0bce0bc216fc1a503461e4c16f86048c6754e431285e3084217fc2fe82ad0af217940418633011a4d2c5234633853a179c16d4629ac46002a312c5fd053a10842f1857904b6171e2fe82ab053a10842f185790b8e022c16783e304e5171e2fe829d055610842f185790b8d129e23684a704191816b4286468bff0d8c1af86468bfb08bc0df45fb8bee13a2253d18d094d17de09181171fcd170e5ae85c28bcf48fc08342f98c2a0be491745c384e64f5225dcd371a661d8c67442e58b8612ec1728c93062232da2f0c5e1064a2dfc5c0847315b9178656c8b5508e62d4a2e5cb9916a20c945be45c795e6))) (q (ReplayFast.packedGroup 6 0x132a04cc0a107b20262073c56b089a1ca204cc0a10bea008c418802b0c2e182ca9c83c301320b0c02580e6813302842fa8023106200ac30b860b2a720f0c02d809901cf44fc83a90bb06de336a067c2210f5d026657c804b056e0d4a02dc0a10bea008c418802b2a7201163058460805702842f1802b084602642f1804500b60bfa049cfab023242da02dc0cf008b02841ec80930366067c1cb81b3030a028401580930cae184c09f82b3004610140dd81ff008a07241e586c50e9a039c02d41c9a25643d46af9132808b062c0d091a5008906ce0c280930056028418e86190d8a1d343a4859f07e606e41f9834107b208ea0cfc6510b0106160cf80a107c2024c8f2802b0846008c2fa8627030a165403e8aad154e13e4349863b0c6a29d40e48aa8830b19441cd81852b01067ea9c80a107ba07342ca41858bc61a2c118826703de086430e40938056108c05085e301260266327874315fa195a049c09301420f62049c5e301260bfc01180a1030a194404c802b080a083403f819f03650836309854504bd067e2a0825a830b195c049c0a107b2024c30680cf8056108c05080230bc607941f682f88127026401584230142178c2bc8afd033e1d242cf83f3012600ac21180a10bc6067c2bc8099019e01fc117805c819f028401182310512091c8e9804b0735024e01584230bc615e40508afd0e92167c0cf8099030a07fc0f89631263e4e74073845f0126033a0c2c0a1013200ac21185e30af20be40c2861903c9061621185e30af22bf43a4859f05f2067c0dc805d05564e74ac18015033a061421f84fc839703ec810409981420f7404c82850ca2073403e8aa7039608bc53541cb8056028415c8aaf152a194421180230bc617d40e58013054a18ec0b08a7504aa08320e5c8af03962ab431d876914ea095426542a5955e2a541928a7f00260b4c31d8a75067e0a920e6c60d0ad6158c32880a10056008c2fa81cc850b54e42ca4099814200ac21180230bc60c7c142865100fa0ffc54a8aaf0826184c04c81e504b61d7c2768ab088272a9c0e08a6b115e0964556859920e90a1630e82310b29073628181cd05090ea617c81e4863f00ac1d4860d063e183c20a43a98ad6158c01585e3075218640ba43a987860284011859507360a24123804a86a70384ac1406185860d5c1a98412805708bc015864f0142178c30e9599194a0c742bc819f0e7e167ca9c84ab07e6018435b831d0e7e167c1c683a880c300ac327861d2b32178c65285790142067c18e873f0b3e12ac1f984e707b20182273c02b0c9e1874acc85e3194a15e4050819f063a1cfc2cf84ab07e61534991802309ce06e417687a707b20174025819d056e560a273d125225a44d40eb90ee87e707fc1f9963080c312aca9c802b0c9e178c65285790c3a02840cf807f00bb0174030939c89570284a9c802b0c9e1182176c2ed0753023c1d440ef87ba03ba015c22f005511ae837851720e500ae01584052a56110620285e3193647fc126863d109207921f6ce5308d63a12190d06f2c96417a160c12321d500ae015953905820b8419041c98b260722190c3210cbe17f2190c02301420c84159810085830b8401180a12a720b04015807f06420fb40d093ef00aa17f445784aa87db00ac15985390a3e18ca015c2e10046028401585e3063a474c04c83d907950e2e11481b880570b84015423b96de560a106d06f20e2417c4608ff0805702841ec802a83a31bec220868c813344ac23590f480570284a9c802323a6026401541b3a25644cc87a88c12051026610f860f0366143c11d8d45186e012a015d53900fe028416091d30ad61534011802b036a014404c8195160902661788321188602640cb83ec8057008c050854d2a7201fc25382c123a615ac2b181b9041a06540c581a1033608a4a62805f021a00ac0e88589064218a4377851709cd083601180a10a9a54e403f84a70582474c2b5856305e20c841068099247e06340cb819d07150c8656d83208a4b10fc232450d9f76045c852431d8bc60fbc3068afc8583178c160850d0639143e89590f52d6244ea286c56b0ac6028416083dd080a54e401185f50a061b143df82850b29140e03e84f9115e291400942c181420f7417085fb05820284a9c802309f30f2c8958f65227e431c26544ab8a3e139a11dd12d226a43bc11d90ba85d33d2c87781e120bd072e17481ca892f002c1f496b121490c8689591332276125c27442f38a72147c2e242c181420f8445780a12a72008c2fd82c1242a5734190800b216e4294b358f3a858317ec16080a12a7217d431384ab05e62914347867523d230dcb42858b154e0ffc53a81c52cbe2aa2255c5fb115e17d4009caaf14fe2ac454a86e10ebe004a24bc123079b103421e40998132139c97a8cdc8583008c050854d09560f341ee84970c1a17ec16083cb13620a121e5c639155d0b062fd83cd01420f74a9c85f509f248541608161079513e62fd80230142153425583cd0201139e6878d0d0eb6342a106c5cb032e0832255d12b22663d9487a8b032275129e7298e851d12075c7464497814211b6a9c846187ba16521e6d5390ad6291445780a107ba1534011807d155e2a5425582f0879714f41298aa4873705dc87742f1801642dc1f490a503af006c71440a181420e6c8f684210afa21f432685e31ce2) (q (ReplayFast.packedGroup 6 0xb1c09f839280a318742b18ca50182008c05091e907060142050c0230182216c0a38c3700fa58f40db84cb066a02840d58229016d051e30e8563194a008c060838907062bcc1f183d12a820a2c09fc26d23fd030606086c30d8a351476e8ec91dca13a420881230a161fc400d8e7c818308bc0118ca50c3a158c2b58147018200bc09f918324c206d41ea88a305e504fe36a851f0a722e7c09f40c1828e008c3b7861d028e01f42b580c10daa1592060c61d028e01f42d68023099606dc1c280c1049e181416485e70bed051e30e856b0ac63294011814724c206d4028814f1a8a509417286490a722e7a0a7c4e905ca0d64a2941478512090c14494610182326c12093d507925a541f840c1813616fc0dc40a1832a06640a740978716326a028c1f92306010419e831280572b04566876115a1008e0158023014254e402885f5106219342b380971936057c060822f23fe2dd465a819f0ef615b49f78201231a0e440a38702833f08a4a5b81c0832f088419b4175844609920afc5e905b504e611781e8820f10140f440ef86021052025c5910095028e2c880a281cf088c19940e383d65022067c29f03a103168e982f681830fbc20540bf880208fa05cc41f01c5029e1338376814b103ca6d4099805651aa04ac02b108d016e28e908680a300ac6e5802b0c9a178c02884230af217ac2b385f500460284418809509321d0c1ed805b0ba61e7c21b8201092a08bc30495ab02a2117c28240958056193402884232a7201f401180a10ace026404a80a700b602948ff40a78c9a21f42d88676813300ac2b3809900b65a6c8ff4099805654e403e80230142193402d8677012b44ac87a8f6515b617ca028c02b0ace0144202855c80a3025c02887170e3a00ac01180a10bd6159c32685f51062178c04c820103e608bc8ff8609196a507c2bc868d2b5602e404a8345067a041c0538442817300ac2b385fc814b18fc1ed85c88133016c01585670c9a02841ed85d280a3008c050802b2a72016c03e864d00a1025e1c3802a80b708bc02d4061818a057a02dc02b0ace19345b49415283e10141a8887d0b6206ea028c05105c219da028d12b226643d4b358f64808b048c049402b80460284028864f0bea20c4015953907b2011404c8594808b008c05083d900a217d4418802b00b60a54a9c87170e42193c37f85e3041601840228097014a4494877912d226a112c1fc409981724fba04bc54d0bea20c4067819e80b717d401180a1106200ac028864f00b6026404b80b98bc608bc8ff8609283e093400885792c61026602d93ee812f0284028864f08d9016e050805b027206d42f180510c9e082c2fa8023106200ac30b854d2a721c5c39084a705e234bc022819f0e8a1e943218359062215fc0cb807e80b702841ec8023014217d4418802b0dfe014439085e30c9e082c2a682f1012e1c5c0528023014217d4418802b00a21c842f1864f0416153438b84a70b3e016c3ba80990c2e17d441882ed037102661619217049a190a04bd125226a43bc89684850036142c0918b1a80a3025c15c80970882025c20280510bc650da028c5f500460284418802b00a2185c3058061013230ec1c940998bea008c05088310056025c38d80510422182c14a80ef017209e404c40b98bea20c41ee839b014b2be40258c1f0b3e023c052409780a217d401180a1106200ac04b8423017e05d407381b103e202e4a5b91a5118e03020d8c0e727dd05d601180a1017e025c2fa88310056014414a83dd00fa2ab40e480e78bc6158c2b5860b01cd02fe04b842300a2178c32882310ad205d40fd80bf2ded05d632880970bea008c05088310056014414a83dd073605d4ac0827f155505d62f185630ad6039e30a8174812f17d401180a1106200ac04b81b281730bbc05c94b70de60d5c07386428173178ca0f85690725025e01180a10bea20c40158051012e182c03092f70bea008c05088310056182c0288061012e1534253861703620f6402e80b9047506c614a83dd00fa2ab40d881c9954e07248f483fe83930ba42cc91251ebe59ac89641b187ba182c555409780a2178c3288231012e07ec05f8099283e07042b491c4813307ec118865100a2028403096f6812f08c432880510bea008c05088310056178c1ee839b012e507c04c856904ce5b9204bc65100a217d401180a1106200ac0309529012e03be09c82670c85025e05086510bea008c418802b00a215ac1cd83dd04620a54077804b183e0b240ea824709c21ca40dc8a2f012e1a0c04f8c4080a3014415c81c881cf491c33a86810e5102660e088af2b01014604c81c9080a505c2fa8023014220c401580e7041a087c308850f092e1184028850703fd014610f850f03624844028807f05ea48545a74051843e143c0d88051039a11aa028c50f242212ec02892150611083604c81c9080a178c220861e83ff0c840e6c36f1532015466d41c98bea008c0508831005602640d9cc9b180217f2028c4bb158216cc02881a681cf4fbc04cc5f500460284418802b0bc6158c2b5860b0c2a05d40508099027217d401188310056016c30595390a9a039c38d80cf033e326c90a83590c85033e7298ded019e38620cfc3f30b3d026605085f5004620c401595390c2e0f0c04c860b0a9a0b8403f867721ea13a406784ca830b01fc560413f8616) (ReplayFast.packedGroup 6 0x4d8c3ec8e1482d705ec0b58ff700fe419400d81bf193e3cc20dfc035038241ca0b5c17b037e410403f81c71ef205ac0e4cddf01ed071e01a913703830f5cb3441bf82f601fc0db81bf044a439c80b816b1ea106fe1eb8aaa836f00d487681b18822063e00d8baa82f745540bd90f9031e06c429b915120fe3a94754801b044a01943e587c3253e1f348ce802522a606dc03e8f691b2204f422280d108fa11fc096862a804b08942eb8239083a226412291b723664b5c92f94cf0c5a071c6578025069e50720dbc2250a6e54f489185ef1b222acc222948c8363063c87c907f205a454400d822500ca1f1c93981b722a606c45ec8f68836f089400d80650f964a7c11c9341001506c600d80650f864674a9e91232e0e0ed20c7d14521f2454483f8185844a5b4a0c0c557291e12d20bdd14f21f245442a896b520fd04fe00d82251f022f2a09bc07d159d04862a8844b075a212c94b9683001504368f28d328093043402481470eb20484816907f06ea0e5c09b4121821a051c3ac8121072e0dac09bc07f153104860a3810d0092008c8218ff7202e2bbcb53410d821a01240a38121205a0fa41b881370a5a05ec87c41378092048487c8147205a0fa408e95470f921fcc7ea8b95026a40b2090c10d0092048409b813f07d105ee00d811d00c605ec3e4413f86e214bc969886f0fea06da09bc10d0092051c0119043202e006c2078180824301240a3802302420fa409b811d170d04de1b8852f25a621bc3fa830d2afd048682190171522103c294801b09a61fc2086c10d028e1d6429e825300920fa41b88ce9027e2b02086c1470092008c821902d206e3b2c80b40498092051c0c28121021a06c409b875906d61cd428d80230a7e063a0bdc7f3036d04de0119085026e3f6c1ba851b02f6087cad887c90fe6002c0dbd6792afd05ee1ba875900160e5c1108c56826f05ec91085ce821b008c0248185024206c40a3800b026e1cd41b8851b0eb2063c0db822d080a008c4659679021906de011800b026e1cd43ac810501da055c116840511962cd42639636826f0dc428d811d2a8e1f243f9957f026204dc10341b18eb2051c29f8049030a1d6428d802321fe1cd40058371031d048609081850092002c08e954724420dea090c1850092002c87b8121041221e43fa837a830b01240a38759004640cc39a8185072e070c0d88cf4830b051c0248759004640cc39a81850a2608b420281b6830b1d6429e8253004640cc39a818f1a6e509491b8cc51a6a0c3c0054049828e012412885170eb214fc0c241b7804606fa086cbeb095e33d2024c049028e04340db8735080a103428b8759004610b443393632b62087c0dfc8cb1dcd06de0a38049021a1cd428b8759004606dc7f7807f030a04ec7b041b78e6a10142068517028e1d6401181b7085a2194437885d0fea1cd43ac955d06f63ea491c835d1dcd06de2068023200203ec6df842d10ca119c548823111962b4403d93c9193615d446f410d8a2e008c086840d0a2e006c021821f05690436206901d085a04ec6d2811d2161012628b81470eb2008c29e81b70e6a34dc3aa94250e9e145c39a8d3706c62f94362804901da1a04339808d021906de0a3840d0a2e008c0db801b01c61fc20dbc40d203a47ec88441b5822e4fda0d8d425193506ae01a905e833f0cbc1918770828f067c0d58147036208e400581b386de0666110819883631d642fa890b0025051e3ac81468357067c3ac80231d7e004a0cfc7590bea375c0094199a6a656c20c7cd3710b633a20a7d225211d051e25e801281b719e495e40c18a461162059d34d01471eacaae402ba2223d5c9a68fc6802700ac0118013193608bc8ff86f106b2093c16482cb056e028ca45810705420d0a051cc9b0de248bc0d9402b8056030411880b28083005c00d8f4c805708c4060948b0026030401584050462008c2a691ff0482090ca8b8139029e04a4672804107120b3c73e8ec91df6006cb1c40418252545c67282430a9a334c5ea80a303b2036c02040a387c6028a015c013018210141188023246e47fc09c814f028e09b4015818f2a1d051e1188cd307c6051a0a7d2110785051e66d8d1b0ec63472060c2310026326c378921f245e06fa009c32b002502de5318a9904ae29e2009c013080a015a050c40508021244247859f0c35015e2f4822f0c41014613192bc8027004c0288c37004658f48ff40518046004c42d8051046218742b59233148a015c01182310c3a48cc2a680a1016e44ac8b0962d22b502de01a913321ea075c89d40a18a7200aa02bc27f00ee0f7460f80a0802708bc02880130046015c056d1ff01370e1483d40578046015ca12955880af0144009846100ae008c30e92331a8a13a40dc8c9b23fe0d6412782c905960adc016834302da0384292809b013e17dc5d985e122b645d40fa916a8027187401185f519a60f740568291051a06d4af68012815b187466983dd00ae008c91980a1183e09a48ff40a1873600d421d405785621872028c22f00a200bc01180c1194a18742b580a12832232471f81b500ae0f546a78439015902860178077032a066c61b942307aa353c21c80aa80a308bc06091e500a2028461580b681b739f456b8d8a816f19eca30802310b606e406d8c9b2a661c0c11b818f088a00ac76e8ec91dca0a0427440a18576))))) (q (q (q (ReplayFast.packedGroup 6 0x2d4ad887c3024222d4a2d9080824346a46d0906e82070eccad840b7816a02da07ed08b2a7a423a05bc4850a1607aa020c16b000a0104041c0b52d6101061cf833520fa12143868123003602d420d80690f861f240908820800b05ac0028103008243f407b8ce30106406c08e8f2300cd020e87e80831f8a03dc08b8ce30799020e87e803521e239bc0b14041816e040c0028041010603f20f3c0fb023a4292020c0b700fa040c020800502d6079c2528fc9021213a20f3c035040239f40b190f482ff4a7c3e6919d0049010605b816b000a040c8808f4d044a4af43e1919d26c6010403e821908364d3429b8fbd02521f120aed63104e5044e0338113022215847d440b7816e040c002807f01fb12cc07e40b7820602dc002816b19c60574288840d085a219c9b1803502fe019c08781e70a6e0c5c27441e781c24f0c46f8b1f1a9e34ac23984791a4e34ccb0d84530db60e345c7417fa14a04247dd415d881a14442168865233a2ea400090c48227158480040fd82ae0c3452b40b7820600140b5811302fe43a4809813b0836395c72a8e5900fe057411295550f864a7c3e6919d11be127c0128073010a000487f8233127617bc96482171f7a03f405b417fa02604eca5887d126c60576809956709663ef2089c16b0206001408990e900520e8c9c681f51f79044e0058e5b0212058c7de410988ce1f0c6cd410382d60424081840d0b1d036628c80d88207040c084c16b0212044c818800b003604ec110836d023a01943e487f325dd044e084800502d6006c0898fd9162201943e1846701ed044e20d950f026203dc75d8b6d0052058c893410982d6044c0ae80810212001408984b282bb05ac002811300fe042403f812b02120574a3d964682bb459c2498203259e2e0c868815d059a38ca0a0d1f521a258d40ae410982ae03b452b40b78022124c57b872f0212003c181820f053a079cb1880b68227044c0b5817f1ee2089406d813d026205040688e1b1fb905fe0b5800502fe044c03e841b0a6e089400d806526c6081c09687c4840f006c11280650f8646a48ce87cb0f9a4a7c20d85371aea35cc6b88d6f004a36847b78f5b008e4fac119824b15e201cc783813102523394b4b417f822600140bf8f7115da456a0bfc537044a006c032807d0f8e49cc1f1961f1b222a942458f6a822705ac0898ec31d8e006c5e587cb0f864a7c3e6919d235200948b0961f22b654f46d0912a8227044c0bf816a83eb216409484930fb25214a5841d1825203846d7854f21c20ab49d8417f8406071c00d822500ca1f0c8d4800b08ce368492a8fca822705ac089802f00362f2c3e1961f02da2fba0b4ceb302c63f5a089c0050a6e0f6468480e1025a36bc585846508ee340a002c16b000a074487e81f51eaa007c08993492035044e87e91070a1607d47aa817f223600d4878840d1cde3adcab48865233a2174987934d02623f1470d816902260c0c2e1417f82fe2c5a0fad0fd006a43c4883850b081a1214103901b0276036488d8421085a21940fa9056840f441cac4886501ee165c0a48fc483a300140b58211229207447ba8019003e4d2481d851129d656fc098814101a2386c7f141d18822081c0e8903a840f00d4897839f0a223a9c432919d02923f8c244814117a2497c2ea820722d9036606c84308423357c1de4209877a1034ab041f58baa13aa089c4850a1610342f793e90afa108411986412b5e1cc400e811282f71084b334121a382227a002c121000a05ac0bd8225006a43ac285848503d642920bdc10302430894090800502d656c43e191a902f60614090c16b21ee0894242850903e900160028121020708ec0b54005842204840b58407081a001446f85112b122ea44328001233a50e40468fbe800b0894206850b090a333c5d48867000a08249b193af0baa52bc8588421253608cc32388df043a0c64081918a842304840b582110477103400d8bac842304840b58225042259347a74211881a142c6678ba910ce005c9b194af1e710486108802f02420f5c10191a1167e038403f4121842205ac11d802f044a048411fc8b5228d048611295b10f8630e4090816d1fad08ee87b8225005e08fc3e18067023208ea11fc02f187208ee0b68fbc842308440b5823b044a01045e587c30f8e47ac11f94c107a508fe8ce8f670946106c97e90b9229508ee87b8f4d00822f2c242841b0f86467400492fd217243fa10ccf4d2c4a404a108c3e30b29083600b84cf0fe10276017809d0029082e3d2942706c6069a104c0051fd1081e21084ea840314dc288807d158107fe37f84d483c3078400b85a727b507d600581eb824633540c341d781aa04f20e6c5d72556002a0dbc253158105ee6d0912082d705ec0b581b7212a424c9f09064839302d495e41b782d605ec0db81c922e6443c2dd8f78839306dc0bd816b039906de0bd81c902f605ac01a81d703d606da0f9c5ef1c0507ae01782252c3e49f41198239222207a621085ef259205b466c41d7a26a587c87641d5882207462d080f6839b06dcb0f90c71ea106de0d8910c82d706dc0bd816b212a41940e68f31016a17ca0e6c03528b641ca0dbc17b036e0726887841100360724ad041b782f605ac0db822521ce59347a841b7a8b606da0e3c0e1167d06fe12281d90472089444c854d0b9a15bcb5488a51156) (q (ReplayFast.packedGroup 6 0x4a520ffd06120fa09b498a415b8f461e9c8c595d9062905360ad884281f302ec02b80f9021e0534246800b252a07fa0a6c0f9029a015a0cad14b0232065207cc0bb00ae03e4005822104b6008c8b082392c8a057a12dc48d093503e600580f9229a55ac88040f980ae002c05d85450442008c12d80f921ee43fc7de80670f8646748cc91b7000e09eea0d940c81f30884011801b00d21f2c3e187cd233a466413d827f236e497c00381310502506c07c4281883a08e420f853507d6120c28087310c5d09feb69914a84f71514b698fd284b7088412d822104f64fc412f427baad6452a12dd42b04b5097e1ca91208177015c05d825f001609e608b855884db04642ac425f80ae02ec265908304be09b405a9085099614d4830801b0c8a01a422287cb2b4e4a5c7ff426da0fa002c8418f272109060638683a1090e5344410885110e6060212fd08304be09b483e88370262420c83780b50241097ea9e908120c202d412f426da106002c05a96dd20c105362a28628817702ec0a68057001607fe08b85451fb9053605d8ec300ae457c11280670f964a7c3e1919d1d8e1f340129161029a54f48ad825f220105360058ec322be089403387cb253e1f0c8ce8ec70f9a00948b0912b0052105c2f7803b03a6453205dc057029a02ec005915d03fe4524110823901c204b487e95b10f86467492f81312bc60d940cc41ffaad643f205dc057029a089400580bb022e06542eb8239083a082c038800117964ab43e58327238506562a28fda8177065413682250a6a019c3e59297253e1f3405d82392aee46cc0ff825c8177107c8a5848d1b823afc017841f0c4a43fca49915901762c82136c00b044a048c38680670f961f2494b91c12cca15147ed8487096a112c87f4195832a081c00542679b221114ad34265891a052c9c39641201615da103c22504ca045c2a2820684cb089429a80670f8646748d4825525ae452c12d958b1b2211cc237939684ab1f0c8ce87cb0f9a4a7c12a425ba1fe05ac8744255a25239fc7418024832b002c091822500ce06548948029082e074e09180670f9247043e191a9255612741f5948f03d5053602b853508460dfc3a1825b03a63adc8a48837039e22c40a6846883a7096c02b81d30016099402b87430a6a0dfc21190f71cae0952132d53d044a015c4e58265022e22d47eb4265aa7a015c3a1853506fe108ca498eaf228e095641b81cf116205360a6963104e60f142f7864083a709540e9425f8aa2156a0e9c1d304bd09564e584690c51074e11289cb0e8614d41bf842304aa3a048908837039e22c40a685ef03a61b4c15f425f8016089429a8265044a272c874825f1f790996ad887c3116a130c892425f822e095212dc00b0442128402b89cb0c52019c3e5929f0a6a108c0f98233080e4bc420c42558e8614d420b812100ce04c43e183471165082e11c82210fa21f5c937929f2aee0c9c12e42079fb63f2c1ca8fbc832b1f0c8ce87cb252e599496b9126831b065420c415fa2020de489540a1806a5534838405780ae01040af85f51bae004c09685f51bae14dc39092950fba0282092c5370249057e02b80410046057c0c68207041608ee01a945b20bd082e070801b081a00d4aa693c320e106360af80570082008c0c68207a12e41947659088831b057c26580570082008c103906320d64edc4328c3901c206347cf4207881a144400d954d250e111475e87f1086a3e8a0afc0570082008c0af8207220644449db8d6110ce00049b1814926363f02103c01b040e4fcc11083e8840f48948b2415f80ae01040af8023081a1444ac48865233a052410682070fe200048db415f80ae01042068511250e10a422288671d7a495c0af82d6831b528c0938ebd011a4384a3f95d9087258740c5818d0415015e020823b00ae418483f825520fa14dc20287212c823e8437a95a70312111410f8645022e002a12ad06108961424242801b085e21da126c1312945015e12684050e42015a126c24d21f24514b5b96d2849b008c126825521ee17a4117948327de1534b5b87ae84ab08e4129c149001618a41108d252da63ef2126d14b22a643fc2258509152605247ed42479102451a11dcec500250866ab69522829f006c0a7420d841a42a408b8fbe841b048c1ef420799723f1c88891091fca4da2100cfdb08ce454a0fac45b216d05ae96b906082bf15340af41219b66019a020c16b000a01040fa8ffb0242080479985b9210508068418ffb0a32103483493ab1f4a124c9438445028304ac0a041f580820014265816b0242420c2888537081a07d4799842910ce21949b1919d27ee043c7998017210656fc987807d274507d683485110a6e103494396b1088a087c09680e12b4e08dc7d3860882430104002908302d64234090850b081a07d41068f3283eb51ec13d8fa48243420c01a9076816f06ac83040839e5210342148865233a4d3498796791f3d0106002816b008241840418335016e3fba041d061006a417c041833502123e7c6f38162816f3c8c17e408381060cd405b9062810702d419a907d090a14240f54041800a05ac020808300fe0cd47f980b502762f8442a80db20de0074796812107ae4682090cff3023a524c840404182d6020c0b58005083602d400d84cb008214dc19a95b102124d8c7d0812902423cb403e87c48243) (ReplayFast.packedGroup 6 0x1d648ff8c9b045e372c04d835d0372031404b8c011a89013e02780250006051c02f803520be104400d809300aa41c2049c0c10669017e0128003028e013c830906f00be41f4202833504f23064929405f84da3eb2027c0250006051c0278055880a151409c404f804a008c001814700aa013a02bc54d27dd01562088055006a151402b81f521d5015e11c8411006a148c6ed88652536467411091b70002024c3f84055806a43cc898801b018242fa027c0250006051c2a2804f00aa44846e5824680ab0154874816b1f7a1f4408c8c9b26c61f7c17d84d080ab01547e5954919361f2c17d8835032e002a02ad6b70729013e01190ff2252065400d82d88077002c05a81d2804b00ec0018025009e41a4703801b006a104483b8529244a10a4846886702c64d8c7d284e52a8d013e012803b009e08ec00185290eb2419c36680b5299621948ce886726c61044032843d0002043c03780e1026213fca5190632a3214cc08695e28087006c05a90e2804b00ec0018025008614a401a90f100aa080c9e1953d18f606740cd911b184e33a411c843104b24a6a02ac5290eb2445436692c700aa00d4878929b046608e488d88df084202340f94055843e031468d8d3300aa2b32021c0250076000c00d85291622010a02ac055034230c412c8cf0804b0094027803b006a015c85283d72a7a06fc858405780760094001836f00ae0f5c9e19669033a066c2948ce880af000c01d804f0e0e0dbc01a875907ca015c294842d10ce4d8c070805f1b363eea012c04f19c600ec0018035023642947088e0d005e4b1c433886d10ca4d8c94f87cd233a3854012823303d242c208dc03b009e338c001870706de10442948ba9085a0004433886d10ca4d8c937929f10e246746cd94af0c0e09843b9806f0b3204c47e1950f2209015e39582c100ad013e01d8003016a5b1201dc04f2106000c00580b50e0e418400d8757210256c495c92ad0f8617542eb91a9210a54f48378da105be00ec83f40fd9b424542027c04f21fa000c070800b06de08840cc95b1046608e43e587c322ba20d496482fb032e452402f8fd903e6119c2119150817714cc2498129029657ac05d953d083e411a05dc129029657ac9c384930a66099480586f11c6213f2027c00300161c1c1b7804f00061c1c1b7803701c204b402f80a11f7a042408b90f917762b8c5c485332bea2e9c2408bb881431c1c111836f0036066409f95b1255a08cc11a85510f96175494f883504c20b5498080e680bf1d642a2923921c24854a37827704523512027c0030eb21cac567804f029218a202bcacf009f0f1c5dd40038176015c02780030046017c20f831b0822132c05094cb04722b6c94d40a1a2e2558488f405f806a046c87a400380be02ec027802300ae028420f831b01fa103c2a28002824b419cab0908a8007532c43393630006418c7d184352a8d000e3ef93632ac23e7c98d8119000609ea07ec14f20d5028601a905f0822006c55b80a0814f0e14ae3405f80be015c05d804f0046038420f85450a6a029c11c95231ac2238c94d8867000204c410f936300c6043c0c481a7041a58e42a68cb52bae1872053c4110a8a029c7e390b104420592053cab70036532c43393631fca018a02fc0bb006a015c29a804f0bea375c011854500be104405382392a463584471886725360004098936304425a44031810f158a024a053c03521e6006caa68ab72261017e02b854501c202ec29a802307b21044a65886710ca4d8c8ce80fd236e08e400e8c7d00be029c83d83612a7503f601a90f31fa20494aa49130819b115c07b404f819a013c26580570a8a038405d8335036203f4834908d1c0e3e9401a8411091a04b408b90772a8e107c3e393631b8247ac43393ed0852111423e847b2c6a02c457290072bb103f60d88057019a02ec2658335016a07fc2a2841101fa3e7c9c48d9a81fb1044017841f0c4a14d402780e100364f846c887af25064fcc222847b0a9a11f407e95a706e6400c246812d0e321c7c1fa8dc12c6a02c434690072bb2152c44b83c5161907fe01a905f20e2006c23493f320f106c606680bb0362357c83441b1819a015c05d854509fe0cd405a80670f92470428e96d30aae3e7a0c5c18f21d503e62089496819b033405d80f9223a046e56d90e681f3033427482230176015c2a29615062d033607c80570a6a03845168ac1090211dc23e8aab159a2af455a95ff019a232207cc0570a8a02ec07c80f7006a089408d90a5083e49f4119823903e642c208dc1b101ed03e605d805701f21514110811b179e3f120adc2331625046e11090e681f303e402b80bb0236056cb0a8d9a82b7088c2a280e1278607fc0ad8411031e3f1c11c927c82b704b41a480e11b5e4f0c017841f0c4a14d42a28743116220dc0e7818b263e056c139871f078a4dc20ffcfbf2c3e3f8208dc0570176151401a822302360f9408b84268237439c7dd40f98176015c2a280f901ee046c208842b10ce4d8c05a892e831b0f94ab0411b830a3ea207cc4a1080e02ec02b80f9090e046c55f829b19c503e62a280e103fe4f0c0c6841101f21284111870d04b63c9c7e3425b84ea13ea0c6c54503fe128446f808b0a6a1514211837f031a07cc20c834908e907fe01a8d5f1f7503e6ab08fc48177015c05d80f9099607fc250848d0dea))) (q (ReplayFast.packedGroup 6 0xcd400d8003012e014c33190e7008a17bc10f8227042e41dc119863d0c6e238c01788df07aa04c441b8d4e80a7008c2f4822f2906227201dc047004a00ec0018025008e02ec01180432135011e012800321020ef483e80bb0046420c2a880b50f5d011600d841127c212a201dc41102490096001803b008a011c0128dcb03ba080c0e38225006a393472890f3214a08e4060806704163852012c047004a011401a803b2a7a1044001865321ea372c0ee82250a52438c216800110ce21949b1919d00ce4314286404780760114001804721fe396472a8dcb03ba08940608bcb00ce00048db820b0015011e0228025007654f48748003004607742f78417044a194c880800b06de34a411992c9008e3ef48c581091b3643e43e185330121011e02280250076000c2f58e5b01e2028201dc025000602ec0018025008a011c01181dd010a08942f788df015a532c433886526c646745e580670002043c01784210c4a009400180970a6e03c420880cd00de00ec6a7813100a642f495440858006011401181dd044a009402380350822438ca65843d00022194286919d2189011e01280030176033c0058003008a008c0ee8421005e396c01280970a6e03c42f788df008e02b404280e11f7a04a467289cb0076353c95483d500a618dc07f40e18212045c6cd90f90f86073c41b919d23320f1409880f501320f9cb8240cf808a0094001809721d202ec26e90f91b420e8c42c8fbd0fb20934a584053834e014c0d440cd839e20dc1e2813102b60262022c045004a000c06680bb1b96031a066c023008a031e00d80bf88222eac06640ad91be00bc07893cf018e02b44588d4e815b00bc210862502b901160228025015a000ca2d80bb81e2025c3318537017d02b60228025000603c4a9e80972d6e56c43e19199005e108431285ef0046237c042800b015a02ec7ec811708ce45444588b471b22087422280e1025a092c1f840bb805e10843128162815b002cb5b95b10f86466429b802f08421894a9e85ef11be0214056812d0116040c2a685511fae045c2d588b1106e2d1cb18821d037a092c1558344815b14dca9e80eb0252040c2a8816880db4ab437f8266808b5adc0368025008a372cad880ad072a002cad887c3233a000c0228dcb0cca1284894915d296204c4a878207040101b6b5b806c8143124c0e8406dab621f2c94f8003004a0114329800b00da08cc157815e80db00940228dcb07ca56c43e185ef043a028489380cf22a214cc05d806c819f1f04ad840a18bde087417d800b004a01146e5800307ca56c43e588350f86194c05085330176462c0488fcb2256045c0ba40bb8006194c05d40a1ab621f0c8ce8003004a011432985eb01e2028424994a303a204c4a588e848143002c01b80a1225645541d18fdc808b000c07880970a6e011433180bf880a17a411791ff0e420254a418385049e15ac2b181b905961efc5834045ad6e008cad887c3233a011411991a3224a587c8934045ab621f0c8cc85ef004614dc10e83e500160bec02280bf139620dc3a1813101222db47e580071c8902fead887c3235222d407e9126808b46a48ce9125296204c441b8da1229d00960128003008a033c05f80e7221208e401a90eb01de440cac4929b044242a2073d109004a00d4875800303ba198c073824481df00bc20f862501e217a48ff822f013606ec30683a8819f02fc02280250822052410680cf1ac2147400087f0819f136c85840bf800601140118025082205240ee820d084d027e11280c100c9013e8cf925e808b009404f80450046006c873821f0442434c2f4804f2c71027e6af8024811f08849f9404f8a9a520c0dd404581c2009401a8045009e4f0c1f2818b225d013e02280e12786063401240458006198c0128035080e17bc0a48045009e02f48dc80be809f0f940fa40458006198c2f78097080e038401280f1008a00bc21080bd0c4a237c241804f011e02c4087829a811f022c21085ef055a0aacad592c92316033c2c1864a809f023c04591dd0d0e027c22a91fd069647cc0de86a90a6a1d0c0f892a90f41011601a83e5008a42ec2ef80f6808b088401a83e5008a10f201dc1431a9e582a012c003009e1d6404b8dcb004a43dc001804f0eb2025c33290fd2a7a43a401484170075028e0518af0804b000c0278759012e372c01240e783b2071a012c01b0006013c3ac80970b2200dc332953d004a4524890822517960de42f787cb046608d494f8835043a0bec005836f0e0e039c13082d5027d0096001804f0eb2025c332953d030a009204bc6690046199a027c003009e440487b80970cb2194c87e81cd21fd03063e5817f0f85025e02790fb21ee396c0018097004643fc11c888121d247fc64d822f0bd2237c04d81bb0ad6158c30680cf03ca107c12990f8812f013c00184070cc643f400582250c4e43dc72c8e552202048c38692ab00ce0fac2ec85db0f9207ac8e08509096a43e423d847d088e1d0c07780e111ae1cdc5928995164d013eb5b8003009e025cb69914b28b6097a056c255224d025e32996d32299024e2a684f0809f013c0018663003605240058629044201a43e391eb015a017e02b82d6809f008c02f8225009d017e8a484cf2629013e0118d91089608fc8a44025a24e133c7d64003809e00940018147083e0c6c01280030046) (q (ReplayFast.packedGroup 6 0x23c79d40158032008c00a8f47000e0884019802300320054ad8936310ce4b8479240338066008c00c8015000e3d1c11084110032008c07b84ad250500ce011801500323ddc00d803321963dea019c0150032008c7bb85451e22046402d4015800e0054006801b081e094400c85f51bae0e7ca9193f301ee023c035954b10ce21b410f9645012235942a6869f0f9a314c04b857b0e461c6c8ff85910d1a08cc2198042803b17a4019821b28ba481200ac019000e548c432919d10ce4d8caa380e9011a46dc00e8014811f006c0474073993647fc16e835910910066b1380188087010c2ee88230c5e18b437285431049010e35e86bf0c61001e039803501fe006401580071e7603ec07080b6800f03fc07a8007008612ca070c11d0431010e07a8043005659140104007800e01cea9c8042800f00d407f8043003200ac07080fb27fe3c1479d81170b9e006c09a87c301f246748cc800700e603cc11982fb25cd03860158019008603fc07a80e10041046eb5292e72a660a1a070d64501c2049478b40e1820e551c3e1812901c23c4408d8f0a81c3551c3e1821901c104a654892b11e3d04967808f2107d1046e28c840f0036041c3f840a58262029207fc02b008603d407f802123fe08ccb76950e821b196c85787210025041e08b81ac81ff00ac25e804301ea03fc096822b0042514c08385e90482090c1378271243201840d1867b27a903fe2a280430056008407a8043045a03f62f48405025a182492740f58056010c010802b0032010c25e80f50046104400d81771abe35ec7bb944921c601ac7ae821f0a9a53e464d830315e605b207ac02301d24c5410c8f7681c34ac47bd405b8036016c7bb40438032010c0708f330056104478a80f1816a5c2a070c01900863c540708f31027614640118f35081e561c6d2811d0669038600c80e11e5e00d4b228f2a81c300640218f15118200aa021c01901c23ccc021802a81c303d400c80231e6a103c015801b01e23cc407b84cb280e145c39a80e110da4a0c438819f066903de00d872108562e4cad040f1880a123455b853301e103d600c8f2f00463cd4207956100550066015801921c6104410f8b610a9a515c27140f1ad92132c4339406819f1d0c32986408177166c60d408387c614fc5524031880a0152015c02b1e5200ac0188023019e41a2018c02b003e01f4835840f002e00c4831933d1fde03c4834808307c602ec5554083805606ac01890631bca37842c8856704c64af410f866b099614a4041964520c903c683580b52821033e20880b51c9d00ae01580cf01df00d47a540cf805600c47a795391eae033c075840f1e3259148ff8c9b046612cc17d94e11e0503ae8ff82332c8a3d446b481632a0a3c0a067cf57019e3d541158f39044e3c64207811d05fa41b40b787c30a9a04ac175919d1e060074a7440cf9eaa35a409681631e063ce41138117045641b45ac8a350a9a0a0c3e740ad822205e2037c227259900aea9c802a80ab1c8432e80ac805700c4015807b00de015400b8c9f00de103c00b90152a4645fc727886710ca076410f9363233a4fdc962810f046647fc9cf828b050e0fd4200839d0cc101be00b806e80ab015432d840f00f6005cad0952322fe087c06781d905160a4412196f680ab103c2c88017003e03c499e901a805700c4075805501ea00d48798e7501de4444ac48865233a058c01540ef81ee104488d80ef1c9d03d602a8ab901e903de299848d080a00d4b22822d0bd204cc87a839b273e1514062813904e2137a07ad52310ca467400b917f03b24b14119840f2b42087c9cf80758be201b6ae087ce80ab12f401880eb00aa03d488d865b080a00d4879807500da447a07ad64d01df089c858405581d601540774075ac8a012202ac65b025a01d4009865b00a901d632d8537158a0e3c03a40ef81d6164401a80f11cde43c40b180ee81e3103c00b93f32a46089c43288691c223834a3440ef9cd239b47e280f704c606d2075d1090822393ca918865233a4b1411991ff220e039e11390a881c3103c3f840cf90d249cc432919d002e4b14a14823303b20a2457f828a80db1c84056403180623ca4018806c819b08ccb2b406d882201b419a40b7806a3d8a056c5e9079d0286113803a812301242744085844e07aa037cc9f203900c625e803108223ce409195391eae3c9c7aa962f10ce21949b1919d00c60004a2a40319da601bc20780350942548c7278867043e4d8c9fb8123041a29b480090a502da17e401885e680df54e4858812303bd01b6091943527ed01a604b853d036d014eb328239114220449a040478eb2194c020404599360c1400882a12c624fba01dd2ab07d607aa012d63100b1000e01d945b0006009405b40038076372c01d800300361044871806b043e15349bc40038006009419a803b0b2237cc6f79083016a011483e80470996199438386272a7a41bc00d8065255a49dc6c887c30bb2176c2a98449233a46a444391a309ae223c10940478036009484180030ca614dc84285d700d9011600d81230e1a01a495187c907d635fa01dc025007641840018335008a008c05d803520be418c33680ef0822419466781af1b4a111475e9518808b009419a9061006a417c2088de720d202d4022843d022e058c7cf4045816a0cd4336843c8077011c01d8035004a) (ReplayFast.packedGroup 6 0x48a9415b80023dba0a7c001229505260009160828f000483f414580023fca0a1c0011fad04fe000903482730004815413380023ef2094c0011fb104960008fda822700047ea410b80023f4a083c0011fb903fe0008f0681f700047e540f980023e8207bc001210103d60008f6a81e700048a740f1800240ba077c00122b503ae000912881d3000489140e380023d6a06fc00122410366000906e817f000489540ad80023d9a051c0011ee102560008f1c810f00047964071800235ca02ec4051b2615c46c14057a51201b202ac5130145012e0008f2d11023d6a01ac001210241847569082800f04b4003402d8002000c7f9400783262112000c087000e372c0008055000e012c128800300fe1044b85821f0059000602a8007006a0004043802321e600bc02b4055800e012c128800300021044043802315de4f3480e404b8002021c0118007009600bc02a816100ae01742958ea710ce4d8c071954680bb001c025802f00aa015c0008411010e17d46eb802325c2219c056936324ae551c9f6811d088a390c00c8fb680af0004208808700464b84056816d1f8d0156025808700460004003805500ae000c7fe40578036001c01780010822021c0118057276a07b202bc01b000e00bc0008411010e008c9da80bf2086144408595b480ab001c025802f010e008c000901d276a41aa025c0870046000401a841121e63a5c83c913d0036012c07440018002015c0b0807f00aa00b600380870bea375c01191ff01360e140dc824f05920b2c01683290049015611780868003001c0438dcb0002015c043805500e21044a91940300b901c608f811d21510176433886526c646749e3806280ab015c02a8e67006a43bc20880870bea375c0038c9b23fe090c46f82fb04660114a708fc280ab015c043803502c2001c8ff823300aa00bcb2288e302da0c3202ace5300950006a918865233a1044043800723fe1be4119854d00e20004b1c404b87b2021c2028231000e07ec2fa8dd723fe1be402a82430482474c02e82710095015e06f801b01b2104402b80952b422bbc154409581b2015c00380fb00fe070406f801b0822021cb1c95a10a9a087c2f4809480af021c00381fb01be006c02b963881bf03bc06c80df1fde2bbc1b340df81b203bc208952310ce21949b1919d01d6037c80a8071000207f403140efa806021a06fc0d9010e03bc06f901f180e0122077c0d9017e03ea06cc087000e000c03b80d881d7001c07780fb005e03aa077c087000e03666e581fb01b103ae00393b3010e08c416840e9806a021c011954d2261037e0188086819f05dc00140bfac8a021e067808703aa001c0678251000602fc57790e6819f02fc0438dd7019e03a47038411006a41dc460908d0a564b849438867088a4d8c00c80de81d3008405f40df8b9e3e92067c0bf0042021c00380031ff502fe0438007017e094400181d5203502fe04380bf2036033c8838007006a43c4017855f02da3f12067c087017e406c9708087017e406c20885550992369205fc08720d200d406790f081234cdc22884cc810f1044043818f010e001c1288003012200bc20882250856219c9b1816d022502462088251000e000c01a81e7084d021e00380870122000c03f81c1017e001c00184110bbe03c47fc40bf800e02440018fef082202fa048c007010e033400381fb010e210411588df00da19f4045800703f601b42f882172336090c99782ce810f021c0038003006a417c7f8841101e1021e00388410042021c01a800703f654e411586f921e615342eb80e901f6037c04840e98a9a00d40038077080643d42948ca901bf089c852408781be03ec01380070df21534a9c803521e6175c0488227010d037e003822b03f601b42f88217048619f41ec80de81c308ac37c96ef025a16dc0c98cd281b336dc00340cf800e5bac2a440cd83f608ac0a281b8817f02d481c83348123024430040a5826a5aca048c41111424a5c974886d2aaa019c0b3842c8077124c212402ba336508a00ac32903710026171868c800f001c04880ef000e024405280bf000e024400a802b0822002401d80a5044a14a47ac8837026210ac5a190e2814b001c04880cd1e3200540158411044a00ec6b4842d10ce4d8c0b180a500cd0336295800701220054208842d10ce4d8c17e8f38814b041c79c4009800e024400a802b1eae103c00480cd1ea1002600380911eae103c0158015083e08e4004822500ce38541058f388077001c0488f4f0a3a001c0488f4f002a00ac112803b1e710026003802b047200543e19363233a002492f848301490336ac4886d10ca1f348ce9320818f03049ed4015806a005406380071e950056003802b002a001c01580c7006a008ca1e90f2818f001c06380911ea9031e06380912c8a008c003802b1eae3d4406c80eb1e31031e04880c7000e00ac0118f571e9e3d4411c8ccf2536088479c40c7818e107c0118007005609441178c9b23fe00741ac95c72cd9031e2b380070056094401184f0817f14447a840b7804614cc29b866700250246003802b28be005600b80be800f00540638006811f108c067406ba79e05ec1f1405b8e0e0dbc301825d0ee21754066404f86da0662019c5cf026a013a00cc49302560234868960b22ae4fecafb82ce802b008c00c8015016e006401a8015000e)))) (q (q (ReplayFast.packedGroup 6 0x17e64d82fb017e071c02294e1020d0146010817a80971be42a6801300a2012c02ac11d001501463e5929703da521a025c1ed00cd010eb3c8132803b06d4a5081288027004c00b8001083a059c010823123fe08cc97e87d10fa6495c93982d710be50a2009c013000207ba009c013000202540dd81fb003a08c446f932f011602e200ec00102ce006c11885910c4e072c1ec8b190ae6078c428885724ae1ec411e82d7027215347be80ba802b51440f140138002054a006c1fb04560eac08d40078006062a000c001002e001c028841d28064bf43e8936300c6048c0054001800e0144000800d031608240c6400d9b96082a003c01300aa0144003800d0bea00540d080430159005600980510c4e13dc096805f00aa004c03e8051000e003400d85f5000210741f18015008612f405b8aa50f8a144c14c8072802b01f4096862703ce07ac04380f5016e08e40258a7502c6026c1c2822f003a018400a81a480bf004c02a8051000e00342fa8001031a010c0a3401380da0154003801b00a2004c05691ff046651cc2de87d103b2495c02f401380a20004053805500a208c4096819104a212f4000810d01620f8c0fa80130c4e2ab436681c723fe0904121807104de4f540b181a2814f094425e91ff006209c4009407184a212f4086823123fe00c42c68013018a2aa4135959280db0004028800700aa094425e8231032a05dc096810d03220f8c00980b1032647fc36682711559015600380cf0415001e0038051000205d40b7816102ca062c00b940328e61f4c42984b102f201b40d4870b02d204b40b18ac5026601540b5406d831600040b78051280651cc3e98853096205e40b08231025a06440b585130166058c099400780da05d40b28007000501b6000816e80bb005c3e2405180a20944001805d02f605fc0c480c7031501460288057004206ac0ce819f010e072405a837d04c5015e010800280a312f40d480510316002c0bd800102de10741138109257a1cec09987c304664674987939f02621004381405182f6175c000816f00a205d40058509090a061c439931d277205e2028c00102de001e03b8161054e001c9dc81330a0e0a3c0bc404380360e7c11c841d162e1c2c3e887d724ae1f341d8804327d90006070862700a2094402b805d0002585c0a680e3083e17a48ff822f2906029c00e83d11f720f8a000c0e100a2015c02e841d045e000202ec01b0472094420e820100e1015e26c818b162e005c3e8936300ae05d42d1806280af062c00b800b262204cc0a5950e80a3038420e805100ae017407e889b262a046403640fd913601f404381a1080a07c40fc406d8a8a03e202ec0e100a212f4108806c80af0144070805700420774043405780a212f4070806d0b2205dc0ce819f010e081c0d54051897a038402b8161031606a4028805d02ea005c2c8818902fe13642d18ae680bb08c42b3865b196a14cc02e405181c205ec0c58591031205fc005822700a102e66ac81fc800f01dc00340478046011a058d1d701610016128800480eb0b1405c4073a6c616d2036c057003610740368087034203dc03e853303e21f140fc9257080a47240d5406d883a008411880018a8a47fc2f4823300da4bf43e8936324ae551c9f6810f088a000403986090b3901b607e80ac80af015c20e81a90316005c2a2813302324c6c86087c303b2467497e82330456085c8ff807480af06a41f1818b02ea060402b964502f5015e31383e3031606042a285330bea083420f822b00ae0fd49cf921904d21a04036420d8a8a04cc09683e3147a045c0054181802e05a431381790ae6351c0ec87cf045603f4919800b18c2089c0bd414d829a0e92070c20b01c2033c250841d00065bac6e5817902f600a42eb85450266002c000818081c30384067c591019d0386001816101c205d2105ce370005081e05a805083bb10740ee823904032cac39d41dd802e07740d541ed844e002a0efc021220d0776658800a813f07740ef81a1013e066a038c08700e207b404f81b6834701840d1403d8e1a076c01e41ff82ee05d20fec5e9045a48148cd83be80871124227804283f3005c24685332d921f1207ec54501f907d60bb8168816322bcb0d80b083df05dc0b341538042059a09dc13b0225015e24692b504560b8c02b928903f207bc8c181f50486054c10a830723164b6a0fac0b9059d07ceaec8d2f0371015e1158056823708ac997811b0486090425c411b8456046a012c02f11be326c8ff822f01160d6404d80150049011646f8c9b06060112000c0010c51070e00081c283e3000437a4105800204120f6c0011add07ae0008d7083d300048ae41e7800235d20f2c0011d45002e000800a83bf000475041dd80023a720eac0012065074e0008ebe83a300046e141cd8002371a0e3c0011d9106fe0008ec0837700046e441b780023db20dac001224d06c60009150835f00048af41ad800240c20d5c001210506a60009060834f000484241a1800241f20cfc0011be506760008dee833700048a441998002451a0cbc001229906560009144832700048aa418f800240b20c6c0011ed1062e0008f4c8313000472a417f800239620bdc00121f905e600090e882eb000487b416f800243e20b5c001220105a600090fa82cf000480941658002395a0b0c0011cb5057e00090fe82bb) (q (ReplayFast.packedGroup 6 0x14c40e788370e86118c22e8155057a0d7c1aa835b010601cc3254019800a004c1288011010200641ed83b709ba038c59581d6803304ac8b49239000a108c009825100220204017803506ea14b42f7830100160e5c1108a69152e083c25f9591003100d60d78051014500bea87812b091a108c29892b5006a4abc1f18a3d154a05c40b98a2b112a2a52002c01304a2004404084a1005e001428a852d036201940238192805f004c1288011010204aca878b412bee0324065806b07b601ec0298a2b154611cca55401d83262d3405f4011805e0134008817b00360072008c013002200bc026805f04a201fc044809106ea00dc11280990a8e22d43e5929f106a58fc130823503b201640078d910f5e111416a80ab021e465c0054099826600e40bc404b81220dd426c825100fe0004098815500960cec1af835506b61d3406980d714e62a1c54f8235052e1b9c35e87f708e1017e0e788370196017a044c011009a00bc00980d101ba017c044804b0a5a024608380bf049205aa044c1350266041c2a387c90fe604145ce404b80960dd40be87ef0fda4d8c8ce94b10a8e05e2025c107017e0444025405f906e56340aa404d805e004424684230026094403f812b011a45a403d804d0a0e14b495a8089015611140c1805e811304ac24690d101ca16a203dd50f026205ec0da841700522db4005404da472543c046812b04a2013405580a9088a060ca37822904ee017c08086851585017ea55816a809b543c0a8812b091a434491c808d04a2039402f839900e201340fb86710d861b140e3929302010136026816c80e3094404b807106ea2a6202fc0e5091a108c2988183256a017c057402f8022004ca3d802f025205ec09a81110b9e494c3e487f3101e002a017c25100fe51ec211802f0c4a54f403d852d00e2073c231852d0a0e094400081cf106e1d0c22e8155057a0d7c1aa835b01060264039c3c515122ac40398a948107123421183f50bda024203dc423005e1894a9e825100fe000404480590136020c0e7846300f5026e246812b011a543c86880a9065a05441c04089aa7a094403f800101ba51ec03d8083812e0894041837507ed020e0b588b501dd01ee3ac8531106e1d0c0aa8ac706aa0d6c54b8a8d00e70db4044407182d6587c077406d8a6220dc530815506be0d5453b8257152d0046036801103622d340da40118026094403f84a1002201140028515022603a41128111024100460088b4080db004c128807f094200bca9e816d000a1454031c065036100160ab80450026000452a853f0eb2018c002406582de587c07940638eb201140ab8a550f2a1e3c3cd878314b2296c5268a5d0d220db41b4952e80c31454290819480a705bc5a6817880a308940eb4035884600d2027c0d5145100360df800c80970f04a584035869a124c228949a8067044406a80170e660292015c017216a018a009c01300a206aa009c0330026006c000802b0042069c07c81112942524c06c953d01ed00ce009801b011a00ac01088df01b202d4b698065034200c6b6787c28057004c010808701aa02d409e40258042069a00ac5210141004e0d480012a72057a000c02b002a004c00080310c4e02546e28145037601fc0b3823915de0de401281ca806300ac0098001028a07340e881ad02ce030408a402b806200ac11c804f001500c6029802b0062004c019801b034203e49d594a1028e591406c403380a600ac0098335023a006c20e81a12a1e04c42c29496806300ac01a804b006600c4094950f0262497c3e89363165656c2025c03100564e840cd4031805600d42eb8239083a00c4250801b0a8e22641128245009e4ab41ca804b0f96154cb4c91b3253e32bc370963f119900c601580130062006c04f4031806200d202fd39d0651014e9d0802a806b004c000807f002600ac00a808703564e840d0801b00a603640e080b50069014ea5080f92a1e002c05a8131023a0482015c02b02c2059400a818b0026000403f86271936372c8ff802506b2026c1ec8f3c8097229445587cd26c62044aaa94cd00cd00ae015817b031205fc11280c100aa019a022c135027500ae00981a8802b00540098001028a000420e802a8063014c0054015802a005c009841d01aa2f7c4018239026204d4a8780f8802b004c000841d002a0514015c23915de1cea00ac013083a03543ea8bdf04720682009c015008a062c02f802104621644000807b0096004c01596450062063428a808280bf005402281770315012e0098015008a062c9d080ac808b004c06a8017083a2f7c4018233026a47fc01081330026035420e8017100604c4a87801301aa005c20e87d5292a2f7c3de823326c647fc010804501ce4af2024c0d50a424372022c7d503bd010e2968521032d00ae07a862702b2038a00ac015009616446e58048802b004c015811f0df215341dd801502d2112ca094015805609444208013083a4e8402881612806326c00a82fb02f253840228132805700ac2c88dcb0092010c0ff404982ee05ea021c0cd0b22010c0bb8178808716440098177001604740058227024200e4021402b8df21534009802b02ea0154a48402b83ea1be411581f303f606e412888410026000420e8627077601442f4803128a6326c015835d018608cc00a805f00c2307c024964507b1018630582710201) (ReplayFast.packedGroup 5 0x6b40b3844b004e364457781448023001400081d50022001400e8423091a00ac1d3801300f2005404a802302ce06b40a28017022a2bbc09e87cb0f861f1c6c89297253e21c48d4927308fa11cca14958b03b2002c0e5857d00ea01b402d813e8027004c010402b802200140098021012a059c0a28aef1b22161c09e4021800a07ba009c0050b22004a00ec0150b220044002809502ce063c0bb814515de036c25980ec802b0014009c02302ce03c40d6961f00420512008c013000a2a4401181670022006c078953d039605dc0168aef06f20e8c3d78233031e080c964854d0bde09f40de82fb001604140e182a30661004e002802302ce0044078953d039605dc0168031022900460d680212c3e00b2002c011000a004c00a8001024a057c088801b2a8e52843e480eb23824c94b22814e802b00440098001024a057c9d5815c80270044009800102b60154015401380260044000815f2742053a009c011000a0004202800b002610241fd950f0262124c0af811d0036525c01480eb274a38740a0401389260b7400240118046001600280010022053c0f4801500150046000800503d2004c0058223003a0d94128807f023a019c3e487f3005e04945bb813500720044149880f01d6056c04e8a50805f124c095808d21a24dd200ec00b000200140f4801d002a053a00ec001000a07a4009800b04460db4128807f023a019c51d87c90fe604ac0928135101e494c0af4011806e0944526934f009d001600880050016004c1b6801d009206dc0c5870d096d00760cd805101590046009825100fe004400e8005025d007600e8011000a00bc019811f0222042a019ca31026a042c07d8fad026500be0098005002200ca00ec01d00220014009953d005d00ce128800b26962ddc1b68a3a805f101c00c8521023e290c0178a31026a04a4099961f028500be21184ef0631007600880050026094402281570a76018403f8a548023004400283ae803305d40cd961f03310046002853b0026094403f801100860064a9e801d06ea4f8a00cc25100d10046002801304a201fc29d804700c61454a3d83d9154900160098251002202040028019005e0f6c02f803506ea14b454a8b2300660f6c12880810096014c527402f803200140098011005e00d4296804d006704a401981b6809b004c00882510102001400c802f006a14b41ba848d084601340298a55149a295c18c84bf1646025c5288a4f0b820b9c2608a5880a704d402880fe809b004c00882510102001400c802f006a14b41ba848d0846499418c923b152e01c454c84c509e613d408085c1040900be2468423074e094404080010eb2))) (q (q (ReplayFast.packedGroup 4 0xfc001807d159e1c1c005400f8a6614d40f4815f0292053c01f8705000604da004c75903d2057c01f8040800f008c00380092a7206a401b807d02f617bc00b8bcb0f9247043e39273044a007c002813d01a2002c007817502461c3401e8133024e023411b947723fa292a007c01717961f0c8d49363000a04b40078179082e368402e853302dd003e09681e102d2005c5e5936302c215f40b18133021205bc047853302d601bc02e4009aa72003c0d58b2b0011003ea9c80b50013001ca9c803700fa007c00292bd1b2204f48e696d30f861f1c222847301a215348ce91a924e6592411b958b256607640de82ad0556003c0f284070342006408580df0bd64d34210819520060022007c2372c9204b4055800f07b6402c551400f8116003c210862500d656ac6a792c92d7622c4a5e4007800a54e40018007036e021c00d8bcb044a1f0c8ce91a9002200140718417005252c4b698da1077204c405683fd0319004600295390006001c0db808700fa089445a85ef00362f2c3e491c10022101c05680bd0896120c009800a802303d42be85ef00362f2c3e58835044a079c0f5812d02c603fc0058109022e06340478075116214cc051937706de1c1c519810303660ce40e282d4800b0004002801103a9004e091955a8023001400881390046) (ReplayFast.packedGroup 3 0x1b345cb800b022e04940b1808d0075000e0038001000a000c03b81d3001900260088001000e002400780131eae442488d86ff002e001c0028001002a44442a28fc726361f1c3e492732382076c9df4015800e00042848485010a42c2009c007000207a40a781850049004600880070002057a008c0570009003e0038005000207a40af803f034e000c03e822502b6364409e844508fa03449fd812d00160494084811702ba14cc52140098012001c002800103d2057c01f81a7044a3644b6984452b4e053a004c007000a000400481e902be00fc0d38665044a14dcb69814e801300040028007001e00240f4815f0292)) (q (ReplayFast.packedGroup 1 0x1c0048003000a056c0d3815f0016088404991cc800b0004003800302be002400281770b220f8c0068211029d00361188591037e04b40c88149018a) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41274 : (runProg 6 (evenMask 217) (s41274,get4 s41274 0) p41274).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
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
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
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
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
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
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4267 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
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
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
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
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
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
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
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
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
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
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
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
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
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
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [23] [24, 58] 0 1 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 51] [58] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [24] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [58] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6661 := (m.poolC false [45, 53] [24] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6677 := (m.poolC false [46, 53] [24] 0 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6695 := (m.poolC false [51, 54] [58] 0 0 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6699 := (m.poolC false [51, 63] [58] 0 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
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
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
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
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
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
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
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
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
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
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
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
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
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
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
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
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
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
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h6 h7 h8 h36 h38 h44 h56 h71 h74 h82 h85 h94 h98 h104 h108
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u70 := (R u6 Z247 6)
  have u10 := (R u74 Z459 74)
  have u81 := (R u85 (R u82 (R u65 Z862 65) 82) 85)
  have u18 := (R u82 Z883 82)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s41274 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3515,(R (R Z7434 u94 94) u98 98),(R u1 Z3 1)⟩,⟨(R u82 Z1030 82),Z4656,(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨(R u101 Z1901 101),Z5352,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R (R Z2776 u38 38) u56 56),Z6478,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R (R Z404 u71 71) u104 104),Z3757,(R Z7663 u104 104),(R (R Z404 u71 71) u104 104)⟩,⟨Z1245,(R Z4831 u8 8),Z1245,Z1245⟩,⟨(R u44 Z2242 44),Z5567,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2939 121),(R Z6570 u104 104),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z660,(R (R Z4036 u8 8) u56 56),(R (R Z7747 u98 98) u104 104),Z660⟩,⟨(R Z1473 u21 21),Z4995,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2432,(R Z5761 u36 36),Z2432,Z2432⟩,⟨Z3160,(R Z6768 u94 94),Z3160,Z3160⟩⟩,⟨⟨Z806,(R Z4356 u56 56),Z806,Z806⟩,⟨Z1632,Z5140,Z1632,Z1632⟩,⟨Z2630,Z6018,Z2630,Z2630⟩,⟨Z3297,Z6880,Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3574,(R Z7453 u104 104),(R u1 Z91 1)⟩,⟨(R u6 Z1109 6),(R Z4720 u56 56),(R u6 Z1109 6),(R u6 Z1109 6)⟩,⟨(R u101 Z1996 101),(R Z5379 u36 36),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2803,(R (R Z6504 u94 94) u104 104),Z2803,Z2803⟩⟩,⟨⟨(R u74 Z497 74),Z3817,Z7686,(R u74 Z497 74)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z4859 u8 8) u36 36),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2329,Z5636,Z2329,Z2329⟩,⟨(R u57 Z2955 57),(R Z6607 u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z687,Z4124,(R Z7770 u104 104),Z687⟩,⟨Z1513,Z5039,Z1513,Z1513⟩,⟨(R u44 Z2448 44),(R Z5788 u36 36),(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3198,Z6789,Z3198,Z3198⟩⟩,⟨⟨Z823,Z4448,Z823,Z823⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5165,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2674,(R Z6261 u104 104),Z2674,Z2674⟩,⟨Z3313,(R Z7335 u104 104),Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3620,Z7480,(R (R Z166 u8 8) u36 36)⟩,⟨(R u85 Z1175 85),(R Z4760 u8 8),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u121 Z2109 121),Z5431,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2853,(R Z6526 u94 94),Z2853,Z2853⟩⟩,⟨⟨(R u91 Z546 91),Z3861,(R (R Z7706 u94 94) u104 104),(R u91 Z546 91)⟩,⟨(R u91 Z1385 91),(R (R Z4885 u8 8) u56 56),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2367,Z5677,Z2367,Z2367⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z6624 u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u7 Z739 7),(R Z4216 u36 36),Z7795,(R u7 Z739 7)⟩,⟨(R u27 Z1559 27),Z5082,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R (R Z2487 u104 104) u108 108),(R Z5857 u56 56),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨Z3240,(R Z6834 u94 94),Z3240,Z3240⟩⟩,⟨⟨(R u82 (R Z935 u66 66) 82),Z4520,(R u82 (R Z935 u66 66) 82),(R u82 (R Z935 u66 66) 82)⟩,⟨Z1796,Z5199,Z1796,Z1796⟩,⟨Z2690,Z6313,Z2690,Z2690⟩,⟨Z3359,(R Z7357 u98 98),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3666,(R (R Z7644 u98 98) u104 104),(R Z193 u66 66)⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z4792 u8 8),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2211,(R Z5468 u36 36),Z2211,Z2211⟩,⟨(R Z2906 u104 104),(R Z6548 u98 98),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u74 Z602 74),(R Z3976 u8 8),(R Z7728 u94 94),(R u74 Z602 74)⟩,⟨(R u27 Z1402 27),Z4914,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2394,(R Z5716 u36 36),Z2394,Z2394⟩,⟨(R u57 Z3106 57),Z6678,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z777,Z4284,(R Z7817 u104 104),Z777⟩,⟨(R u91 Z1597 91),(R Z5111 u56 56),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u82 Z2571 82),(R Z5986 u94 94),(R u82 Z2571 82),(R u82 Z2571 82)⟩,⟨Z3270,Z6853,Z3270,Z3270⟩⟩,⟨⟨Z1008,(R Z4580 u36 36),Z1008,Z1008⟩,⟨(R (R Z1869 u104 104) u108 108),Z5285,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R Z2722 u21 21),(R Z6453 u98 98),(R Z2722 u21 21),(R Z2722 u21 21)⟩,⟨Z3446,Z7384,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3543,(R Z7440 u94 94),(R u1 Z11 1)⟩,⟨Z1034,Z4672,Z1034,Z1034⟩,⟨Z1958,Z5361,Z1958,Z1958⟩,⟨Z2781,Z6486,Z2781,Z2781⟩⟩,⟨⟨(R u1 Z424 1),Z3780,Z7673,(R u1 Z424 1)⟩,⟨Z1249,(R (R Z4839 u8 8) u36 36),Z1249,Z1249⟩,⟨(R u37 Z2291 37),Z5595,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2943 121),Z6580,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z668 u69 69),Z4052,(R Z7757 u98 98),(R Z668 u69 69)⟩,⟨Z1501,Z5005,Z1501,Z1501⟩,⟨(R u44 Z2436 44),(R (R Z5770 u36 36) u56 56),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3174,Z6773,Z3174,Z3174⟩⟩,⟨⟨Z810,Z4380,Z810,Z810⟩,⟨Z1649,(R Z5144 u56 56),Z1649,Z1649⟩,⟨Z2642,Z6026,Z2642,Z2642⟩,⟨Z3301,Z7295,Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3589,Z7460,(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1117 u18 18) u21 21),(R Z4734 u8 8),(R (R Z1117 u18 18) u21 21),(R (R Z1117 u18 18) u21 21)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z5400,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2824,(R Z6513 u94 94),Z2824,Z2824⟩⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z3824,(R (R Z7691 u94 94) u98 98),(R u74 (R Z506 u66 66) 74)⟩,⟨(R (R Z1331 u10 10) u18 18),(R (R Z4863 u8 8) u36 36),(R (R Z1331 u10 10) u18 18),(R (R Z1331 u10 10) u18 18)⟩,⟨Z2342,(R Z5649 u56 56),Z2342,Z2342⟩,⟨(R u121 Z2975 121),(R Z6611 u104 104),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z701,(R Z4152 u36 36),(R Z7774 u104 104),Z701⟩,⟨Z1517,Z5062,Z1517,Z1517⟩,⟨(R u44 Z2452 44),Z5799,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨(R Z3207 u94 94),(R Z6819 u98 98),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨Z827,Z4464,Z827,Z827⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5175,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2678,Z6274,Z2678,Z2678⟩,⟨Z3317,(R (R Z7343 u94 94) u98 98),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z174,Z3637,Z7484,Z174⟩,⟨Z1183,(R Z4765 u8 8),Z1183,Z1183⟩,⟨(R u44 Z2119 44),Z5441,(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨Z2857,(R Z6531 u94 94),Z2857,Z2857⟩⟩,⟨⟨(R u91 Z555 91),Z3868,(R (R Z7710 u94 94) u104 104),(R u91 Z555 91)⟩,⟨(R u91 Z1390 91),(R (R Z4890 u8 8) u56 56),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2374,Z5691,Z2374,Z2374⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z6628 u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z753,(R Z4239 u56 56),(R Z7805 u104 104),Z753⟩,⟨(R u27 Z1566 27),Z5086,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u121 Z2519 121),(R Z5871 u56 56),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3251,(R Z6838 u94 94),Z3251,Z3251⟩⟩,⟨⟨(R u27 Z954 27),Z4536,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1801,Z5221,Z1801,Z1801⟩,⟨Z2694,(R Z6320 u104 104),Z2694,Z2694⟩,⟨Z3376,(R Z7361 u98 98),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R (R u6 (R Z272 u5 5) 6) u38 38),Z3691,(R Z7649 u98 98),(R (R u6 (R Z272 u5 5) 6) u38 38)⟩,⟨Z1233,(R Z4802 u8 8),Z1233,Z1233⟩,⟨(R Z2220 u108 108),(R Z5490 u56 56),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R Z2911 u104 104),(R Z6557 u98 98),(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨(R Z616 u108 108),(R Z3988 u8 8),(R (R Z7733 u98 98) u104 104),(R Z616 u108 108)⟩,⟨(R u91 Z1422 91),Z4930,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2404,(R Z5734 u56 56),Z2404,Z2404⟩,⟨(R u57 Z3123 57),Z6691,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z783,(R Z4300 u56 56),Z7837,Z783⟩,⟨Z1614,Z5120,Z1614,Z1614⟩,⟨(R u82 Z2582 82),(R Z5992 u98 98),(R u82 Z2582 82),(R u82 Z2582 82)⟩,⟨Z3277,(R Z6858 u104 104),Z3277,Z3277⟩⟩,⟨⟨(R Z1013 u18 18),Z4596,(R Z1013 u18 18),(R Z1013 u18 18)⟩,⟨(R u37 Z1880 37),Z5300,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z6457,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨Z3463,Z7392,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3551,(R Z7444 u98 98),(R u65 Z27 65)⟩,⟨(R u85 Z1077 85),Z4688,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u37 (R u7 Z1962 7) 37),Z5366,(R u37 (R u7 Z1962 7) 37),(R u37 (R u7 Z1962 7) 37)⟩,⟨Z2794,(R (R Z6495 u94 94) u98 98),Z2794,Z2794⟩⟩,⟨⟨(R u65 Z443 65),Z3789,Z7677,(R u65 Z443 65)⟩,⟨Z1253,(R Z4846 u8 8),Z1253,Z1253⟩,⟨(R u101 Z2310 101),Z5605,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z2947 57),Z6588,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u6 Z673 6),(R Z4084 u36 36),(R Z7761 u98 98),(R u6 Z673 6)⟩,⟨Z1505,Z5021,Z1505,Z1505⟩,⟨(R u44 Z2440 44),(R Z5774 u36 36),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3180,Z6777,Z3180,Z3180⟩⟩,⟨⟨Z815,Z4404,Z815,Z815⟩,⟨(R Z1653 u94 94),(R Z5151 u36 36),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2647,Z6248,Z2647,Z2647⟩,⟨Z3305,(R Z7299 u104 104),Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3596,(R Z7465 u104 104),(R u65 Z129 65)⟩,⟨(R u82 Z1134 82),(R Z4751 u8 8),(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R Z5412 u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R Z2831 u56 56),(R Z6518 u94 94),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z3835,(R (R Z7695 u94 94) u98 98),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u27 Z1377 27),(R (R Z4867 u8 8) u36 36),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2351 u38 38),Z5658,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z2979 121),(R Z6615 u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z724,Z4164,Z7785,Z724⟩,⟨Z1521,(R Z5069 u56 56),Z1521,Z1521⟩,⟨Z2464,Z5844,Z2464,Z2464⟩,⟨Z3211,Z6824,Z3211,Z3211⟩⟩,⟨⟨(R u82 Z920 82),Z4480,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5182,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2682,Z6286,Z2682,Z2682⟩,⟨Z3326,(R Z7348 u94 94),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z184,Z3644,(R Z7634 u94 94),Z184⟩,⟨Z1201,(R Z4775 u8 8),Z1201,Z1201⟩,⟨(R u74 Z2150 74),Z5452,(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨Z2889,(R Z6535 u98 98),Z2889,Z2889⟩⟩,⟨⟨Z565,Z3879,(R Z7720 u94 94),Z565⟩,⟨Z1394,(R (R Z4900 u8 8) u56 56),Z1394,Z1394⟩,⟨Z2378,Z5705,Z2378,Z2378⟩,⟨Z3089,Z6660,Z3089,Z3089⟩⟩,⟨⟨Z763,Z4252,(R Z7809 u104 104),Z763⟩,⟨(R u91 Z1580 91),(R Z5092 u36 36),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2553,Z5918,Z2553,Z2553⟩,⟨Z3259,(R Z6843 u98 98),Z3259,Z3259⟩⟩,⟨⟨(R u91 Z979 91),Z4548,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1814,Z5247,Z1814,Z1814⟩,⟨Z2698,Z6332,Z2698,Z2698⟩,⟨Z3384,Z7368,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R (R u7 (R Z323 u5 5) 7) u8 8),Z3739,Z7654,(R (R u7 (R Z323 u5 5) 7) u8 8)⟩,⟨Z1237,(R Z4811 u8 8),Z1237,Z1237⟩,⟨(R u44 Z2226 44),Z5507,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2930 121),(R Z6561 u98 98),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z628,(R Z4004 u8 8),(R Z7738 u98 98),Z628⟩,⟨(R u91 Z1426 91),(R Z4942 u36 36),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2414,(R Z5747 u56 56),Z2414,Z2414⟩,⟨(R u121 Z3138 121),Z6698,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z790,Z4308,Z7842,Z790⟩,⟨Z1622,(R Z5128 u36 36),Z1622,Z1622⟩,⟨Z2597,(R Z5998 u104 104),Z2597,Z2597⟩,⟨(R Z3288 u56 56),(R Z6862 u104 104),(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨(R u82 Z1018 82),Z4616,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R u101 Z1890 101),Z5333,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R Z6462 u104 104),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨Z3471,Z7425,Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3568,(R Z7449 u98 98),(R u1 Z39 1)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z4704,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u37 Z1972 37),(R Z5375 u36 36),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2798,(R Z6500 u94 94),Z2798,Z2798⟩⟩,⟨⟨(R u74 Z489 74),Z3810,Z7681,(R u74 Z489 74)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z4855 u8 8) u56 56),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u101 Z2317 101),Z5618,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z2951 57),Z6598,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u6 Z680 6),Z4104,(R Z7765 u98 98),(R u6 Z680 6)⟩,⟨Z1509,Z5033,Z1509,Z1509⟩,⟨Z2444,(R Z5780 u36 36),Z2444,Z2444⟩,⟨Z3187,(R Z6783 u98 98),Z3187,Z3187⟩⟩,⟨⟨Z819,Z4424,Z819,Z819⟩,⟨Z1657,(R Z5155 u36 36),Z1657,Z1657⟩,⟨Z2662,(R Z6256 u98 98),Z2662,Z2662⟩,⟨Z3309,Z7304,Z3309,Z3309⟩⟩⟩,⟨⟨⟨Z155,Z3614,Z7475,Z155⟩,⟨(R u7 Z1158 7),(R Z4756 u8 8),(R u7 Z1158 7),(R u7 Z1158 7)⟩,⟨(R u121 Z2093 121),(R Z5421 u36 36),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2840,(R Z6522 u94 94),Z2840,Z2840⟩⟩,⟨⟨(R u27 Z529 27),Z3854,(R Z7700 u94 94),(R u27 Z529 27)⟩,⟨(R u91 Z1381 91),(R Z4875 u8 8),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2358,Z5662,Z2358,Z2358⟩,⟨Z2998,(R Z6619 u104 104),Z2998,Z2998⟩⟩,⟨⟨(R u7 Z729 7),Z4184,Z7789,(R u7 Z729 7)⟩,⟨Z1526,Z5075,Z1526,Z1526⟩,⟨(R (R Z2482 u104 104) u108 108),Z5850,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3233,(R (R Z6829 u94 94) u98 98),Z3233,Z3233⟩⟩,⟨⟨(R u82 (R (R Z930 u66 66) u81 81) 82),Z4504,(R u82 (R (R Z930 u66 66) u81 81) 82),(R u82 (R (R Z930 u66 66) u81 81) 82)⟩,⟨(R Z1787 u36 36),(R Z5187 u56 56),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2686,(R Z6308 u94 94),Z2686,Z2686⟩,⟨Z3341,(R Z7352 u94 94),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3651,(R Z7639 u94 94),(R Z188 u66 66)⟩,⟨Z1212,(R Z4781 u8 8),Z1212,Z1212⟩,⟨(R u44 Z2175 44),Z5461,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨Z2896,(R (R Z6539 u98 98) u104 104),Z2896,Z2896⟩⟩,⟨⟨(R Z586 u10 10),Z3883,(R Z7724 u94 94),(R Z586 u10 10)⟩,⟨(R u27 Z1398 27),Z4906,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2382,(R Z5711 u36 36),Z2382,Z2382⟩,⟨(R Z3101 u108 108),Z6666,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z773,Z4268,(R Z7813 u104 104),Z773⟩,⟨(R u91 Z1590 91),(R Z5098 u56 56),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2564 u18 18),Z5970,(R Z2564 u18 18),(R Z2564 u18 18)⟩,⟨Z3264,(R Z6847 u98 98),Z3264,Z3264⟩⟩,⟨⟨Z989,(R Z4564 u36 36),Z989,Z989⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),Z5267,(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨(R u37 Z2706 37),Z6348,(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3390,(R Z7374 u104 104),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R (R Z400 u70 70) u71 71),Z3749,Z7658,(R (R Z400 u70 70) u71 71)⟩,⟨Z1241,(R (R Z4822 u8 8) u56 56),Z1241,Z1241⟩,⟨(R u44 Z2233 44),Z5529,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2934 121),(R Z6566 u98 98),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z643 u5 5),(R Z4020 u8 8),(R (R Z7743 u98 98) u104 104),(R Z643 u5 5)⟩,⟨(R u91 Z1430 91),Z4979,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2427,Z5751,Z2427,Z2427⟩,⟨(R u121 Z3149 121),Z6710,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R Z799 u8 8),Z4328,Z7849,(R Z799 u8 8)⟩,⟨Z1628,(R Z5134 u56 56),Z1628,Z1628⟩,⟨Z2621,Z6006,Z2621,Z2621⟩,⟨Z3293,Z6875,Z3293,Z3293⟩⟩,⟨⟨(R u82 Z1026 82),Z4640,(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨(R u101 Z1895 101),Z5347,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2760,Z6470,Z2760,Z2760⟩,⟨Z3508,Z7430,Z3508,Z3508⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3528,(R (R Z7436 u94 94) u104 104),(R u1 Z5 1)⟩,⟨(R u82 Z1031 82),(R Z4660 u56 56),(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z5354,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R (R Z2777 u38 38) u56 56),Z6480,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R (R Z405 u70 70) u104 104),Z3763,(R Z7664 u104 104),(R (R Z405 u70 70) u104 104)⟩,⟨Z1246,(R (R Z4834 u8 8) u56 56),Z1246,Z1246⟩,⟨Z2276,Z5587,Z2276,Z2276⟩,⟨(R u121 Z2940 121),(R Z6571 u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z663,(R Z4040 u8 8),(R Z7754 u98 98),Z663⟩,⟨(R u85 Z1487 85),Z4997,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2433,(R (R Z5764 u36 36) u56 56),Z2433,Z2433⟩,⟨Z3166,(R Z6769 u98 98),Z3166,Z3166⟩⟩,⟨⟨Z807,Z4360,Z807,Z807⟩,⟨Z1640,Z5141,Z1640,Z1640⟩,⟨Z2632,Z6020,Z2632,Z2632⟩,⟨Z3298,Z6881,Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3575,Z7455,(R u1 Z92 1)⟩,⟨Z1110,Z4724,Z1110,Z1110⟩,⟨(R u101 Z1998 101),(R Z5381 u36 36),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2804,(R Z6509 u94 94),Z2804,Z2804⟩⟩,⟨⟨(R u74 Z498 74),Z3818,Z7687,(R u74 Z498 74)⟩,⟨Z1307,(R (R Z4860 u8 8) u36 36),Z1307,Z1307⟩,⟨Z2333,Z5644,Z2333,Z2333⟩,⟨(R u57 Z2956 57),(R Z6608 u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u6 Z691 6),Z4140,(R Z7771 u104 104),(R u6 Z691 6)⟩,⟨Z1514,Z5049,Z1514,Z1514⟩,⟨Z2449,Z5789,Z2449,Z2449⟩,⟨Z3201,Z6790,Z3201,Z3201⟩⟩,⟨⟨Z824,Z4452,Z824,Z824⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5171,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2675,(R Z6262 u104 104),Z2675,Z2675⟩,⟨Z3314,Z7337,Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3632,Z7481,(R (R Z167 u8 8) u36 36)⟩,⟨(R u85 Z1176 85),(R Z4761 u8 8),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨Z2112,Z5432,Z2112,Z2112⟩,⟨Z2854,(R Z6528 u94 94),Z2854,Z2854⟩⟩,⟨⟨(R u91 Z548 91),Z3862,(R (R Z7707 u94 94) u104 104),(R u91 Z548 91)⟩,⟨(R u91 Z1387 91),(R Z4886 u8 8),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2368,Z5688,Z2368,Z2368⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z6625 u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u7 Z742 7),Z4224,Z7796,(R u7 Z742 7)⟩,⟨(R u27 Z1560 27),Z5083,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u57 Z2490 57),(R Z5863 u56 56),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3245,(R Z6835 u94 94),Z3245,Z3245⟩⟩,⟨⟨Z936,Z4524,Z936,Z936⟩,⟨Z1797,Z5206,Z1797,Z1797⟩,⟨Z2691,(R Z6317 u104 104),Z2691,Z2691⟩,⟨Z3372,(R Z7358 u98 98),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38),Z3670,(R Z7646 u98 98),(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38)⟩,⟨Z1229,(R (R Z4795 u8 8) u56 56),Z1229,Z1229⟩,⟨Z2214,(R Z5472 u36 36),Z2214,Z2214⟩,⟨(R Z2908 u104 104),(R Z6552 u98 98),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R u74 Z603 74),(R Z3979 u8 8),(R Z7729 u94 94),(R u74 Z603 74)⟩,⟨(R u27 Z1403 27),(R Z4917 u56 56),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2398,Z5718,Z2398,Z2398⟩,⟨(R u57 Z3112 57),Z6680,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z778,Z4288,Z7834,Z778⟩,⟨(R u91 Z1598 91),Z5115,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u82 Z2574 82),(R Z5987 u94 94),(R u82 Z2574 82),(R u82 Z2574 82)⟩,⟨Z3271,Z6854,Z3271,Z3271⟩⟩,⟨⟨Z1009,(R Z4584 u36 36),Z1009,Z1009⟩,⟨(R (R (R Z1870 u98 98) u104 104) u108 108),Z5293,(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108)⟩,⟨(R u101 Z2729 101),(R Z6454 u98 98),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3449,Z7385,Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3545,(R Z7441 u94 94),(R u1 Z16 1)⟩,⟨Z1035,Z4676,Z1035,Z1035⟩,⟨(R u37 Z1959 37),Z5362,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2790,Z6490,Z2790,Z2790⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3783,Z7674,(R u74 (R u65 Z434 65) 74)⟩,⟨Z1250,(R Z4840 u8 8),Z1250,Z1250⟩,⟨Z2299,Z5596,Z2299,Z2299⟩,⟨(R u121 Z2944 121),Z6581,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z669 u69 69),Z4060,(R Z7758 u98 98),(R Z669 u69 69)⟩,⟨Z1502,(R (R Z5017 u36 36) u56 56),Z1502,Z1502⟩,⟨Z2437,(R Z5771 u36 36),Z2437,Z2437⟩,⟨Z3175,Z6774,Z3175,Z3175⟩⟩,⟨⟨Z811,(R Z4384 u36 36),Z811,Z811⟩,⟨Z1650,Z5147,Z1650,Z1650⟩,⟨Z2644,Z6028,Z2644,Z2644⟩,⟨Z3302,(R Z7296 u94 94),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3591,(R Z7462 u104 104),(R u65 Z116 65)⟩,⟨(R u85 (R u82 Z1122 82) 85),(R (R Z4741 u8 8) u36 36),(R u85 (R u82 Z1122 82) 85),(R u85 (R u82 Z1122 82) 85)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z5401,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R Z2827 u56 56),(R Z6514 u94 94),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z3825,(R (R Z7692 u94 94) u98 98),(R u74 (R Z507 u66 66) 74)⟩,⟨(R u82 (R u74 Z1347 74) 82),(R (R (R Z4864 u8 8) u36 36) u56 56),(R u82 (R u74 Z1347 74) 82),(R u82 (R u74 Z1347 74) 82)⟩,⟨Z2345,Z5650,Z2345,Z2345⟩,⟨(R u121 Z2976 121),(R Z6612 u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u74 Z704 74),Z4156,(R Z7775 u104 104),(R u74 Z704 74)⟩,⟨Z1518,Z5065,Z1518,Z1518⟩,⟨(R u44 Z2453 44),(R Z5819 u56 56),(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨(R Z3208 u94 94),Z6820,(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨Z828,Z4468,Z828,Z828⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5177,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2679,Z6280,Z2679,Z2679⟩,⟨Z3319,(R Z7344 u94 94),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z175,Z3639,Z7487,Z175⟩,⟨(R u85 Z1187 85),(R Z4766 u8 8),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u44 Z2128 44),Z5443,(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨Z2858,(R Z6532 u94 94),Z2858,Z2858⟩⟩,⟨⟨(R u91 Z557 91),Z3873,(R (R Z7711 u94 94) u104 104),(R u91 Z557 91)⟩,⟨(R u91 Z1391 91),(R (R Z4894 u8 8) u56 56),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2375,Z5699,Z2375,Z2375⟩,⟨Z3052,Z6653,Z3052,Z3052⟩⟩,⟨⟨Z754,(R Z4240 u56 56),(R Z7806 u104 104),Z754⟩,⟨(R u27 Z1570 27),Z5089,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2537 u81 81),Z5906,(R Z2537 u81 81),(R Z2537 u81 81)⟩,⟨Z3252,(R Z6839 u98 98),Z3252,Z3252⟩⟩,⟨⟨(R u91 Z967 91),(R Z4539 u56 56),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1811,Z5236,Z1811,Z1811⟩,⟨Z2695,Z6325,Z2695,Z2695⟩,⟨Z3378,(R Z7362 u104 104),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u7 Z318 7),Z3692,(R Z7650 u98 98),(R u7 Z318 7)⟩,⟨Z1234,(R (R Z4803 u8 8) u36 36),Z1234,Z1234⟩,⟨(R Z2221 u108 108),Z5492,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 Z2916 57),(R Z6558 u98 98),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z618,(R Z3992 u8 8),(R Z7735 u98 98),Z618⟩,⟨(R u91 Z1423 91),Z4935,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2406,Z5735,Z2406,Z2406⟩,⟨(R u121 Z3132 121),Z6692,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z784,Z4303,Z7839,Z784⟩,⟨Z1617,Z5122,Z1617,Z1617⟩,⟨(R u82 Z2585 82),Z5993,(R u82 Z2585 82),(R u82 Z2585 82)⟩,⟨Z3280,(R Z6859 u104 104),Z3280,Z3280⟩⟩,⟨⟨Z1014,Z4604,Z1014,Z1014⟩,⟨(R u37 Z1885 37),(R Z5309 u56 56),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u101 Z2738 101),Z6458,(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3465,Z7396,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3563,(R (R Z7445 u98 98) u104 104),(R u65 Z32 65)⟩,⟨(R u85 Z1083 85),Z4692,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u37 Z1969 37),Z5370,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2795,(R (R Z6496 u94 94) u98 98),Z2795,Z2795⟩⟩,⟨⟨(R u65 Z447 65),Z3792,Z7678,(R u65 Z447 65)⟩,⟨Z1254,(R Z4847 u8 8),Z1254,Z1254⟩,⟨(R u101 Z2311 101),Z5606,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z2948 57),Z6590,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z674,Z4088,(R Z7762 u98 98),Z674⟩,⟨Z1506,Z5022,Z1506,Z1506⟩,⟨(R u44 Z2441 44),(R (R Z5775 u36 36) u56 56),(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3181,Z6778,Z3181,Z3181⟩⟩,⟨⟨Z816,(R Z4408 u56 56),Z816,Z816⟩,⟨(R Z1654 u94 94),(R Z5152 u36 36),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2649,(R Z6249 u94 94),Z2649,Z2649⟩,⟨Z3306,Z7301,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3602,(R Z7466 u104 104),(R u65 Z130 65)⟩,⟨Z1148,(R Z4752 u8 8),Z1148,Z1148⟩,⟨Z2064,Z5415,Z2064,Z2064⟩,⟨Z2834,(R Z6519 u94 94),Z2834,Z2834⟩⟩,⟨⟨Z512,Z3839,(R (R Z7696 u94 94) u98 98),Z512⟩,⟨(R u91 Z1378 91),(R Z4869 u8 8),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2353 u38 38),(R Z5659 u56 56),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z2980 121),(R Z6616 u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z725,Z4172,Z7786,Z725⟩,⟨Z1522,Z5070,Z1522,Z1522⟩,⟨Z2465,(R Z5847 u56 56),Z2465,Z2465⟩,⟨Z3213,Z6826,Z3213,Z3213⟩⟩,⟨⟨(R u82 Z922 82),Z4488,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨(R Z1737 u38 38),(R Z5183 u56 56),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2683,Z6302,Z2683,Z2683⟩,⟨Z3327,(R Z7349 u94 94),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z185,Z3645,(R (R Z7635 u94 94) u104 104),Z185⟩,⟨Z1202,(R Z4776 u8 8),Z1202,Z1202⟩,⟨(R u74 Z2162 74),(R Z5454 u36 36),(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨Z2890,(R Z6536 u98 98),Z2890,Z2890⟩⟩,⟨⟨(R u44 Z572 44),Z3880,(R Z7721 u94 94),(R u44 Z572 44)⟩,⟨(R u27 Z1395 27),(R Z4901 u8 8),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2379,(R Z5708 u36 36),Z2379,Z2379⟩,⟨Z3096,Z6661,Z3096,Z3096⟩⟩,⟨⟨Z766,Z4256,(R Z7810 u104 104),Z766⟩,⟨(R u91 Z1584 91),Z5093,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2558,Z5965,Z2558,Z2558⟩,⟨Z3260,(R Z6844 u98 98),Z3260,Z3260⟩⟩,⟨⟨(R u91 Z980 91),Z4552,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1815,Z5251,Z1815,Z1815⟩,⟨Z2699,Z6336,Z2699,Z2699⟩,⟨Z3385,(R Z7371 u104 104),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R (R u7 (R Z324 u5 5) 7) u8 8),Z3742,Z7655,(R (R u7 (R Z324 u5 5) 7) u8 8)⟩,⟨Z1238,(R Z4815 u8 8),Z1238,Z1238⟩,⟨(R u44 Z2227 44),Z5508,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2931 121),(R Z6562 u98 98),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z639 u5 5),(R Z4008 u8 8),(R Z7739 u98 98),(R Z639 u5 5)⟩,⟨(R u91 Z1427 91),Z4945,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2415,(R Z5748 u56 56),Z2415,Z2415⟩,⟨(R u121 Z3142 121),Z6699,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z793,Z4312,Z7843,Z793⟩,⟨Z1625,Z5131,Z1625,Z1625⟩,⟨Z2600,(R Z5999 u104 104),Z2600,Z2600⟩,⟨(R Z3290 u56 56),Z6870,(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩,⟨⟨(R u82 Z1019 82),Z4624,(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨(R u101 Z1891 101),Z5340,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R Z6463 u104 104),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨Z3472,(R Z7426 u104 104),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3569,(R Z7450 u98 98),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u85 (R (R Z1093 u69 69) u81 81) 85),Z4708,(R u85 (R (R Z1093 u69 69) u81 81) 85),(R u85 (R (R Z1093 u69 69) u81 81) 85)⟩,⟨(R u37 (R u7 Z1973 7) 37),(R Z5376 u36 36),(R u37 (R u7 Z1973 7) 37),(R u37 (R u7 Z1973 7) 37)⟩,⟨Z2800,(R (R Z6501 u94 94) u104 104),Z2800,Z2800⟩⟩,⟨⟨(R u74 Z491 74),Z3811,Z7682,(R u74 Z491 74)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z4856 u8 8),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z2320 101),Z5625,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z2952 57),Z6600,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z681,(R Z4108 u56 56),(R Z7766 u98 98),Z681⟩,⟨Z1510,Z5036,Z1510,Z1510⟩,⟨Z2445,(R (R Z5783 u36 36) u56 56),Z2445,Z2445⟩,⟨Z3192,Z6784,Z3192,Z3192⟩⟩,⟨⟨Z820,Z4428,Z820,Z820⟩,⟨(R Z1658 u94 94),(R Z5156 u36 36),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R (R Z2668 u36 36) u56 56),Z6257,(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩,⟨Z3310,Z7305,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3615,Z7476,(R Z162 u8 8)⟩,⟨(R u7 Z1167 7),(R Z4757 u8 8),(R u7 Z1167 7),(R u7 Z1167 7)⟩,⟨(R u121 Z2096 121),Z5428,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2841,(R Z6523 u94 94),Z2841,Z2841⟩⟩,⟨⟨(R u27 Z531 27),Z3858,(R Z7701 u94 94),(R u27 Z531 27)⟩,⟨(R u91 Z1382 91),(R Z4876 u8 8),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2361,(R (R Z5668 u36 36) u56 56),Z2361,Z2361⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z6620 u104 104),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u7 Z733 7),Z4187,Z7790,(R u7 Z733 7)⟩,⟨Z1553,Z5076,Z1553,Z1553⟩,⟨(R (R Z2483 u104 104) u108 108),Z5851,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨Z3234,(R Z6830 u94 94),Z3234,Z3234⟩⟩,⟨⟨(R u82 (R (R Z932 u66 66) u81 81) 82),Z4508,(R u82 (R (R Z932 u66 66) u81 81) 82),(R u82 (R (R Z932 u66 66) u81 81) 82)⟩,⟨(R Z1788 u36 36),(R Z5188 u56 56),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2687,(R Z6309 u98 98),Z2687,Z2687⟩,⟨Z3351,(R Z7353 u98 98),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3661,(R Z7640 u94 94),(R Z189 u66 66)⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z4782 u8 8),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2181,Z5462,Z2181,Z2181⟩,⟨Z2898,(R (R Z6540 u98 98) u104 104),Z2898,Z2898⟩⟩,⟨⟨(R u74 Z592 74),Z3884,(R Z7725 u94 94),(R u74 Z592 74)⟩,⟨(R u27 Z1399 27),Z4909,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2388,(R (R Z5713 u36 36) u56 56),Z2388,Z2388⟩,⟨(R Z3102 u108 108),Z6669,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R Z774 u71 71),Z4271,(R Z7814 u104 104),(R Z774 u71 71)⟩,⟨(R u91 Z1591 91),Z5099,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2565 u18 18),Z5981,(R Z2565 u18 18),(R Z2565 u18 18)⟩,⟨Z3265,(R Z6848 u104 104),Z3265,Z3265⟩⟩,⟨⟨Z995,(R Z4568 u36 36),Z995,Z995⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),(R Z5269 u36 36),(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,⟨(R u37 Z2708 37),(R Z6449 u94 94),(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3437,(R Z7375 u104 104),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R (R (R Z401 u70 70) u71 71) u104 104),Z3750,Z7659,(R (R (R Z401 u70 70) u71 71) u104 104)⟩,⟨Z1242,(R Z4826 u8 8),Z1242,Z1242⟩,⟨(R u44 Z2235 44),(R Z5544 u36 36),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2935 121),(R Z6567 u98 98),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z644 u5 5),(R Z4024 u8 8),(R (R Z7744 u98 98) u104 104),(R Z644 u5 5)⟩,⟨Z1447,Z4984,Z1447,Z1447⟩,⟨Z2429,Z5752,Z2429,Z2429⟩,⟨(R u121 Z3150 121),Z6712,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R Z801 u8 8),(R Z4332 u36 36),Z7851,(R Z801 u8 8)⟩,⟨Z1629,Z5135,Z1629,Z1629⟩,⟨Z2623,Z6008,Z2623,Z2623⟩,⟨Z3294,Z6876,Z3294,Z3294⟩⟩,⟨⟨(R u82 Z1027 82),Z4644,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R u101 Z1896 101),Z5349,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2762,Z6472,Z2762,Z2762⟩,⟨Z3509,Z7431,Z3509,Z3509⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3538,(R Z7438 u94 94),(R u1 Z7 1)⟩,⟨Z1032,Z4664,Z1032,Z1032⟩,⟨(R u101 Z1939 101),Z5356,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R Z2778 u38 38),Z6482,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z406,Z3775,(R Z7665 u104 104),Z406⟩,⟨Z1247,(R Z4836 u8 8),Z1247,Z1247⟩,⟨(R u37 Z2278 37),Z5591,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2941 121),(R Z6572 u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z665 u69 69),(R Z4044 u8 8),(R Z7755 u98 98),(R Z665 u69 69)⟩,⟨(R u85 Z1493 85),Z4999,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2434,(R Z5765 u36 36),Z2434,Z2434⟩,⟨Z3172,Z6770,Z3172,Z3172⟩⟩,⟨⟨Z808,Z4364,Z808,Z808⟩,⟨Z1641,Z5142,Z1641,Z1641⟩,⟨Z2639,Z6021,Z2639,Z2639⟩,⟨Z3299,Z6882,Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3577,Z7458,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u6 Z1111 6),Z4728,(R u6 Z1111 6),(R u6 Z1111 6)⟩,⟨(R (R Z2009 u71 71) u104 104),Z5398,(R (R Z2009 u71 71) u104 104),(R (R Z2009 u71 71) u104 104)⟩,⟨Z2805,(R Z6510 u94 94),Z2805,Z2805⟩⟩,⟨⟨(R u74 Z501 74),Z3820,(R (R Z7688 u94 94) u98 98),(R u74 Z501 74)⟩,⟨(R Z1329 u18 18),(R (R Z4861 u8 8) u36 36),(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨Z2339,(R Z5647 u56 56),Z2339,Z2339⟩,⟨(R u121 Z2973 121),(R Z6609 u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z694 u10 10),Z4144,(R Z7772 u104 104),(R Z694 u10 10)⟩,⟨Z1515,Z5055,Z1515,Z1515⟩,⟨Z2450,Z5793,Z2450,Z2450⟩,⟨Z3205,Z6791,Z3205,Z3205⟩⟩,⟨⟨Z825,(R Z4456 u56 56),Z825,Z825⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5173,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2676,Z6270,Z2676,Z2676⟩,⟨Z3315,Z7340,Z3315,Z3315⟩⟩⟩,⟨⟨⟨Z172,Z3633,Z7482,Z172⟩,⟨(R u85 Z1178 85),(R Z4762 u8 8),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z2117,Z5436,Z2117,Z2117⟩,⟨Z2855,(R Z6529 u94 94),Z2855,Z2855⟩⟩,⟨⟨(R u91 Z550 91),Z3864,(R (R Z7708 u94 94) u104 104),(R u91 Z550 91)⟩,⟨(R u91 Z1388 91),(R Z4887 u8 8),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2369,(R Z5689 u56 56),Z2369,Z2369⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z6626 u104 104),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z747,Z4228,(R Z7803 u104 104),Z747⟩,⟨(R u27 Z1564 27),(R Z5084 u56 56),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u57 Z2497 57),(R Z5869 u56 56),(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3246,(R Z6836 u94 94),Z3246,Z3246⟩⟩,⟨⟨(R u27 Z941 27),Z4528,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1799,Z5214,Z1799,Z1799⟩,⟨Z2692,(R Z6318 u104 104),Z2692,Z2692⟩,⟨Z3373,(R Z7359 u98 98),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R (R (R u6 (R Z270 u5 5) 6) u8 8) u38 38),Z3689,(R Z7647 u98 98),(R (R (R u6 (R Z270 u5 5) 6) u8 8) u38 38)⟩,⟨Z1230,(R Z4800 u8 8),Z1230,Z1230⟩,⟨(R Z2217 u108 108),Z5481,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R Z2909 u104 104),(R Z6554 u98 98),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R u74 Z605 74),(R Z3980 u8 8),(R Z7730 u94 94),(R u74 Z605 74)⟩,⟨(R u27 Z1404 27),Z4918,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2401,Z5725,Z2401,Z2401⟩,⟨(R u57 Z3117 57),Z6688,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z780,Z4292,Z7835,Z780⟩,⟨Z1606,Z5116,Z1606,Z1606⟩,⟨Z2578,(R Z5988 u94 94),Z2578,Z2578⟩,⟨Z3274,Z6855,Z3274,Z3274⟩⟩,⟨⟨(R Z1010 u18 18),(R Z4588 u36 36),(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨(R u37 Z1878 37),(R Z5294 u56 56),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u101 Z2732 101),(R Z6455 u98 98),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3456,Z7386,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3546,(R Z7442 u94 94),(R (R u1 Z18 1) u5 5)⟩,⟨Z1040,(R Z4680 u56 56),Z1040,Z1040⟩,⟨(R u37 Z1960 37),(R Z5363 u36 36),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2791,(R (R Z6493 u94 94) u98 98),Z2791,Z2791⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3784,Z7675,(R u74 (R u65 Z437 65) 74)⟩,⟨Z1251,(R Z4842 u8 8),Z1251,Z1251⟩,⟨(R u101 Z2304 101),Z5601,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2945 121),Z6584,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z670 u69 69),Z4064,(R Z7759 u98 98),(R Z670 u69 69)⟩,⟨Z1503,(R Z5018 u36 36),Z1503,Z1503⟩,⟨Z2438,(R Z5772 u36 36),Z2438,Z2438⟩,⟨Z3178,Z6775,Z3178,Z3178⟩⟩,⟨⟨Z812,Z4396,Z812,Z812⟩,⟨Z1651,(R Z5149 u36 36),Z1651,Z1651⟩,⟨Z2645,Z6245,Z2645,Z2645⟩,⟨Z3303,(R Z7297 u98 98),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3593,(R Z7463 u104 104),(R u65 Z117 65)⟩,⟨(R u85 Z1125 85),(R (R Z4747 u8 8) u56 56),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R Z5404 u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R Z2829 u56 56),(R Z6516 u94 94),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z3830,(R (R Z7693 u94 94) u98 98),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u82 (R u74 Z1353 74) 82),(R (R Z4865 u8 8) u36 36),(R u82 (R u74 Z1353 74) 82),(R u82 (R u74 Z1353 74) 82)⟩,⟨Z2348,Z5656,Z2348,Z2348⟩,⟨(R u121 Z2977 121),(R Z6613 u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u74 Z710 74),Z4160,Z7783,(R u74 Z710 74)⟩,⟨Z1519,Z5066,Z1519,Z1519⟩,⟨(R u44 Z2454 44),Z5820,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨(R Z3209 u94 94),(R Z6821 u104 104),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z829,Z4472,Z829,Z829⟩,⟨(R (R Z1733 u36 36) u38 38),Z5178,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2680,Z6282,Z2680,Z2680⟩,⟨Z3321,(R (R Z7345 u94 94) u104 104),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z176,Z3641,Z7488,Z176⟩,⟨(R u85 Z1189 85),(R Z4773 u8 8),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u44 Z2129 44),Z5447,(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨Z2886,(R Z6533 u98 98),Z2886,Z2886⟩⟩,⟨⟨(R u91 Z558 91),Z3874,(R Z7718 u94 94),(R u91 Z558 91)⟩,⟨(R u91 Z1392 91),(R (R Z4898 u8 8) u56 56),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2376,(R Z5703 u56 56),Z2376,Z2376⟩,⟨(R u44 Z3069 44),Z6654,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z757,Z4244,(R Z7807 u104 104),Z757⟩,⟨(R u27 Z1571 27),Z5090,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2541,Z5907,Z2541,Z2541⟩,⟨Z3257,(R (R Z6840 u98 98) u104 104),Z3257,Z3257⟩⟩,⟨⟨(R u91 Z970 91),(R Z4540 u56 56),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1812,Z5242,Z1812,Z1812⟩,⟨Z2696,Z6328,Z2696,Z2696⟩,⟨Z3380,Z7364,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R (R u7 (R Z321 u5 5) 7) u8 8),Z3694,(R Z7651 u98 98),(R (R u7 (R Z321 u5 5) 7) u8 8)⟩,⟨Z1235,(R Z4806 u8 8),Z1235,Z1235⟩,⟨Z2222,Z5493,Z2222,Z2222⟩,⟨(R u57 Z2923 57),(R Z6559 u98 98),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z621,(R Z3996 u8 8),(R Z7736 u98 98),Z621⟩,⟨(R u91 Z1424 91),Z4939,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2411,Z5736,Z2411,Z2411⟩,⟨(R u121 Z3136 121),Z6695,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z787,Z4304,Z7840,Z787⟩,⟨Z1620,Z5124,Z1620,Z1620⟩,⟨(R Z2588 u98 98),Z5994,(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3283,(R Z6860 u104 104),Z3283,Z3283⟩⟩,⟨⟨(R Z1015 u18 18),(R Z4608 u56 56),(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5310,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u101 Z2740 101),Z6460,(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3469,(R Z7423 u94 94),Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),Z3564,(R Z7447 u98 98),(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),(R Z4696 u56 56),(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u37 Z1970 37),Z5371,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2796,(R Z6497 u94 94),Z2796,Z2796⟩⟩,⟨⟨(R u65 Z450 65),Z3799,Z7679,(R u65 Z450 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z4849 u8 8) u36 36),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2313 101),Z5607,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z2949 57),Z6593,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z675,Z4092,(R Z7763 u98 98),Z675⟩,⟨Z1507,Z5026,Z1507,Z1507⟩,⟨(R u44 Z2442 44),(R Z5776 u36 36),(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3183,Z6781,Z3183,Z3183⟩⟩,⟨⟨Z817,Z4412,Z817,Z817⟩,⟨(R Z1655 u94 94),(R (R Z5153 u36 36) u56 56),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2651,(R Z6250 u94 94),Z2651,Z2651⟩,⟨Z3307,Z7302,Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3603,(R Z7467 u104 104),(R Z139 u71 71)⟩,⟨(R u7 Z1154 7),(R Z4753 u8 8),(R u7 Z1154 7),(R u7 Z1154 7)⟩,⟨(R u57 Z2067 57),Z5416,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2837,(R Z6520 u94 94),Z2837,Z2837⟩⟩,⟨⟨(R u27 Z518 27),Z3840,(R (R Z7697 u94 94) u104 104),(R u27 Z518 27)⟩,⟨(R u91 Z1379 91),(R (R Z4872 u8 8) u56 56),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2354 u38 38),Z5660,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 Z2981 121),(R Z6617 u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u7 Z726 7),(R Z4176 u56 56),Z7787,(R u7 Z726 7)⟩,⟨Z1523,Z5072,Z1523,Z1523⟩,⟨Z2471,(R Z5848 u56 56),Z2471,Z2471⟩,⟨Z3219,Z6827,Z3219,Z3219⟩⟩,⟨⟨(R u82 Z924 82),Z4496,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨Z1765,Z5184,Z1765,Z1765⟩,⟨Z2684,(R Z6305 u94 94),Z2684,Z2684⟩,⟨Z3337,(R Z7350 u94 94),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z186,Z3647,(R Z7637 u94 94),Z186⟩,⟨Z1203,(R Z4777 u8 8),Z1203,Z1203⟩,⟨(R (R Z2164 u98 98) u108 108),Z5457,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨Z2892,(R (R Z6537 u98 98) u104 104),Z2892,Z2892⟩⟩,⟨⟨(R u44 Z583 44),Z3881,(R Z7722 u94 94),(R u44 Z583 44)⟩,⟨(R u27 Z1396 27),(R Z4902 u8 8),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2380,(R Z5709 u36 36),Z2380,Z2380⟩,⟨(R Z3099 u108 108),Z6662,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R Z771 u71 71),Z4264,(R Z7811 u104 104),(R Z771 u71 71)⟩,⟨(R u91 Z1585 91),Z5094,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2562,Z5966,Z2562,Z2562⟩,⟨Z3262,(R Z6845 u98 98),Z3262,Z3262⟩⟩,⟨⟨(R u91 Z982 91),(R Z4556 u36 36),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1817,Z5255,Z1817,Z1817⟩,⟨Z2700,Z6340,Z2700,Z2700⟩,⟨Z3386,(R Z7372 u104 104),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u7 (R Z326 u5 5) 7),Z3743,Z7656,(R u7 (R Z326 u5 5) 7)⟩,⟨Z1239,(R (R Z4816 u8 8) u36 36),Z1239,Z1239⟩,⟨(R u44 Z2229 44),Z5516,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2932 121),(R Z6564 u98 98),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z640 u5 5),(R (R Z4012 u8 8) u36 36),(R Z7740 u98 98),(R Z640 u5 5)⟩,⟨(R u91 Z1428 91),Z4959,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2418,(R Z5749 u56 56),Z2418,Z2418⟩,⟨(R u121 Z3143 121),Z6700,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z796,Z4320,Z7845,Z796⟩,⟨Z1626,Z5132,Z1626,Z1626⟩,⟨Z2616,(R Z6000 u104 104),Z2616,Z2616⟩,⟨Z3291,Z6871,Z3291,Z3291⟩⟩,⟨⟨Z1021,Z4632,Z1021,Z1021⟩,⟨(R u101 Z1892 101),Z5341,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2753,(R Z6464 u104 104),Z2753,Z2753⟩,⟨Z3475,Z7428,Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨Z88,Z3570,(R Z7451 u98 98),Z88⟩,⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),(R Z4712 u56 56),(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,⟨(R u37 (R u7 Z1974 7) 37),(R Z5377 u36 36),(R u37 (R u7 Z1974 7) 37),(R u37 (R u7 Z1974 7) 37)⟩,⟨Z2801,(R (R Z6502 u94 94) u104 104),Z2801,Z2801⟩⟩,⟨⟨(R u74 Z492 74),Z3813,Z7684,(R u74 Z492 74)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4857 u8 8),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2322 101),(R Z5634 u56 56),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z2953 57),(R Z6605 u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u6 Z685 6),Z4112,(R Z7767 u98 98),(R u6 Z685 6)⟩,⟨Z1511,Z5037,Z1511,Z1511⟩,⟨(R u44 Z2446 44),(R (R Z5785 u36 36) u56 56),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3195,(R Z6785 u104 104),Z3195,Z3195⟩⟩,⟨⟨Z821,(R Z4432 u36 36),Z821,Z821⟩,⟨Z1659,Z5158,Z1659,Z1659⟩,⟨(R Z2669 u56 56),Z6258,(R Z2669 u56 56),(R Z2669 u56 56)⟩,⟨Z3311,(R Z7332 u94 94),Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3616,Z7477,(R (R Z163 u8 8) u36 36)⟩,⟨(R u7 Z1168 7),(R (R Z4758 u8 8) u36 36),(R u7 Z1168 7),(R u7 Z1168 7)⟩,⟨(R u121 Z2102 121),Z5429,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2842,(R Z6524 u94 94),Z2842,Z2842⟩⟩,⟨⟨(R u91 Z541 91),Z3859,(R Z7702 u94 94),(R u91 Z541 91)⟩,⟨(R u91 Z1383 91),(R (R Z4879 u8 8) u56 56),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2365,(R Z5671 u36 36),Z2365,Z2365⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z6621 u104 104),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u7 Z735 7),Z4188,Z7792,(R u7 Z735 7)⟩,⟨(R u27 Z1554 27),Z5077,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2485 u104 104),Z5852,(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3237,(R (R Z6831 u94 94) u104 104),Z3237,Z3237⟩⟩,⟨⟨(R u82 (R (R Z933 u66 66) u81 81) 82),Z4512,(R u82 (R (R Z933 u66 66) u81 81) 82),(R u82 (R (R Z933 u66 66) u81 81) 82)⟩,⟨(R Z1789 u36 36),(R Z5189 u56 56),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2688,(R Z6311 u98 98),Z2688,Z2688⟩,⟨Z3352,(R (R Z7354 u98 98) u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3663,(R Z7642 u94 94),(R Z190 u66 66)⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z4783 u8 8),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2207,Z5463,Z2207,Z2207⟩,⟨Z2900,(R Z6545 u98 98),Z2900,Z2900⟩⟩,⟨⟨(R u74 Z593 74),Z3886,(R Z7726 u94 94),(R u74 Z593 74)⟩,⟨(R u27 Z1400 27),Z4910,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2389,(R Z5714 u36 36),Z2389,Z2389⟩,⟨(R Z3103 u108 108),Z6672,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R Z775 u71 71),Z4272,(R Z7815 u104 104),(R Z775 u71 71)⟩,⟨(R u91 Z1592 91),Z5100,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2567 u18 18),Z5982,(R Z2567 u18 18),(R Z2567 u18 18)⟩,⟨Z3267,Z6850,Z3267,Z3267⟩⟩,⟨⟨Z999,(R Z4572 u36 36),Z999,Z999⟩,⟨(R (R Z1867 u98 98) u104 104),(R (R Z5273 u36 36) u56 56),(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨(R u37 Z2712 37),(R Z6450 u94 94),(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3441,(R Z7376 u104 104),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R (R (R Z402 u70 70) u71 71) u104 104),Z3754,(R Z7661 u104 104),(R (R (R Z402 u70 70) u71 71) u104 104)⟩,⟨Z1243,(R Z4827 u8 8),Z1243,Z1243⟩,⟨(R u44 Z2236 44),(R (R Z5547 u36 36) u56 56),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2936 121),(R Z6568 u98 98),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z650,(R Z4028 u8 8),(R (R Z7745 u98 98) u104 104),Z650⟩,⟨(R Z1469 u21 21),Z4986,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2430,(R Z5758 u36 36),Z2430,Z2430⟩,⟨Z3155,Z6764,Z3155,Z3155⟩⟩,⟨⟨(R Z802 u8 8),Z4344,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1630,(R Z5138 u36 36),Z1630,Z1630⟩,⟨Z2626,Z6010,Z2626,Z2626⟩,⟨Z3295,Z6878,Z3295,Z3295⟩⟩,⟨⟨(R u82 Z1028 82),Z4648,(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨(R u101 Z1898 101),Z5350,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2771,Z6474,Z2771,Z2771⟩,⟨Z3510,Z7432,Z3510,Z3510⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3540,(R Z7439 u94 94),(R u1 Z9 1)⟩,⟨Z1033,Z4668,Z1033,Z1033⟩,⟨(R (R (R Z1957 u70 70) u98 98) u104 104),Z5360,(R (R (R Z1957 u70 70) u98 98) u104 104),(R (R (R Z1957 u70 70) u98 98) u104 104)⟩,⟨(R (R Z2779 u38 38) u56 56),Z6484,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R u1 Z417 1),Z3776,(R Z7666 u104 104),(R u1 Z417 1)⟩,⟨Z1248,(R Z4838 u8 8),Z1248,Z1248⟩,⟨(R u37 Z2285 37),(R Z5594 u56 56),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2942 121),Z6577,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z666 u69 69),(R Z4048 u8 8),(R Z7756 u98 98),(R Z666 u69 69)⟩,⟨(R Z1496 u94 94),Z5000,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2435,(R Z5767 u36 36),Z2435,Z2435⟩,⟨Z3173,(R Z6771 u104 104),Z3173,Z3173⟩⟩,⟨⟨Z809,Z4368,Z809,Z809⟩,⟨Z1642,Z5143,Z1642,Z1642⟩,⟨Z2641,Z6022,Z2641,Z2641⟩,⟨Z3300,Z6883,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3579,Z7459,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u6 Z1115 6),Z4732,(R u6 Z1115 6),(R u6 Z1115 6)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R Z5399 u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨Z2806,(R Z6512 u94 94),Z2806,Z2806⟩⟩,⟨⟨(R u74 Z504 74),Z3823,(R (R (R Z7689 u94 94) u98 98) u104 104),(R u74 Z504 74)⟩,⟨(R Z1330 u10 10),(R (R Z4862 u8 8) u36 36),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2341,(R Z5648 u56 56),Z2341,Z2341⟩,⟨(R u121 Z2974 121),(R Z6610 u104 104),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u74 Z698 74),Z4148,(R Z7773 u104 104),(R u74 Z698 74)⟩,⟨Z1516,Z5056,Z1516,Z1516⟩,⟨Z2451,(R Z5798 u56 56),Z2451,Z2451⟩,⟨(R Z3206 u94 94),(R Z6818 u94 94),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨Z826,Z4460,Z826,Z826⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5174 u56 56),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2677,Z6272,Z2677,Z2677⟩,⟨Z3316,Z7342,Z3316,Z3316⟩⟩⟩,⟨⟨⟨Z173,Z3635,Z7483,Z173⟩,⟨Z1181,(R (R Z4764 u8 8) u56 56),Z1181,Z1181⟩,⟨(R u44 Z2118 44),Z5440,(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨Z2856,(R Z6530 u94 94),Z2856,Z2856⟩⟩,⟨⟨(R u91 Z554 91),Z3866,(R (R Z7709 u94 94) u104 104),(R u91 Z554 91)⟩,⟨(R u91 Z1389 91),(R Z4888 u8 8),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2371,Z5690,Z2371,Z2371⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z6627 u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z751,Z4236,(R Z7804 u104 104),Z751⟩,⟨(R u27 Z1565 27),Z5085,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u121 Z2516 121),(R Z5870 u56 56),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3247,(R Z6837 u94 94),Z3247,Z3247⟩⟩,⟨⟨(R u27 Z945 27),Z4532,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1800,Z5215,Z1800,Z1800⟩,⟨Z2693,(R Z6319 u104 104),Z2693,Z2693⟩,⟨Z3375,(R Z7360 u98 98),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38),Z3690,(R Z7648 u98 98),(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38)⟩,⟨Z1232,(R Z4801 u8 8),Z1232,Z1232⟩,⟨(R Z2219 u108 108),Z5487,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R Z2910 u104 104),(R Z6556 u98 98),(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨Z608,(R Z3984 u8 8),(R Z7731 u94 94),Z608⟩,⟨(R u91 Z1421 91),Z4925,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2403,Z5731,Z2403,Z2403⟩,⟨(R u57 Z3118 57),Z6689,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z781,Z4296,Z7836,Z781⟩,⟨Z1608,(R Z5117 u36 36),Z1608,Z1608⟩,⟨(R u82 Z2580 82),(R Z5990 u98 98),(R u82 Z2580 82),(R u82 Z2580 82)⟩,⟨Z3276,(R Z6857 u104 104),Z3276,Z3276⟩⟩,⟨⟨(R Z1011 u18 18),Z4592,(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨(R u37 Z1879 37),Z5295,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u101 Z2734 101),(R Z6456 u98 98),(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3458,Z7387,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3550,(R Z7443 u94 94),(R u65 Z25 65)⟩,⟨(R u85 Z1070 85),Z4684,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u37 Z1961 37),Z5364,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2792,(R (R Z6494 u94 94) u98 98),Z2792,Z2792⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3786,Z7676,(R u74 (R u65 Z441 65) 74)⟩,⟨Z1252,(R (R Z4845 u8 8) u56 56),Z1252,Z1252⟩,⟨(R u101 Z2307 101),(R Z5604 u56 56),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z2946,Z6585,Z2946,Z2946⟩⟩,⟨⟨Z671,Z4080,(R Z7760 u98 98),Z671⟩,⟨Z1504,(R Z5020 u36 36),Z1504,Z1504⟩,⟨Z2439,(R Z5773 u36 36),Z2439,Z2439⟩,⟨Z3179,Z6776,Z3179,Z3179⟩⟩,⟨⟨Z813,Z4400,Z813,Z813⟩,⟨Z1652,(R Z5150 u36 36),Z1652,Z1652⟩,⟨Z2646,Z6246,Z2646,Z2646⟩,⟨Z3304,Z7298,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3595,(R Z7464 u104 104),(R u65 Z118 65)⟩,⟨(R u85 (R u82 Z1128 82) 85),(R Z4748 u8 8),(R u85 (R u82 Z1128 82) 85),(R u85 (R u82 Z1128 82) 85)⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),(R Z5408 u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,⟨(R Z2830 u56 56),(R Z6517 u94 94),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z3833,(R (R Z7694 u94 94) u98 98),(R u74 (R Z510 u66 66) 74)⟩,⟨(R u27 Z1363 27),(R (R Z4866 u8 8) u36 36),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R Z2350 u38 38),Z5657,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z2978 121),(R Z6614 u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),Z4163,Z7784,(R (R Z721 u70 70) u94 94)⟩,⟨Z1520,Z5067,Z1520,Z1520⟩,⟨Z2455,Z5829,Z2455,Z2455⟩,⟨(R Z3210 u94 94),Z6823,(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨(R (R Z852 u18 18) u21 21),(R Z4476 u36 36),(R (R Z852 u18 18) u21 21),(R (R Z852 u18 18) u21 21)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5180,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2681,Z6285,Z2681,Z2681⟩,⟨Z3322,(R Z7347 u94 94),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z177,Z3642,(R (R Z7633 u94 94) u98 98),Z177⟩,⟨(R Z1199 u71 71),(R (R Z4774 u8 8) u36 36),(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R u44 Z2131 44),Z5451,(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨Z2887,(R Z6534 u98 98),Z2887,Z2887⟩⟩,⟨⟨Z560,Z3875,(R Z7719 u94 94),Z560⟩,⟨(R u91 Z1393 91),(R (R Z4899 u8 8) u56 56),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2377,(R Z5704 u56 56),Z2377,Z2377⟩,⟨Z3074,Z6656,Z3074,Z3074⟩⟩,⟨⟨Z760,Z4248,(R Z7808 u104 104),Z760⟩,⟨(R u27 Z1572 27),Z5091,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2547,(R Z5910 u94 94),Z2547,Z2547⟩,⟨Z3258,(R Z6842 u98 98),Z3258,Z3258⟩⟩,⟨⟨(R u91 Z971 91),Z4544,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1813,Z5244,Z1813,Z1813⟩,⟨Z2697,Z6329,Z2697,Z2697⟩,⟨Z3382,Z7365,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R (R u7 (R Z322 u5 5) 7) u8 8),Z3696,(R Z7652 u104 104),(R (R u7 (R Z322 u5 5) 7) u8 8)⟩,⟨Z1236,(R (R Z4809 u8 8) u56 56),Z1236,Z1236⟩,⟨(R u44 Z2224 44),Z5506,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u57 Z2929 57),(R Z6560 u98 98),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z622,(R Z4000 u8 8),(R Z7737 u98 98),Z622⟩,⟨(R u91 Z1425 91),Z4940,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2412,Z5737,Z2412,Z2412⟩,⟨(R u121 Z3137 121),Z6697,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z789,Z4307,Z7841,Z789⟩,⟨Z1621,Z5127,Z1621,Z1621⟩,⟨Z2594,(R Z5997 u104 104),Z2594,Z2594⟩,⟨(R Z3285 u56 56),(R Z6861 u104 104),(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩,⟨⟨(R u82 Z1016 82),Z4612,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R u101 Z1889 101),(R Z5317 u36 36),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R Z6461 u104 104),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨Z3470,(R Z7424 u98 98),Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3566,(R Z7448 u98 98),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u85 (R (R Z1091 u69 69) u81 81) 85),Z4700,(R u85 (R (R Z1091 u69 69) u81 81) 85),(R u85 (R (R Z1091 u69 69) u81 81) 85)⟩,⟨(R u37 (R u7 Z1971 7) 37),Z5372,(R u37 (R u7 Z1971 7) 37),(R u37 (R u7 Z1971 7) 37)⟩,⟨Z2797,(R Z6498 u94 94),Z2797,Z2797⟩⟩,⟨⟨(R u74 Z488 74),Z3809,Z7680,(R u74 Z488 74)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4852 u8 8),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2316 101),(R Z5616 u36 36),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z2950 57),Z6596,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u6 Z679 6),Z4096,(R Z7764 u98 98),(R u6 Z679 6)⟩,⟨Z1508,Z5029,Z1508,Z1508⟩,⟨Z2443,(R (R Z5779 u36 36) u56 56),Z2443,Z2443⟩,⟨Z3186,(R Z6782 u94 94),Z3186,Z3186⟩⟩,⟨⟨Z818,Z4416,Z818,Z818⟩,⟨(R Z1656 u94 94),(R Z5154 u36 36),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2656,(R Z6252 u94 94),Z2656,Z2656⟩,⟨Z3308,Z7303,Z3308,Z3308⟩⟩⟩,⟨⟨⟨Z141,Z3613,Z7474,Z141⟩,⟨(R u7 Z1156 7),(R Z4755 u8 8),(R u7 Z1156 7),(R u7 Z1156 7)⟩,⟨(R u57 Z2070 57),Z5417,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2839,(R Z6521 u94 94),Z2839,Z2839⟩⟩,⟨⟨(R u27 Z522 27),Z3841,(R Z7699 u94 94),(R u27 Z522 27)⟩,⟨(R u91 Z1380 91),(R Z4874 u8 8),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2355 u38 38),Z5661,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u121 Z2982 121),(R Z6618 u104 104),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z728,Z4180,Z7788,Z728⟩,⟨Z1524,Z5073,Z1524,Z1524⟩,⟨Z2477,(R Z5849 u56 56),Z2477,Z2477⟩,⟨Z3232,Z6828,Z3232,Z3232⟩⟩,⟨⟨(R u82 Z927 82),(R Z4500 u56 56),(R u82 Z927 82),(R u82 Z927 82)⟩,⟨(R Z1786 u36 36),Z5185,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2685,(R Z6306 u94 94),Z2685,Z2685⟩,⟨Z3339,(R Z7351 u94 94),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z187,Z3649,(R Z7638 u94 94),Z187⟩,⟨Z1206,(R (R Z4780 u8 8) u56 56),Z1206,Z1206⟩,⟨Z2170,(R Z5460 u56 56),Z2170,Z2170⟩,⟨Z2894,(R (R Z6538 u98 98) u104 104),Z2894,Z2894⟩⟩,⟨⟨(R u44 Z584 44),Z3882,(R Z7723 u94 94),(R u44 Z584 44)⟩,⟨(R u27 Z1397 27),(R Z4903 u8 8),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2381,(R Z5710 u36 36),Z2381,Z2381⟩,⟨Z3100,Z6663,Z3100,Z3100⟩⟩,⟨⟨(R Z772 u71 71),Z4267,(R Z7812 u104 104),(R Z772 u71 71)⟩,⟨(R u91 Z1586 91),Z5097,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2563 u18 18),Z5968,(R Z2563 u18 18),(R Z2563 u18 18)⟩,⟨Z3263,(R Z6846 u98 98),Z3263,Z3263⟩⟩,⟨⟨(R Z985 u81 81),(R Z4560 u36 36),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1854,Z5265,Z1854,Z1854⟩,⟨(R u37 Z2703 37),Z6342,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3388,(R Z7373 u104 104),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z396,Z3746,Z7657,Z396⟩,⟨Z1240,(R Z4819 u8 8),Z1240,Z1240⟩,⟨(R u44 Z2230 44),Z5521,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2933 121),(R Z6565 u98 98),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z642 u5 5),(R Z4016 u8 8),(R (R Z7742 u98 98) u104 104),(R Z642 u5 5)⟩,⟨(R u91 Z1429 91),Z4972,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2425,Z5750,Z2425,Z2425⟩,⟨(R u121 Z3144 121),Z6702,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R Z798 u8 8),Z4324,Z7846,(R Z798 u8 8)⟩,⟨Z1627,Z5133,Z1627,Z1627⟩,⟨Z2618,Z6005,Z2618,Z2618⟩,⟨Z3292,Z6872,Z3292,Z3292⟩⟩,⟨⟨Z1025,(R Z4636 u56 56),Z1025,Z1025⟩,⟨(R u101 Z1894 101),Z5345,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2758,Z6469,Z2758,Z2758⟩,⟨Z3483,Z7429,Z3483,Z3483⟩⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3572,(R Z7452 u98 98),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1095,(R Z4716 u56 56),Z1095,Z1095⟩,⟨(R u101 Z1995 101),(R (R Z5378 u36 36) u56 56),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2802,(R (R Z6503 u94 94) u104 104),Z2802,Z2802⟩⟩,⟨⟨(R u74 Z495 74),Z3816,Z7685,(R u74 Z495 74)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4858 u8 8),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2325,Z5635,Z2325,Z2325⟩,⟨(R u57 Z2954 57),(R Z6606 u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u6 Z686 6),Z4116,(R Z7768 u98 98),(R u6 Z686 6)⟩,⟨Z1512,(R Z5038 u56 56),Z1512,Z1512⟩,⟨(R u44 Z2447 44),(R Z5787 u36 36),(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3196,Z6788,Z3196,Z3196⟩⟩,⟨⟨Z822,Z4444,Z822,Z822⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5159,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R (R Z2672 u36 36) u56 56),Z6260,(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩,⟨Z3312,(R Z7333 u98 98),Z3312,Z3312⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3619,Z7478,(R (R Z164 u8 8) u36 36)⟩,⟨(R Z1170 u21 21),(R Z4759 u8 8),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u121 Z2106 121),Z5430,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2850,(R Z6525 u94 94),Z2850,Z2850⟩⟩,⟨⟨(R u91 Z544 91),Z3860,(R Z7703 u94 94),(R u91 Z544 91)⟩,⟨(R u91 Z1384 91),(R Z4882 u8 8),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2366,Z5675,Z2366,Z2366⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z6622 u104 104),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z737,Z4212,Z7793,Z737⟩,⟨(R u27 Z1558 27),(R Z5078 u36 36),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R (R Z2486 u104 104) u108 108),(R Z5853 u56 56),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨Z3239,(R Z6833 u94 94),Z3239,Z3239⟩⟩,⟨⟨(R u82 (R (R Z934 u66 66) u81 81) 82),(R Z4516 u36 36),(R u82 (R (R Z934 u66 66) u81 81) 82),(R u82 (R (R Z934 u66 66) u81 81) 82)⟩,⟨Z1791,Z5190,Z1791,Z1791⟩,⟨Z2689,(R Z6312 u98 98),Z2689,Z2689⟩,⟨Z3353,(R Z7356 u98 98),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3665,(R Z7643 u98 98),(R Z191 u66 66)⟩,⟨(R (R Z1226 u8 8) u56 56),(R (R Z4789 u8 8) u36 36),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z2209,(R Z5465 u36 36),Z2209,Z2209⟩,⟨Z2903,(R Z6547 u98 98),Z2903,Z2903⟩⟩,⟨⟨Z596,Z3891,(R Z7727 u94 94),Z596⟩,⟨(R u27 Z1401 27),Z4913,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2392,(R Z5715 u36 36),Z2392,Z2392⟩,⟨Z3105,Z6677,Z3105,Z3105⟩⟩,⟨⟨(R Z776 u71 71),(R Z4276 u36 36),(R Z7816 u104 104),(R Z776 u71 71)⟩,⟨(R u91 Z1596 91),(R Z5105 u36 36),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2568,(R Z5985 u94 94),Z2568,Z2568⟩,⟨Z3268,Z6852,Z3268,Z3268⟩⟩,⟨⟨Z1007,(R (R Z4576 u36 36) u56 56),Z1007,Z1007⟩,⟨(R (R Z1868 u98 98) u108 108),Z5282,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u37 Z2714 37),(R Z6452 u94 94),(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3443,Z7383,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R (R (R Z403 u70 70) u71 71) u104 104),Z3756,(R Z7662 u104 104),(R (R (R Z403 u70 70) u71 71) u104 104)⟩,⟨Z1244,(R (R Z4828 u8 8) u36 36),Z1244,Z1244⟩,⟨(R u44 Z2239 44),(R Z5550 u36 36),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2937 121),(R Z6569 u104 104),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z656,(R Z4032 u8 8),(R (R Z7746 u98 98) u104 104),Z656⟩,⟨Z1470,Z4989,Z1470,Z1470⟩,⟨Z2431,(R Z5760 u36 36),Z2431,Z2431⟩,⟨Z3158,Z6767,Z3158,Z3158⟩⟩,⟨⟨(R Z803 u8 8),Z4352,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1631,Z5139,Z1631,Z1631⟩,⟨Z2627,Z6016,Z2627,Z2627⟩,⟨Z3296,Z6879,Z3296,Z3296⟩⟩,⟨⟨(R u82 Z1029 82),Z4652,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R u101 Z1899 101),Z5351,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R (R Z2774 u38 38) u56 56),Z6476,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,⟨Z3512,Z7433,Z3512,Z3512⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41274 ok41274)
