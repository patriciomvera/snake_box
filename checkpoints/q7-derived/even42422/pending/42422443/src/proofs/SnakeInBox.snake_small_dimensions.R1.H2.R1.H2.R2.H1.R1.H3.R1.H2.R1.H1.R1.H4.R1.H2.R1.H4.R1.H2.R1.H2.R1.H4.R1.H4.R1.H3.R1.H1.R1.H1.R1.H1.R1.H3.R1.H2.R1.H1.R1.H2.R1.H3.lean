import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s30157 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 125355869110316) (lf 9445669823322025230406) (lf 155655)) (node (lf 128105521160329) (lf 9298167918430513791028) (lf 128105521160329) (lf 128105521160329)) (node (lf 1826959) (lf 1112519964609069148) (lf 1826959) (lf 1826959)) (node (lf 141303419314385) (lf 8191246159524894654478) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 188435) (lf 136354475212896) (lf 188435) (lf 188435)) (node (lf 106114751783081) (lf 1080987070099226720) (lf 106114751783081) (lf 106114751783081)) (node (lf 1135030266232471708) (lf 8191093033839028895752) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 1153058410315186360) (lf 9445669799132769419290) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 4093878285) (lf 9371810766343270563868) (lf 4093878285) (lf 4093878285)) (node (lf 12953526425) (lf 999897532962947084) (lf 12953526425) (lf 12953526425)) (node (lf 134705812644005) (lf 8559982881516640485388) (lf 134705812644005) (lf 134705812644005)) (node (lf 70926889590849) (lf 8707908125872637149216) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 11208532131) (lf 9150666016837537234984) (lf 11208532131) (lf 11208532131)) (node (lf 12953575599) (lf 13289021510) (lf 12953575599) (lf 12953575599)) (node (lf 558507933760831588) (lf 9445732841830971326476) (lf 558507933760831588) (lf 558507933760831588)) (node (lf 3383707) (lf 130854501072956) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1006706695) (lf 14228553780) (lf 8560280156475442823248) (lf 1006706695)) (node (lf 59926403915789) (lf 9298239979323086733370) (lf 59926403915789) (lf 59926403915789)) (node (lf 14295916691) (lf 5903588682303826657288) (lf 14295916691) (lf 14295916691)) (node (lf 2007251) (lf 9445777878926756741134) (lf 2007251) (lf 2007251))) (node (node (lf 10671562903) (lf 6641530511643681980440) (lf 10671562903) (lf 10671562903)) (node (lf 417827) (lf 9372063005305799114848) (lf 417827) (lf 417827)) (node (lf 53332690051153) (lf 8191147077034557440008) (lf 53332690051153) (lf 53332690051153)) (node (lf 114852675792889672658419804) (lf 7305649331493499338784) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 990895282853224588) (lf 9298239962830412316700) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 35738222026805) (lf 1071955127135223822) (lf 35738222026805) (lf 35738222026805)) (node (lf 131407277777063) (lf 7674584201973245181964) (lf 131407277777063) (lf 131407277777063)) (node (lf 141304224555201) (lf 7305703376888051138596) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 125906229436579) (lf 9298023798844391161900) (lf 125906229436579) (lf 125906229436579)) (node (lf 96718788228421268288241696) (lf 15972810803) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 69826572574823) (lf 8707556835206096961550) (lf 69826572574823) (lf 69826572574823)) (node (lf 138548666662936) (lf 127558113624156) (lf 138548666662936) (lf 138548666662936)))) (node (node (node (lf 110511187370119) (lf 138550948364346) (lf 9445777921807710224476) (lf 110511187370119)) (node (lf 1062952877965025420) (lf 9150666030031676768320) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1108007568553853078) (lf 6493893499862860808200) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8389566517) (lf 9445471640749164757018) (lf 8389566517) (lf 8389566517))) (node (node (lf 101165808427158) (lf 963880281621315608) (lf 101165808427158) (lf 101165808427158)) (node (lf 1098979476296319140) (lf 135802974158899) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 6510223393) (lf 8707800026287440527368) (lf 6510223393) (lf 6510223393)) (node (lf 139104127525053) (lf 140748226822176) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 105014032031887) (lf 6862999535715749363752) (lf 105014032031887) (lf 105014032031887)) (node (lf 33538661785629) (lf 1112497970349654048) (lf 33538661785629) (lf 33538661785629)) (node (lf 66528037642281) (lf 140746884644876) (lf 66528037642281) (lf 66528037642281)) (node (lf 3473717) (lf 8117504231320823922724) (lf 3473717) (lf 3473717))) (node (node (lf 6912598055) (lf 9372026947921477763116) (lf 6912598055) (lf 6912598055)) (node (lf 7121298999747529801888) (lf 1062947930162167856) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 70926084202601) (lf 6936714440123032567822) (lf 70926084202601) (lf 70926084202601)) (node (lf 95668115193886) (lf 8191246178216592326704) (lf 95668115193886) (lf 95668115193886)))) (node (node (node (lf 24191134965770) (lf 16644636792) (lf 24191134965770) (lf 24191134965770)) (node (lf 1450033) (lf 1135030264822464608) (lf 1450033) (lf 1450033)) (node (lf 6376087579) (lf 87970057289736) (lf 6376087579) (lf 6376087579)) (node (lf 2040055) (lf 8781442897289941483546) (lf 2040055) (lf 2040055))) (node (node (lf 2214830107) (lf 8486258964412544385052) (lf 2214830107) (lf 2214830107)) (node (lf 1368215) (lf 1112516660436992008) (lf 1368215) (lf 1368215)) (node (lf 1153045214564843680) (lf 78074720927756) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 9445881521099733975230) (lf 9445624766435030515744) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 123705863954589) (lf 1035937876733116456) (lf 123705863954589) (lf 123705863954589)) (node (lf 139100905971885) (lf 936847139790258212) (lf 139100905971885) (lf 139100905971885)) (node (lf 9150666052579048063176) (lf 8781541968785162420236) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3539303) (lf 9445804912619148918820) (lf 3539303) (lf 3539303))) (node (node (lf 89464347826477860678582280) (lf 9298239972726016966702) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 128107132035209) (lf 1071965574978715718) (lf 128107132035209) (lf 128107132035209)) (node (lf 132507192107241) (lf 129751902421006) (lf 132507192107241) (lf 132507192107241)) (node (lf 13423149096) (lf 8707908134668730171440) (lf 13423149096) (lf 13423149096))))) (node (node (node (node (lf 1106053) (lf 139649520484396) (lf 8781641079862801956934) (lf 1106053)) (node (lf 8560118005452542083208) (lf 9371972909123995729972) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 7516979281) (lf 1153057309192093790) (lf 7516979281) (lf 7516979281)) (node (lf 9445818464107210014928) (lf 9445624756539425865742) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 14161240211) (lf 131956697071716) (lf 14161240211) (lf 14161240211)) (node (lf 132503030833321) (lf 1135032464651026532) (lf 132503030833321) (lf 132503030833321)) (node (lf 69825498701911) (lf 96766150443016) (lf 69825498701911) (lf 69825498701911)) (node (lf 8523833403) (lf 8781641055673546145818) (lf 8523833403) (lf 8523833403))) (node (node (lf 88521223397517) (lf 1080973872201596956) (lf 88521223397517) (lf 88521223397517)) (node (lf 16711622809) (lf 1044912087350706188) (lf 16711622809) (lf 16711622809)) (node (lf 1062977070778040484) (lf 6493974566855176880140) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 70926621089889) (lf 9445804910420125663264) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 24741763391523) (lf 8412499018511429255212) (lf 24741763391523) (lf 24741763391523)) (node (lf 12819325087) (lf 13959618640) (lf 12819325087) (lf 12819325087)) (node (lf 558507933760782380) (lf 8781713105571002810380) (lf 558507933760782380) (lf 558507933760782380)) (node (lf 85772107743256) (lf 122059079008326) (lf 85772107743256) (lf 85772107743256)))) (node (node (node (lf 10134560903) (lf 131953475846196) (lf 8560289163674697580624) (lf 10134560903)) (node (lf 97318390243469) (lf 1080973874617516096) (lf 97318390243469) (lf 97318390243469)) (node (lf 14765695186) (lf 7305541231908302716936) (lf 14765695186) (lf 14765695186)) (node (lf 2023635) (lf 87971265249306) (lf 2023635) (lf 2023635))) (node (node (lf 14429642899) (lf 900812294651707416) (lf 14429642899) (lf 14429642899)) (node (lf 1466531) (lf 9150666049822886068324) (lf 1466531) (lf 1466531)) (node (lf 8657838175) (lf 7305757404690416893960) (lf 8657838175) (lf 8657838175)) (node (lf 114852675792886373586534460) (lf 8560027928508030550048) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 34636831121423) (lf 954868684722536478) (lf 34636831121423) (lf 34636831121423)) (node (lf 33539064504365) (lf 12013748250) (lf 33539064504365) (lf 33539064504365)) (node (lf 9076870068535266164902) (lf 8707601870102859120652) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 9482770506746634698944) (lf 8707655926492527198244) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 125906229469349) (lf 1008916279237279788) (lf 125906229469349) (lf 125906229469349)) (node (lf 141300197744829) (lf 17181335680) (lf 141300197744829) (lf 141300197744829)) (node (lf 567515133149790310) (lf 6493974567954688507918) (lf 567515133149790310) (lf 567515133149790310)) (node (lf 94568469331996) (lf 127558247841886) (lf 94568469331996) (lf 94568469331996)))) (node (node (node (lf 756688309476966532) (lf 123158187999296) (lf 8707908159957497610334) (lf 756688309476966532)) (node (lf 11142328850567662002214) (lf 9372062987713613070400) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 8120885273) (lf 8559928836122088685576) (lf 8120885273) (lf 8120885273)) (node (lf 16712114389) (lf 114359544709146) (lf 16712114389) (lf 16712114389))) (node (node (lf 32437673631771) (lf 963886878691082264) (lf 32437673631771) (lf 32437673631771)) (node (lf 93696104730989123072213014) (lf 720650710592782344) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 123710025212065) (lf 8560280116893024223240) (lf 123710025212065) (lf 123710025212065)) (node (lf 9445872513899808129212) (lf 8191147090228696973344) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 8191210140627843104910) (lf 9297969753449839362088) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4575080794194715181084) (lf 1044923081459916832) (lf 4575080794194715181084) (lf 4575080794194715181084)) (node (lf 136904835916005) (lf 8191147079233580695564) (lf 136904835916005) (lf 136904835916005)) (node (lf 3359035) (lf 8781587017975575740452) (lf 3359035) (lf 3359035))) (node (node (lf 15503515811) (lf 9298023799943902789678) (lf 15503515811) (lf 15503515811)) (node (lf 9445602264933327044768) (lf 1112497972228702268) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 70926084202545) (lf 8191093037137563779086) (lf 70926084202545) (lf 70926084202545)) (node (lf 117658348077086) (lf 8117504237917893689392) (lf 117658348077086) (lf 117658348077086)))) (node (node (node (lf 11543879812) (lf 15302557796) (lf 11543879812) (lf 11543879812)) (node (lf 62125695688745) (lf 1117018065336205412) (lf 62125695688745) (lf 62125695688745)) (node (lf 68725987057693) (lf 7674566185375712411656) (lf 68725987057693) (lf 68725987057693)) (node (lf 2039929) (lf 8560136011600552755226) (lf 2039929) (lf 2039929))) (node (node (lf 1946378253) (lf 6862963500321660567580) (lf 1946378253) (lf 1946378253)) (node (lf 4362543157) (lf 1153019920025387016) (lf 4362543157) (lf 4362543157)) (node (lf 126459139874978) (lf 8117206980551277395980) (lf 126459139874978) (lf 126459139874978)) (node (lf 70927023841401) (lf 8707800039481580060704) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 106113677893785) (lf 1008922876038610984) (lf 106113677893785) (lf 106113677893785)) (node (lf 9298023808194401697948) (lf 1112516662316040228) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 9150666052579047833768) (lf 8560226075896518934540) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3424627) (lf 120958090969136) (lf 3424627) (lf 3424627))) (node (node (lf 97318121824393) (lf 8264979113515059462196) (lf 97318121824393) (lf 97318121824393)) (node (lf 127556839325832) (lf 990906275217506384) (lf 127556839325832) (lf 127556839325832)) (node (lf 141303419363561) (lf 7674638246268285353998) (lf 141303419363561) (lf 141303419363561)) (node (lf 131952670539816) (lf 8560181066288524214332) (lf 131952670539816) (lf 131952670539816))))) (node (node (node (node (lf 1335431) (lf 123156980039726) (lf 8781650087062056714310) (lf 1335431)) (node (lf 33538393350181) (lf 8855301948771138011194) (lf 33538393350181) (lf 33538393350181)) (node (lf 7516979281) (lf 1153057309863182440) (lf 7516979281) (lf 7516979281)) (node (lf 9445818463007429755056) (lf 8191345238716696985614) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 28589181566994) (lf 136354877866086) (lf 28589181566994) (lf 28589181566994)) (node (lf 8855301943827497320616) (lf 1135043459767304312) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 567506335982895190) (lf 120955406614536) (lf 567506335982895190) (lf 567506335982895190)) (node (lf 2072701) (lf 8781650062872800903194) (lf 2072701) (lf 2072701))) (node (node (lf 121506572230797) (lf 1008922875233304604) (lf 121506572230797) (lf 121506572230797)) (node (lf 105016045559963) (lf 1112519959240359948) (lf 105016045559963) (lf 105016045559963)) (node (lf 1892455) (lf 8117288045344570212364) (lf 1892455) (lf 1892455)) (node (lf 4759827492747350900800) (lf 114360215797796) (lf 4759827492747350900800) (lf 4759827492747350900800))) (node (node (lf 55528894341157) (lf 9297969755648862617644) (lf 55528894341157) (lf 55528894341157)) (node (lf 17114325151) (lf 14899634270) (lf 17114325151) (lf 17114325151)) (node (lf 139104127590573) (lf 84671925010446) (lf 139104127590573) (lf 139104127590573)) (node (lf 95667712540696) (lf 140750776959046) (lf 95667712540696) (lf 95667712540696)))) (node (node (node (lf 11208351879) (lf 105565599039546) (lf 9445777915210640457808) (lf 11208351879)) (node (lf 130304007577741) (lf 1135023667215827008) (lf 130304007577741) (lf 130304007577741)) (node (lf 1761367) (lf 8559919828922833928200) (lf 1761367) (lf 1761367)) (node (lf 2056371) (lf 8707583863400931000346) (lf 2056371) (lf 2056371))) (node (node (lf 2214797321) (lf 9150359763266782461976) (lf 2214797321) (lf 2214797321)) (node (lf 4094074917) (lf 9150666050922397696102) (lf 4094074917) (lf 4094074917)) (node (lf 70925010329633) (lf 8707709954294892953608) (lf 70925010329633) (lf 70925010329633)) (node (lf 141304224719085) (lf 103364830920736) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 88521357615255) (lf 1117009266424610846) (lf 88521357615255) (lf 88521357615255)) (node (lf 68723570860077) (lf 1071955127940530202) (lf 68723570860077) (lf 68723570860077)) (node (lf 66527500755045) (lf 103363488743436) (lf 66527500755045) (lf 66527500755045)) (node (lf 3383707) (lf 8191201135623248773156) (lf 3383707) (lf 3383707))) (node (node (lf 125906229436549) (lf 1117002670294368300) (lf 125906229436549) (lf 125906229436549)) (node (lf 106115557171377) (lf 1112497971423395888) (lf 106115557171377) (lf 106115557171377)) (node (lf 17114734831) (lf 8117288046444081840142) (lf 17114734831) (lf 17114734831)) (node (lf 13423050780) (lf 130857453863016) (lf 13423050780) (lf 13423050780)))) (node (node (node (lf 900812294652502150) (lf 138551351017536) (lf 9445804950002544263272) (lf 900812294652502150)) (node (lf 131404458762415) (lf 126458065911910) (lf 131404458762415) (lf 131404458762415)) (node (lf 8053768216) (lf 6493947543058389352456) (lf 8053768216) (lf 8053768216)) (node (lf 16980549813) (lf 129752707727386) (lf 16980549813) (lf 16980549813))) (node (node (lf 3320675158540593283082) (lf 1117009266021957656) (lf 3320675158540593283082) (lf 3320675158540593283082)) (node (lf 1515671) (lf 806241099449761800) (lf 1515671) (lf 1515671)) (node (lf 141302345474257) (lf 8707863076682223829000) (lf 141302345474257) (lf 141302345474257)) (node (lf 70927023726687) (lf 7305757417884556427296) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 35736342749213) (lf 9297996775047603634216) (lf 35736342749213) (lf 35736342749213)) (node (lf 139100906021045) (lf 11006271524) (lf 139100906021045) (lf 139100906021045)) (node (lf 136905372803301) (lf 8117414146134136815628) (lf 136905372803301) (lf 136905372803301)) (node (lf 3408193) (lf 8707854084876131860516) (lf 3408193) (lf 3408193))) (node (node (lf 8486285992611741450374) (lf 1026930677881012270) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5771943942) (lf 1112503470458011718) (lf 5771943942) (lf 5771943942)) (node (lf 62129722695729) (lf 9445471634152094990350) (lf 62129722695729) (lf 62129722695729)) (node (lf 136350046027806) (lf 8781587024572645507120) (lf 136350046027806) (lf 136350046027806)))) (node (node (node (lf 16493681131526) (lf 123159664394326) (lf 16493681131526) (lf 16493681131526)) (node (lf 62126769446957) (lf 1117024662405972080) (lf 62126769446957) (lf 62126769446957)) (node (lf 68175962783772) (lf 8707583853505326350344) (lf 68175962783772) (lf 68175962783772)) (node (lf 113643749955258445950943288) (lf 8191246166121964421146) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 51129237069837) (lf 8855220867485170778140) (lf 51129237069837) (lf 51129237069837)) (node (lf 8120705081) (lf 16577036300) (lf 8120705081) (lf 8120705081)) (node (lf 7047258149) (lf 8781289767206029213708) (lf 7047258149) (lf 7047258149)) (node (lf 70927023808625) (lf 8560280130087163756576) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 864779649745649816) (lf 9298167911833444024360) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 4362592303) (lf 1153019921904435236) (lf 4362592303) (lf 4362592303)) (node (lf 8255283307) (lf 8191345237617185357836) (lf 8255283307) (lf 8255283307)) (node (lf 3424633) (lf 130853695766576) (lf 3424633) (lf 3424633))) (node (node (lf 97318121808009) (lf 8855301945472603127860) (lf 97318121808009) (lf 97318121808009)) (node (lf 1712327) (lf 1062963873282097232) (lf 1712327) (lf 1712327)) (node (lf 141303419363505) (lf 8707655914397899292686) (lf 141303419363505) (lf 141303419363505)) (node (lf 95669054717996) (lf 8707854098070271393852) (lf 95669054717996) (lf 95669054717996))))) (node (node (node (node (lf 11074084997) (lf 139649654702126) (lf 9445777909713082318918) (lf 11074084997)) (node (lf 59927477755949) (lf 1135017069743407162) (lf 59927477755949) (lf 59927477755949)) (node (lf 132506252353737) (lf 1153057310131617900) (lf 132506252353737) (lf 132506252353737)) (node (lf 111830139851395718072385586) (lf 8707863079980758712334) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 3489890328) (lf 138555109113976) (lf 3489890328) (lf 3489890328)) (node (lf 1080969475564863656) (lf 9150666047623862812768) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 17114587351) (lf 130851011411976) (lf 17114587351) (lf 17114587351)) (node (lf 70926889361469) (lf 9445804907121590779930) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 121508719763613) (lf 1135023664799907868) (lf 121508719763613) (lf 121508719763613)) (node (lf 9224227824150620029082) (lf 16577052686) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 61029808136231) (lf 8781370831999322030092) (lf 61029808136231) (lf 61029808136231)) (node (lf 141304358772929) (lf 129753378816036) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 450388552992489509) (lf 900825490133614636) (lf 450388552992489509) (lf 450388552992489509)) (node (lf 70922862567473) (lf 15570231400) (lf 70922862567473) (lf 70922862567473)) (node (lf 138554573168812) (lf 7674539167076483022862) (lf 138554573168812) (lf 138554573168812)) (node (lf 123155503644696) (lf 129756331606096) (lf 123155503644696) (lf 123155503644696)))) (node (node (node (lf 1610686470) (lf 125356808634426) (lf 8707863122861712195676) (lf 1610686470)) (node (lf 130304812884109) (lf 9150593972437638709312) (lf 130304812884109) (lf 130304812884109)) (node (lf 103367511432038389123694614) (lf 5682236760618164142088) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 9224480056518695862450) (lf 8117306067439661121562) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 88520954929289) (lf 954858788715085848) (lf 88520954929289) (lf 88520954929289)) (node (lf 134702859460773) (lf 135798813253640) (lf 134702859460773) (lf 134702859460773)) (node (lf 70925010313297) (lf 8707754990291166740488) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304224522429) (lf 122056528871456) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 88521357582479) (lf 8412490009113151242280) (lf 88521357582479) (lf 88521357582479)) (node (lf 68723839311925) (lf 12013797408) (lf 68723839311925) (lf 68723839311925)) (node (lf 66527500754985) (lf 122055186694156) (lf 66527500754985) (lf 66527500754985)) (node (lf 3457321) (lf 8117459195324550135844) (lf 3457321) (lf 3457321))) (node (node (lf 8412526037914533249156) (lf 8486529189186280128556) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 106115288670369) (lf 990888683031461936) (lf 106115288670369) (lf 106115288670369)) (node (lf 62129856946281) (lf 8781370833098833657870) (lf 62129856946281) (lf 62129856946281)) (node (lf 136349911810076) (lf 140753461313646) (lf 136349911810076) (lf 136349911810076)))) (node (node (node (lf 221195) (lf 15034024032) (lf 221195) (lf 221195)) (node (lf 1071953480082833550) (lf 1008923977697722454) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 8255152219) (lf 8191047997842755108872) (lf 8255152219) (lf 8255152219)) (node (lf 991351) (lf 8117360110635189665818) (lf 991351) (lf 991351))) (node (node (lf 102265185861787) (lf 9372026936926361485336) (lf 102265185861787) (lf 102265185861787)) (node (lf 1466519) (lf 936847137911209992) (lf 1466519) (lf 1466519)) (node (lf 1153045214564942032) (lf 8781695088973470040072) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 141304358887647) (lf 8781496943784004911136) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 432380750814494748) (lf 9150449844055423057960) (lf 432380750814494748) (lf 432380750814494748)) (node (lf 106115557138589) (lf 846775147242684452) (lf 106115557138589) (lf 106115557138589)) (node (lf 136904835899561) (lf 8117459182130410602508) (lf 136904835899561) (lf 136904835899561)) (node (lf 3539287) (lf 8781650068370359042084) (lf 3539287) (lf 3539287))) (node (node (lf 57727112224777) (lf 9150593962542034059310) (lf 57727112224777) (lf 57727112224777)) (node (lf 1035945575462789254) (lf 1112511167039520838) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 70926084153425) (lf 114358739402766) (lf 70926084153425) (lf 70926084153425)) (node (lf 95668786282536) (lf 8781641067768174051376) (lf 95668786282536) (lf 95668786282536)))) (node (node (node (lf 11745222791) (lf 139652339056726) (lf 11745222791) (lf 11745222791)) (node (lf 504438345926279208) (lf 1080981572541087830) (lf 504438345926279208) (lf 504438345926279208)) (node (lf 139103322218653) (lf 6936714436824497684488) (lf 139103322218653) (lf 139103322218653)) (node (lf 1153058410315284712) (lf 8191291202118238208026) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 6241394717) (lf 7084387479601361141788) (lf 6241394717) (lf 6241394717)) (node (lf 12416622761) (lf 1112497969007476748) (lf 12416622761) (lf 12416622761)) (node (lf 130307766132963) (lf 7305604284502109274124) (lf 130307766132963) (lf 130307766132963)) (node (lf 70927023743041) (lf 8560289137286418513952) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 1008911880453079192) (lf 9371972902526925963304) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 4228243487) (lf 12616958003) (lf 4228243487) (lf 4228243487)) (node (lf 68727060930661) (lf 9445723834631716569100) (lf 68727060930661) (lf 68727060930661)) (node (lf 3416479) (lf 120958896275516) (lf 3416479) (lf 3416479))) (node (node (lf 128104447385737) (lf 1035937877538422836) (lf 128104447385737) (lf 128104447385737)) (node (lf 1827015) (lf 1153057308252569680) (lf 1827015) (lf 1827015)) (node (lf 132507057856689) (lf 8560136005003482988558) (lf 132507057856689) (lf 132507057856689)) (node (lf 13423181868) (lf 8117504250012521594950) (lf 13423181868) (lf 13423181868)))))) (node (node (node (node (node (lf 286727) (lf 131952938975276) (lf 8191345269503022563398) (lf 286727)) (node (lf 6789194545579406164104) (lf 9371954894725486215220) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1958031) (lf 1062971569863491678) (lf 1958031) (lf 1958031)) (node (lf 141303419314353) (lf 8560181040999756775438) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 221203) (lf 138553498501216) (lf 221203) (lf 221203)) (node (lf 132503030849705) (lf 1117015867118256224) (lf 132503030849705) (lf 132503030849705)) (node (lf 138553499295900) (lf 8707601867903835865096) (lf 138553499295900) (lf 138553499295900)) (node (lf 8523849851) (lf 8191345245313766752282) (lf 8523849851) (lf 8523849851))) (node (node (lf 6241361933) (lf 116561655595036) (lf 6241361933) (lf 6241361933)) (node (lf 16711688377) (lf 1112511163147206668) (lf 16711688377) (lf 16711688377)) (node (lf 134706081079461) (lf 8781343810401557757964) (lf 134706081079461) (lf 134706081079461)) (node (lf 70926889525345) (lf 8781695102167609573408) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 15235063971) (lf 9298275998224501112872) (lf 15235063971) (lf 15235063971)) (node (lf 12953575583) (lf 16577511494) (lf 12953575583) (lf 12953575583)) (node (lf 504463088763568172) (lf 8707908114877520871436) (lf 504463088763568172) (lf 504463088763568172)) (node (lf 3408255) (lf 140750105870396) (lf 3408255) (lf 3408255)))) (node (node (node (lf 4764803079) (lf 123157382692916) (lf 8707854109065387671632) (lf 4764803079)) (node (lf 59927477723149) (lf 116561655889984) (lf 59927477723149) (lf 59927477723149)) (node (lf 14430134419) (lf 6051162634893771505672) (lf 14430134419) (lf 14430134419)) (node (lf 2007219) (lf 8781713106670514438158) (lf 2007219) (lf 2007219))) (node (node (lf 10268893319) (lf 954848893110288408) (lf 10268893319) (lf 10268893319)) (node (lf 417811) (lf 9372081019704308629600) (lf 417811) (lf 417811)) (node (lf 70925010329693) (lf 8560081958509419560968) (lf 70925010329693) (lf 70925010329693)) (node (lf 114852675792889672658419772) (lf 7674584212968361459744) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1302559) (lf 9372026939125384740892) (lf 1302559) (lf 1302559)) (node (lf 35738222026797) (lf 1153019920428040206) (lf 35738222026797) (lf 35738222026797)) (node (lf 9076870068535266394310) (lf 8117306059743079727116) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 141303956250817) (lf 7674638258362913259556) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 99517413531813) (lf 9371810775139363586092) (lf 99517413531813) (lf 99517413531813)) (node (lf 96718788228421268019740704) (lf 15973376110) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 62129856897071) (lf 8781343811501069385742) (lf 62129856897071) (lf 62129856897071)) (node (lf 139648178307096) (lf 129757136912476) (lf 139648178307096) (lf 139648178307096)))) (node (node (node (lf 92919001325701) (lf 139650460008506) (lf 8781713149551467921500) (lf 92919001325701)) (node (lf 8707709976289488437388) (lf 9298239982621621616704) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 9076798001593970114710) (lf 6936615357632695353352) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7852564533) (lf 96767358402586) (lf 7852564533) (lf 7852564533))) (node (node (lf 101165338640520) (lf 1008916277895102488) (lf 101165338640520) (lf 101165338640520)) (node (lf 1098981675319574692) (lf 135804450734131) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 70925010214945) (lf 8781587002582412951560) (lf 70925010214945) (lf 70925010214945)) (node (lf 9445872513900345131228) (lf 7305703374689027883040) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 7010483411371519295630) (lf 7084360464600666636328) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 68723570810925) (lf 936836688792412192) (lf 68723570810925) (lf 68723570810925)) (node (lf 540493534982881380) (lf 7305703363693911605260) (lf 540493534982881380) (lf 540493534982881380)) (node (lf 3522869) (lf 8191291207615796346916) (lf 3522869) (lf 3522869))) (node (node (lf 11745435815) (lf 9372062976718496792620) (lf 11745435815) (lf 11745435815)) (node (lf 9445602264933595545776) (lf 1071955129416925232) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 62129856913489) (lf 7305649321597894688782) (lf 62129856913489) (lf 62129856913489)) (node (lf 105563719991326) (lf 8560181059691454447664) (lf 105563719991326) (lf 105563719991326)))) (node (node (node (lf 95118293049477) (lf 16913072252) (lf 95118293049477) (lf 95118293049477)) (node (lf 26941189365801) (lf 1144037464077221984) (lf 26941189365801) (lf 26941189365801)) (node (lf 104576584825608357357961242) (lf 6493974564656153624584) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2089207) (lf 9445525683944693301274) (lf 2089207) (lf 2089207))) (node (node (lf 18143888236557) (lf 8855193845887406506012) (lf 18143888236557) (lf 18143888236557)) (node (lf 2023591) (lf 1062947927477813256) (lf 2023591) (lf 2023591)) (node (lf 1153045214430625952) (lf 6493893502061884063756) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 9445881518900173848766) (lf 8117504229121800667168) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 106113677910169) (lf 1080973873006903336) (lf 106113677910169) (lf 106113677910169)) (node (lf 139100905971869) (lf 990890335318802468) (lf 139100905971869) (lf 139100905971869)) (node (lf 9150666052579048063144) (lf 9445624755439914237964) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3482023) (lf 103365904662576) (lf 3482023) (lf 3482023))) (node (node (lf 97318121824421) (lf 9372026949020989390894) (lf 97318121824421) (lf 97318121824421)) (node (lf 127557309112518) (lf 1153057307581481030) (lf 127557309112518) (lf 127557309112518)) (node (lf 141303419363565) (lf 130851414065166) (lf 141303419363565) (lf 141303419363565)) (node (lf 123156577386536) (lf 8781695110963702595632) (lf 123156577386536) (lf 123156577386536))))) (node (node (node (node (lf 1204357) (lf 105564793733166) (lf 9445723866517553774662) (lf 1204357)) (node (lf 8560118009301034123400) (lf 9298239976024551850036) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 786513) (lf 1062977067421630568) (lf 786513) (lf 786513)) (node (lf 9445818464107210014896) (lf 8117504219226196017166) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 945853788618670227) (lf 136354743648356) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 132504104607917) (lf 1117024663211278448) (lf 132504104607917) (lf 132504104607917)) (node (lf 53332690001951) (lf 103363220307976) (lf 53332690001951) (lf 53332690001951)) (node (lf 17114833147) (lf 9445723842328297963546) (lf 17114833147) (lf 17114833147))) (node (node (lf 103914654638235) (lf 1117002669220626460) (lf 103914654638235) (lf 103914654638235)) (node (lf 9150449853405299277976) (lf 1112516660705427468) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1099005867797004452) (lf 6936696424625011425292) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 70926621089857) (lf 96768029491236) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 29140078370853) (lf 6862999537914772619308) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114325179) (lf 16577593424) (lf 17114325179) (lf 17114325179)) (node (lf 139104396091621) (lf 9445795892225754628108) (lf 139104396091621) (lf 139104396091621)) (node (lf 86871619387416) (lf 127556637229126) (lf 86871619387416) (lf 86871619387416)))) (node (node (node (lf 11208302727) (lf 136351522422836) (lf 8707863116264642429008) (lf 11208302727)) (node (lf 130304007577765) (lf 1117002671636545600) (lf 130304007577765) (lf 130304007577765)) (node (lf 16376307922) (lf 7674476113383164837896) (lf 16376307922) (lf 16376307922)) (node (lf 2023603) (lf 6936696432321592819738) (lf 2023603) (lf 2023603))) (node (node (lf 14429642887) (lf 954855490180153368) (lf 14429642887) (lf 14429642887)) (node (lf 1466515) (lf 9298276031209849946212) (lf 1466515) (lf 1466515)) (node (lf 6510338081) (lf 8117414143935113560072) (lf 6510338081) (lf 6510338081)) (node (lf 141304224768237) (lf 8707601881097975398432) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 52229017165839) (lf 8265006123018195828766) (lf 52229017165839) (lf 52229017165839)) (node (lf 33539064504349) (lf 16577151002) (lf 33539064504349) (lf 33539064504349)) (node (lf 9076870067985174806694) (lf 8781388846397831544844) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 9482770504547611443392) (lf 8781442902787499622436) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 125905424130181) (lf 1026930677746794540) (lf 125905424130181) (lf 125905424130181)) (node (lf 106115691323553) (lf 17181892736) (lf 106115691323553) (lf 106115691323553)) (node (lf 504464188275212334) (lf 6936696425724523053070) (lf 504464188275212334) (lf 504464188275212334)) (node (lf 95667980976156) (lf 129757271130206) (lf 95667980976156) (lf 95667980976156)))) (node (node (node (lf 900803497552822404) (lf 125357211287616) (lf 8781713150650979549278) (lf 900803497552822404)) (node (lf 97318524477583) (lf 117661972889686) (lf 97318524477583) (lf 97318524477583)) (node (lf 8120967193) (lf 8707502788712033533960) (lf 8120967193) (lf 8120967193)) (node (lf 16712114357) (lf 120956614574106) (lf 16712114357) (lf 16712114357))) (node (node (lf 50029859676187) (lf 1008922874964869144) (lf 50029859676187) (lf 50029859676187)) (node (lf 1515699) (lf 806234502379896840) (lf 1515699) (lf 1515699)) (node (lf 141302345490641) (lf 8707854069482969071624) (lf 141302345490641) (lf 141302345490641)) (node (lf 9335178535360133824700) (lf 8560081971703559094304) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 8191210140627843072142) (lf 7084387486198430908456) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 106115557187765) (lf 1062947929088426016) (lf 106115557187765) (lf 106115557187765)) (node (lf 128108608659625) (lf 8560081960708442816524) (lf 128108608659625) (lf 128108608659625)) (node (lf 3391803) (lf 9445669804630327558180) (lf 3391803) (lf 3391803))) (node (node (lf 11745419399) (lf 9371810776238875213870) (lf 11745419399) (lf 11745419399)) (node (lf 9445602263833815416992) (lf 1044938479656304700) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 62129856716849) (lf 8560027918612425900046) (lf 62129856716849) (lf 62129856716849)) (node (lf 123155906297886) (lf 8191291214212866113584) (lf 123155906297886) (lf 123155906297886)))) (node (node (node (lf 11544002701) (lf 16107864176) (lf 11544002701) (lf 11544002701)) (node (lf 62126769446959) (lf 1144039663100477540) (lf 62126769446959) (lf 62126769446959)) (node (lf 68176164135002) (lf 8117288043145546956808) (lf 68176164135002) (lf 68176164135002)) (node (lf 8121131113) (lf 8781496940485470027802) (lf 8121131113) (lf 8121131113))) (node (node (lf 4093878299) (lf 7084324429206577840156) (lf 4093878299) (lf 4093878299)) (node (lf 3825639465) (lf 806222408020246540) (lf 3825639465) (lf 3825639465)) (node (lf 1876069) (lf 8190993956846249820172) (lf 1876069) (lf 1876069)) (node (lf 70927023841393) (lf 8781587015776552484896) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 123705863938201) (lf 1080980470076669992) (lf 123705863938201) (lf 123705863938201)) (node (lf 9298023808194401632412) (lf 1062947929356861476) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 9150666052578913616040) (lf 8707800028486463782924) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3506547) (lf 122057602613296) (lf 3506547) (lf 3506547))) (node (node (lf 128104984289447) (lf 8855274923874838855732) (lf 128104984289447) (lf 128104984289447)) (node (lf 127557309112456) (lf 999913478498795600) (lf 127557309112456) (lf 127557309112456)) (node (lf 132507192074449) (lf 8117360104038119899150) (lf 132507192074449) (lf 132507192074449)) (node (lf 136350717116456) (lf 8707755018878469062716) (lf 136350717116456) (lf 136350717116456))))) (node (node (node (node (lf 1335443) (lf 126455514972206) (lf 9445732873716808532038) (lf 1335443)) (node (lf 26941055082509) (lf 9298023806540972556346) (lf 26941055082509) (lf 26941055082509)) (node (lf 7516979281) (lf 1071986465699643500) (lf 7516979281) (lf 7516979281)) (node (lf 1007733) (lf 8707854072781503954958) (lf 1007733) (lf 1007733))) (node (node (lf 1879244818) (lf 136355548954736) (lf 1879244818) (lf 1879244818)) (node (lf 1080961229026328744) (lf 1144052858045317244) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 432397797070389278) (lf 122054918258696) (lf 432397797070389278) (lf 432397797070389278)) (node (lf 68727732019261) (lf 9445732849527552720922) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 121508719730843) (lf 1035944472997576732) (lf 121508719730843) (lf 121508719730843)) (node (lf 138001528610971) (lf 1153019920293822476) (lf 138001528610971) (lf 138001528610971)) (node (lf 61029942616163) (lf 8191075021639542636556) (lf 61029942616163) (lf 61029942616163)) (node (lf 141304359002361) (lf 120957285662756) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 450384154677518370) (lf 7084387488397454164012) (lf 450384154677518370) (lf 450384154677518370)) (node (lf 9371810785588751483038) (lf 16577708126) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 138554573168868) (lf 6493947546356924235790) (lf 138554573168868) (lf 138554573168868)) (node (lf 105563317338136) (lf 120960238452816) (lf 105563317338136) (lf 105563317338136)))) (node (node (node (lf 7305658333200028598407) (lf 13423296570) (lf 8781713142954398154832) (lf 7305658333200028598407)) (node (lf 103915460010125) (lf 1144030866470584384) (lf 103915460010125) (lf 103915460010125)) (node (lf 6376054867) (lf 8707493781512778776584) (lf 6376054867) (lf 6376054867)) (node (lf 1859795) (lf 90170288537626) (lf 1859795) (lf 1859795))) (node (node (lf 270361) (lf 9297933715856727310360) (lf 270361) (lf 270361)) (node (lf 7852171301) (lf 9298276037806919712880) (lf 7852171301) (lf 7852171301)) (node (lf 6510321745) (lf 8781496930589865377800) (lf 6510321745) (lf 6510321745)) (node (lf 141304224719069) (lf 108862389141536) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 88521357615247) (lf 9371954882630858309662) (lf 88521357615247) (lf 88521357615247)) (node (lf 68723570860061) (lf 806234503990509600) (lf 68723570860061) (lf 68723570860061)) (node (lf 57731273498665) (lf 108861046964236) (lf 57731273498665) (lf 57731273498665)) (node (lf 3375401) (lf 8560136017098110894116) (lf 3375401) (lf 3375401))) (node (node (lf 6641602578041397330052) (lf 8855446056262632734764) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 106115557105825) (lf 936847140595564592) (lf 106115557105825) (lf 106115557105825)) (node (lf 17114718439) (lf 8191075022739054264334) (lf 17114718439) (lf 17114718439)) (node (lf 14228357148) (lf 140753058660456) (lf 14228357148) (lf 14228357148)))) (node (node (node (lf 900812294652502148) (lf 139650862661696) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 131403519221903) (lf 131955624050800) (lf 131403519221903) (lf 131403519221903)) (node (lf 8053850136) (lf 6936669400828223897608) (lf 8053850136) (lf 8053850136)) (node (lf 16443547861) (lf 130852219371546) (lf 16443547861) (lf 16443547861))) (node (node (lf 87421711769747) (lf 1135023664531472408) (lf 87421711769747) (lf 87421711769747)) (node (lf 2023609) (lf 846775145363636232) (lf 2023609) (lf 2023609)) (node (lf 123709890896033) (lf 8781650052977196253192) (lf 123709890896033) (lf 123709890896033)) (node (lf 115457138711704186634747966) (lf 8117414157129253093408) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 288248520107065368) (lf 900825489865179176) (lf 288248520107065368) (lf 288248520107065368)) (node (lf 139100906021037) (lf 12013830180) (lf 139100906021037) (lf 139100906021037)) (node (lf 132506789388489) (lf 8560136003903971360780) (lf 132506789388489) (lf 132506789388489)) (node (lf 3440961) (lf 8781641061171104284708) (lf 3440961) (lf 3440961))) (node (node (lf 1384489) (lf 1035937877135769646) (lf 1384489) (lf 1384489)) (node (lf 6845685766) (lf 990900781685899334) (lf 6845685766) (lf 6845685766)) (node (lf 70926084186193) (lf 96766553096206) (lf 70926084186193) (lf 70926084186193)) (node (lf 138549069316126) (lf 8191345257408394657840) (lf 138549069316126) (lf 138549069316126)))) (node (node (node (lf 25289774153734) (lf 131955757547606) (lf 25289774153734) (lf 25289774153734)) (node (lf 62126769446953) (lf 1135039060915486832) (lf 62126769446953) (lf 62126769446953)) (node (lf 68176164134940) (lf 8781370829800298774536) (lf 68176164134940) (lf 68176164134940)) (node (lf 141303956283625) (lf 8560181047596826542106) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 51131384569883) (lf 6862999529118679597084) (lf 51131384569883) (lf 51131384569883)) (node (lf 3825541145) (lf 806241099718197260) (lf 3825541145) (lf 3825541145)) (node (lf 7852630117) (lf 9445372553860781031436) (lf 7852630117) (lf 7852630117)) (node (lf 70927023808609) (lf 8707854082677108604960) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 1008894837821505688) (lf 8486529186987256873000) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 8523358271) (lf 11811577904) (lf 8523358271) (lf 8523358271)) (node (lf 8255299691) (lf 8560280119092047478796) (lf 8255299691) (lf 8255299691)) (node (lf 3449251) (lf 140749300564016) (lf 3449251) (lf 3449251))) (node (node (lf 128104984289445) (lf 9298023803242437673012) (lf 128104984289445) (lf 128104984289445)) (node (lf 1827025) (lf 1112518864292118608) (lf 1827025) (lf 1827025)) (node (lf 132507191877809) (lf 8781442890692871716878) (lf 132507191877809) (lf 132507191877809)) (node (lf 98967589650476) (lf 8781641074365243818044) (lf 98967589650476) (lf 98967589650476))))) (node (node (node (node (lf 11074117765) (lf 102266661453876) (lf 8781713137456840015942) (lf 11074117765)) (node (lf 59926672416781) (lf 1026937275756085306) (lf 59926672416781) (lf 59926672416781)) (node (lf 131956429430984) (lf 1153052358504087662) (lf 131956429430984) (lf 131956429430984)) (node (lf 2023669) (lf 8781650056275731136526) (lf 2023669) (lf 2023669))) (node (node (lf 2080579607) (lf 139654620758136) (lf 2080579607) (lf 2080579607)) (node (lf 1466419) (lf 9298240000213807661152) (lf 1466419) (lf 1466419)) (node (lf 1144037465621446814) (lf 140746616209416) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 68727329366109) (lf 90170691190816) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 121508719730829) (lf 8855473069064303984668) (lf 121508719730829) (lf 121508719730829)) (node (lf 1126003273486450842) (lf 891811142040076302) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 108203214782563847118798886) (lf 90169349013516) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 141304224751841) (lf 130852890460196) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 95119098552483) (lf 8265006130714777223212) (lf 95119098552483) (lf 95119098552483)) (node (lf 70922862567457) (lf 16577790056) (lf 70922862567457) (lf 70922862567457)) (node (lf 138554371768492) (lf 8117261024846317568014) (lf 138554371768492) (lf 138554371768492)) (node (lf 125354526933016) (lf 130855843250256) (lf 125354526933016) (lf 125354526933016)))) (node (node (node (lf 2684428294) (lf 126456320278586) (lf 8781650099156684619868) (lf 2684428294)) (node (lf 846773498580074636) (lf 9298167925027583557696) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1108007568553951430) (lf 5903597689503081414664) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2007157) (lf 8191093043734633545754) (lf 2007157) (lf 2007157))) (node (node (lf 101715631349897) (lf 954862087250018328) (lf 101715631349897) (lf 101715631349897)) (node (lf 846777897163571364) (lf 135800021213210) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 53332555735073) (lf 8117504215927661133832) (lf 53332555735073) (lf 53332555735073)) (node (lf 139104664527069) (lf 127554087092256) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 105014166282383) (lf 8486276985408123666472) (lf 105014166282383) (lf 105014166282383)) (node (lf 35738221912093) (lf 16577200160) (lf 35738221912093) (lf 35738221912093)) (node (lf 66528037642341) (lf 127552744914956) (lf 66528037642341) (lf 66528037642341)) (node (lf 3522861) (lf 8191246171619522560036) (lf 3522861) (lf 3522861))) (node (node (lf 8412526040113556504708) (lf 9150611975841031946284) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 141300197695665) (lf 1112510066051481648) (lf 141300197695665) (lf 141300197695665)) (node (lf 70926084202605) (lf 9445453619753585475598) (lf 70926084202605) (lf 70926084202605)) (node (lf 138548935098396) (lf 8707709976285125509168) (lf 138548935098396) (lf 138548935098396)))) (node (node (node (lf 1155085) (lf 15302459492) (lf 1155085) (lf 1155085)) (node (lf 1071961176731410574) (lf 1035945575461994582) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 6241869851) (lf 8707556831907562078216) (lf 6241869851) (lf 6241869851)) (node (lf 1040503) (lf 8191147086930162090010) (lf 1040503) (lf 1040503))) (node (node (lf 102265051635858) (lf 9371657643955939688476) (lf 102265051635858) (lf 102265051635858)) (node (lf 1564839) (lf 936823497270362120) (lf 1564839) (lf 1564839)) (node (lf 1013431976714698912) (lf 8781713103371979554824) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 141304358887615) (lf 7674737335355692335136) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 432380750814478360) (lf 9371810772940340330536) (lf 432380750814478360) (lf 432380750814478360)) (node (lf 139101174472885) (lf 891802890870874148) (lf 139101174472885) (lf 139101174472885)) (node (lf 128108474212521) (lf 8191246158425383026700) (lf 128108474212521) (lf 128108474212521)) (node (lf 3490139) (lf 9445732855025110859812) (lf 3490139) (lf 3490139))) (node (node (lf 57727649128457) (lf 8486529190285791756334) (lf 57727649128457) (lf 57727649128457)) (node (lf 128107132035271) (lf 1044943973187911750) (lf 128107132035271) (lf 128107132035271)) (node (lf 70926084153393) (lf 120955809267726) (lf 70926084153393) (lf 70926084153393)) (node (lf 98967321215016) (lf 8560289146082511536176) (lf 98967321215016) (lf 98967321215016)))) (node (node (node (lf 11745353871) (lf 125359358771296) (lf 11745353871) (lf 11745353871)) (node (lf 97318524526761) (lf 1117010369560117334) (lf 97318524526761) (lf 97318524526761)) (node (lf 139103053717661) (lf 7305649318299359805448) (lf 139103053717661) (lf 139103053717661)) (node (lf 9445854497302812360888) (lf 8560226083593100328986) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 33537319477261) (lf 900822190524940316) (lf 33537319477261) (lf 33537319477261)) (node (lf 12416622745) (lf 936847138179645452) (lf 12416622745) (lf 12416622745)) (node (lf 128108474425509) (lf 7674539165976971395084) (lf 128108474425509) (lf 128108474425509)) (node (lf 70927023611969) (lf 8707863089876363362336) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 1008911880453062808) (lf 8855473075661373751336) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 8523341871) (lf 12617932860) (lf 8523341871) (lf 8523341871)) (node (lf 62129722662957) (lf 8560289126291302236172) (lf 62129722662957) (lf 62129722662957)) (node (lf 3441021) (lf 122058407919676) (lf 3441021) (lf 3441021))) (node (node (lf 101716705222793) (lf 1135017069340753972) (lf 101716705222793) (lf 101716705222793)) (node (lf 1958087) (lf 999920075568562268) (lf 1958087) (lf 1958087)) (node (lf 141303419347153) (lf 8707709957593427836942) (lf 141303419347153) (lf 141303419347153)) (node (lf 14228488236) (lf 8191291226307494019142) (lf 14228488236) (lf 14228488236)))))) (node (node (node (node (node (lf 286739) (lf 136350985551916) (lf 8560280150977884684358) (lf 286739)) (node (lf 8560118009301034123428) (lf 9150611980239078457396) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1071978771065127054) (lf 1071978769118249054) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 132506789224625) (lf 8707754993589701623822) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10403111059) (lf 139653010145376) (lf 10403111059) (lf 10403111059)) (node (lf 132504104607919) (lf 1080989269122482276) (lf 132504104607919) (lf 132504104607919)) (node (lf 138553297895580) (lf 8781388844198808289288) (lf 138553297895580) (lf 138553297895580)) (node (lf 8389615675) (lf 8560280126788628873242) (lf 8389615675) (lf 8389615675))) (node (node (lf 6241624093) (lf 963880281889751068) (lf 6241624093) (lf 6241624093)) (node (lf 12416524441) (lf 1044912086343639052) (lf 12416524441) (lf 12416524441)) (node (lf 1099008067021611234) (lf 9445426597056309575692) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 70926889525313) (lf 8781713116566119088160) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 1017911383462019235) (lf 9372080988917983051816) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 17114341567) (lf 13959299123) (lf 17114341567) (lf 17114341567)) (node (lf 558507933760831532) (lf 8781695091172493295628) (lf 558507933760831532) (lf 558507933760831532)) (node (lf 3441023) (lf 114362497499206) (lf 3441023) (lf 3441023)))) (node (node (node (lf 4764852231) (lf 125356405981236) (lf 8781641085360360095824) (lf 4764852231)) (node (lf 90673421238059478307602444) (lf 963880284305670208) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 117661972979858) (lf 76974940848136) (lf 117661972979858) (lf 117661972979858)) (node (lf 2056439) (lf 9445804900524521013262) (lf 2056439) (lf 2056439))) (node (node (lf 14429659287) (lf 6346391613663047041048) (lf 14429659287) (lf 14429659287)) (node (lf 1482931) (lf 8855473108646722584676) (lf 1482931) (lf 1482931)) (node (lf 53332690051105) (lf 8707655911099364409352) (lf 53332690051105) (lf 53332690051105)) (node (lf 114852675792889672658288700) (lf 8117306070738196004896) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 18144022454287) (lf 9298275991627431346204) (lf 18144022454287) (lf 18144022454287)) (node (lf 35738222026781) (lf 720660606197432346) (lf 35738222026781) (lf 35738222026781)) (node (lf 9076870068535266394278) (lf 8191093036038052151308) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 141303956119745) (lf 8117360116132747804708) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 95119098552453) (lf 116561655726124) (lf 95119098552453) (lf 95119098552453)) (node (lf 106115691421873) (lf 16577839214) (lf 106115691421873) (lf 106115691421873)) (node (lf 69826572574767) (lf 6051252710184853962766) (lf 69826572574767) (lf 69826572574767)) (node (lf 86871887822876) (lf 130856648556636) (lf 86871887822876) (lf 86871887822876)))) (node (node (node (lf 110511187370117) (lf 13423345728) (lf 9445795936206219739228) (lf 110511187370117)) (node (lf 1433647) (lf 9372026958916594040896) (lf 1433647) (lf 1433647)) (node (lf 8120967255) (lf 7674485120582419595272) (lf 8120967255) (lf 8120967255)) (node (lf 16980582645) (lf 103364428267546) (lf 16980582645) (lf 16980582645))) (node (node (lf 828750302635278472) (lf 1026930676404617240) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 466995) (lf 806221308240166920) (lf 466995) (lf 466995)) (node (lf 123710025212113) (lf 9445669789237164769288) (lf 123710025212113) (lf 123710025212113)) (node (lf 9445872513900345131196) (lf 7674638256163890004000) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 8191075032088930599054) (lf 900818892795314216) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 68723570810909) (lf 936847139521822752) (lf 68723570810909) (lf 68723570810909)) (node (lf 504460889471877160) (lf 7674638245168773726220) (lf 504460889471877160) (lf 504460889471877160)) (node (lf 3359031) (lf 8560226089090658467876) (lf 3359031) (lf 3359031))) (node (node (lf 15503532199) (lf 8412580084404233699374) (lf 15503532199) (lf 15503532199)) (node (lf 9445602264933595545760) (lf 1153019922709741616) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 62129856913457) (lf 7674584203072756809742) (lf 62129856913457) (lf 62129856913457)) (node (lf 13423067166) (lf 8707755012281399296048) (lf 13423067166) (lf 13423067166)))) (node (node (node (lf 94568470126724) (lf 17047289982) (lf 94568470126724) (lf 94568470126724)) (node (lf 62125695688749) (lf 1035953272043389028) (lf 62125695688749) (lf 62125695688749)) (node (lf 1810525) (lf 6936696422425988169736) (lf 1810525) (lf 1810525)) (node (lf 2023655) (lf 7305757414586021543962) (lf 2023655) (lf 2023655))) (node (node (lf 33537319477275) (lf 9150341751067296202780) (lf 33537319477275) (lf 33537319477275)) (node (lf 9076653869361316282518) (lf 1112518859460280328) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 15504023779) (lf 7305550241306580729868) (lf 15504023779) (lf 15504023779)) (node (lf 9408965512754617893054) (lf 8191291205416773091360) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 123705863954585) (lf 1117002670025932840) (lf 123705863954585) (lf 123705863954585)) (node (lf 7084401006900703232156) (lf 999897534573559844) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 8855486620552901755048) (lf 8117504218126684389388) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3359091) (lf 108863462883376) (lf 3359091) (lf 3359091))) (node (node (lf 92919941079177) (lf 7084387492795500675124) (lf 92919941079177) (lf 92919941079177)) (node (lf 114362699792520) (lf 990906273405468723) (lf 114362699792520) (lf 114362699792520)) (node (lf 132507192107217) (lf 140747018862606) (lf 132507192107217) (lf 132507192107217)) (node (lf 125355600674856) (lf 8781713125362212110384) (lf 125355600674856) (lf 125355600674856))))) (node (node (node (node (lf 1335429) (lf 13423198254) (lf 8560289158177139441734) (lf 1335429)) (node (lf 8560118009301034107016) (lf 9372026952319524274228) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 917585) (lf 1112519965414375528) (lf 917585) (lf 917585)) (node (lf 8892402629997261095088) (lf 8560226076996030562318) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1946361875) (lf 138553766936676) (lf 1946361875) (lf 1946361875)) (node (lf 132504104607913) (lf 1135039061720793200) (lf 132504104607913) (lf 132504104607913)) (node (lf 69825498701855) (lf 108860778528776) (lf 69825498701855) (lf 69825498701855)) (node (lf 16980598971) (lf 8560289133987883630618) (lf 16980598971) (lf 16980598971))) (node (node (lf 121506840682651) (lf 1135017067730141212) (lf 121506840682651) (lf 121506840682651)) (node (lf 11585104751533025091634) (lf 1062947927746248716) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 1099008066820260004) (lf 7305631306099873546252) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 70926620958785) (lf 103365099356196) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 55528357437477) (lf 7084360466799689891884) (lf 55528357437477) (lf 55528357437477)) (node (lf 12819226783) (lf 14764703795) (lf 12819226783) (lf 12819226783)) (node (lf 132507057823917) (lf 9445804899425009385484) (lf 132507057823917) (lf 132507057823917)) (node (lf 92369177608216) (lf 129755660517446) (lf 92369177608216) (lf 92369177608216)))) (node (node (node (lf 13355786375) (lf 138550545711156) (lf 8781650092559614853200) (lf 13355786375)) (node (lf 103915728511117) (lf 1008922877649223744) (lf 103915728511117) (lf 103915728511117)) (node (lf 134155184283858) (lf 8117197971152999383048) (lf 134155184283858) (lf 134155184283858)) (node (lf 2056419) (lf 8117288053041151606810) (lf 2056419) (lf 2056419))) (node (node (lf 7895918115861830975622) (lf 8412471985918548705304) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1482805) (lf 9372063007504822370404) (lf 1482805) (lf 1482805)) (node (lf 70925010329681) (lf 8191201120230085984264) (lf 70925010329681) (lf 70925010329681)) (node (lf 139105067180253) (lf 8781388857392947822624) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 34636696870927) (lf 116561655611422) (lf 34636696870927) (lf 34636696870927)) (node (lf 68723570860085) (lf 1112511164086730778) (lf 68723570860085) (lf 68723570860085)) (node (lf 1908841) (lf 9445471633052583362572) (lf 1908841) (lf 1908841)) (node (lf 9482761497348356702400) (lf 7305757420083579682852) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 99517413499013) (lf 1035937877001551916) (lf 99517413499013) (lf 99517413499013)) (node (lf 141300197744817) (lf 846775148047990832) (lf 141300197744817) (lf 141300197744817)) (node (lf 567515133149790254) (lf 7305631307199385174030) (lf 567515133149790254) (lf 567515133149790254)) (node (lf 98966515908636) (lf 130856782774366) (lf 98966515908636) (lf 98966515908636)))) (node (node (node (lf 900812293645844612) (lf 131954281152576) (lf 9445795937305731367006) (lf 900812293645844612)) (node (lf 131403519221927) (lf 123159531028576) (lf 131403519221927) (lf 131403519221927)) (node (lf 8053850198) (lf 6051225685288554807304) (lf 8053850198) (lf 8053850198)) (node (lf 16980549861) (lf 122056126218266) (lf 16980549861) (lf 16980549861))) (node (node (lf 3320549056651515281418) (lf 1026937273474383896) (lf 3320549056651515281418) (lf 3320549056651515281418)) (node (lf 1564857) (lf 9127223304) (lf 1564857) (lf 1564857)) (node (lf 123710025113761) (lf 8781641045777941495816) (lf 123710025113761) (lf 123710025113761)) (node (lf 9445872510601273245884) (lf 8707655924293503942688) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 8191210140077751713934) (lf 954865386858692648) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115557187757) (lf 1071944679626792992) (lf 106115557187757) (lf 106115557187757)) (node (lf 136905372803303) (lf 8781442889593360089100) (lf 136905372803303) (lf 136905372803303)) (node (lf 3522875) (lf 8191345250811324891172) (lf 3522875) (lf 3522875))) (node (node (lf 15503581351) (lf 116561655742510) (lf 15503581351) (lf 15503581351)) (node (lf 1630279) (lf 1071960077420576828) (lf 1630279) (lf 1630279)) (node (lf 70926084186217) (lf 8707601871202370748430) (lf 70926084186217) (lf 70926084186217)) (node (lf 125354929586206) (lf 8560226095687728234544) (lf 125354929586206) (lf 125354929586206)))) (node (node (node (lf 94568470126724) (lf 16644735096) (lf 94568470126724) (lf 94568470126724)) (node (lf 35737416605737) (lf 1080990367828803686) (lf 35737416605737) (lf 35737416605737)) (node (lf 52782799994908) (lf 8191075019440519381000) (lf 52782799994908) (lf 52782799994908)) (node (lf 8658034793) (lf 7674737332057157451802) (lf 8658034793) (lf 8658034793))) (node (node (lf 6241361947) (lf 900815593455075356) (lf 6241361947) (lf 6241361947)) (node (lf 8120639541) (lf 806234502648332300) (lf 8120639541) (lf 8120639541)) (node (lf 7315726437) (lf 8559928838321111941132) (lf 7315726437) (lf 7315726437)) (node (lf 70927023841377) (lf 9445669802431304302624) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 123708011454621) (lf 1117009267095699496) (lf 123708011454621) (lf 123708011454621)) (node (lf 9298010295745849426076) (lf 1071955128611618852) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 7449976939) (lf 8781587004781436207116) (lf 7449976939) (lf 7449976939)) (node (lf 3539315) (lf 127555160834096) (lf 3539315) (lf 3539315))) (node (node (lf 128104447402121) (lf 9297996781644673400884) (lf 128104447402121) (lf 128104447402121)) (node (lf 876635) (lf 1044949474772582480) (lf 876635) (lf 876635)) (node (lf 132507192074417) (lf 8191147080333092323342) (lf 132507192074417) (lf 132507192074417)) (node (lf 138549740404776) (lf 8781541995173441486908) (lf 138549740404776) (lf 138549740404776))))) (node (node (node (node (lf 89070240841860) (lf 131953073193006) (lf 8707908146763358076998) (lf 89070240841860)) (node (lf 59926672416805) (lf 1035937877941076026) (lf 59926672416805) (lf 59926672416805)) (node (lf 15101206729) (lf 1112519965682810988) (lf 15101206729) (lf 15101206729)) (node (lf 958515) (lf 8781641049076476379150) (lf 958515) (lf 958515))) (node (node (lf 3489857554) (lf 138554572243056) (lf 3489857554) (lf 3489857554)) (node (lf 1080969475564880044) (lf 9150612004428334268512) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 567506335982895134) (lf 127552476479496) (lf 567506335982895134) (lf 567506335982895134)) (node (lf 70926889492573) (lf 8781713113267584204826) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 103914654638221) (lf 1080980469271363612) (lf 103914654638221) (lf 103914654638221)) (node (lf 855787295844221082) (lf 9529876494) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 61029942616135) (lf 8560009903114404757516) (lf 61029942616135) (lf 61029942616135)) (node (lf 141304359002305) (lf 122056797306916) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 450388552724029474) (lf 900822191598682156) (lf 450388552724029474) (lf 450388552724029474)) (node (lf 1581121) (lf 15570108467) (lf 1581121) (lf 1581121)) (node (lf 1135039063399366828) (lf 6936669404126758780942) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 13423018008) (lf 122059750096976) (lf 13423018008) (lf 13423018008)))) (node (node (node (lf 1122313) (lf 14228602938) (lf 9445795929609149972560) (lf 1122313)) (node (lf 130304812884133) (lf 8412724209487914467392) (lf 130304812884133) (lf 130304812884133)) (node (lf 5839151175) (lf 8781280757807751200776) (lf 5839151175) (lf 5839151175)) (node (lf 1859763) (lf 6493992588950267789338) (lf 1859763) (lf 1859763))) (node (node (lf 204809) (lf 9371720692151699734552) (lf 204809) (lf 204809)) (node (lf 93091568025198314593337380) (lf 9372063014101892137072) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8657838173) (lf 8117459179931387346952) (lf 8657838173) (lf 8657838173)) (node (lf 141304224653533) (lf 114359947362336) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 105014166282395) (lf 9372026940224896368670) (lf 105014166282395) (lf 105014166282395)) (node (lf 35738221977645) (lf 1112479278651703328) (lf 35738221977645) (lf 35738221977645)) (node (lf 66528037642343) (lf 114358605185036) (lf 66528037642343) (lf 66528037642343)) (node (lf 3408169) (lf 8707709969688055742500) (lf 3408169) (lf 3408169))) (node (node (lf 8412526040113757855906) (lf 9150593961442522431532) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 141300197728433) (lf 990888681219186736) (lf 141300197728433) (lf 141300197728433)) (node (lf 1144046262788341934) (lf 8560009904213916385294) (lf 1144046262788341934) (lf 1144046262788341934)) (node (lf 123155772080156) (lf 130857722298476) (lf 123155772080156) (lf 123155772080156)))) (node (node (node (lf 106507) (lf 1736904) (lf 106507) (lf 106507)) (node (lf 855780697969049742) (lf 136353670561912) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 6376104027) (lf 7674539163777948139528) (lf 6376104027) (lf 6376104027)) (node (lf 16443547829) (lf 7305703371390492999706) (lf 16443547829) (lf 16443547829))) (node (node (lf 837756402579759250) (lf 1144030863786229784) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1564851) (lf 891811141637423112) (lf 1564851) (lf 1564851)) (node (lf 141302345474209) (lf 9445732839631948070920) (lf 141302345474209) (lf 141302345474209)) (node (lf 115457138711704186634616894) (lf 8560136014899087638560) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 432363708182921240) (lf 8265006128515753967656) (lf 432363708182921240) (lf 432363708182921240)) (node (lf 139100906021021) (lf 16577232932) (lf 139100906021021) (lf 139100906021021)) (node (lf 132506789388457) (lf 8781496932788888633356) (lf 132506789388457) (lf 132506789388457)) (node (lf 3522881) (lf 9445723847825856102436) (lf 3522881) (lf 3522881))) (node (node (lf 26940786647049) (lf 1117002670428586030) (lf 26940786647049) (lf 26940786647049)) (node (lf 127008023060679) (lf 1112510067527876678) (lf 127008023060679) (lf 127008023060679)) (node (lf 70926084186161) (lf 103363622961166) (lf 70926084186161) (lf 70926084186161)) (node (lf 139648580960286) (lf 8560280138883256778800) (lf 139648580960286) (lf 139648580960286)))) (node (node (node (lf 25290780827658) (lf 136353804124246) (lf 25290780827658) (lf 25290780827658)) (node (lf 504430099387744296) (lf 1008923978503028822) (lf 504430099387744296) (lf 504430099387744296)) (node (lf 139103322218709) (lf 90169080578056) (lf 139103322218709) (lf 139103322218709)) (node (lf 136905641238713) (lf 8707755000186771390490) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 2214830093) (lf 7084360458003596869660) (lf 2214830093) (lf 2214830093)) (node (lf 8120639529) (lf 846775145632071692) (lf 8120639529) (lf 8120639529)) (node (lf 7315693605) (lf 84671790792716) (lf 7315693605) (lf 7315693605)) (node (lf 70927023808577) (lf 8781641058972081029152) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 8265006124671624773784) (lf 8855464068462118993960) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 4228341791) (lf 12013928496) (lf 4228341791) (lf 4228341791)) (node (lf 1941613) (lf 8707854071681992327180) (lf 1941613) (lf 1941613)) (node (lf 3375485) (lf 108864268189756) (lf 3375485) (lf 3375485))) (node (node (lf 101716168319113) (lf 9371810779537410097204) (lf 101716168319113) (lf 101716168319113)) (node (lf 1958097) (lf 1071971072536854608) (lf 1958097) (lf 1958097)) (node (lf 141303419347177) (lf 7305757407988951777294) (lf 141303419347177) (lf 141303419347177)) (node (lf 102266124582956) (lf 8560289152679581302844) (lf 102266124582956) (lf 102266124582956))))) (node (node (node (node (lf 90169349832837) (lf 105565196386356) (lf 9445804931310846591046) (lf 90169349832837)) (node (lf 33538124849165) (lf 1117009268303659066) (lf 33538124849165) (lf 33538124849165)) (node (lf 6107619411) (lf 5239505895649074839560) (lf 6107619411) (lf 6107619411)) (node (lf 2056437) (lf 8707908115977032499214) (lf 2056437) (lf 2056437))) (node (node (lf 5838675991) (lf 139654889193596) (lf 5838675991) (lf 5838675991)) (node (lf 434227) (lf 9372026976508780085344) (lf 434227) (lf 434227)) (node (lf 1843297) (lf 7674638242969750470664) (lf 1843297) (lf 1843297)) (node (lf 68727329366077) (lf 6493992592248802672672) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 990895282853224602) (lf 9150620974244193681436) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1126004372998078618) (lf 1062947927880466446) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 131407277777123) (lf 6936714439023520940044) (lf 131407277777123) (lf 131407277777123)) (node (lf 141304224751809) (lf 140748495257636) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 125905424130211) (lf 8412580083304722071596) (lf 125905424130211) (lf 125905424130211)) (node (lf 70922862469153) (lf 15839158380) (lf 70922862469153) (lf 70922862469153)) (node (lf 1957999) (lf 8191048001141289992206) (lf 1957999) (lf 1957999)) (node (lf 131951596797976) (lf 140751448047696) (lf 131951596797976) (lf 131951596797976)))) (node (node (node (lf 21991843241990) (lf 131953878499386) (lf 9445732885811436437596) (lf 21991843241990)) (node (lf 1062952877965025444) (lf 9371954901322555981888) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1108007568553951382) (lf 6051171642093026263048) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8389599349) (lf 8707601877799440515098) (lf 8389599349) (lf 8389599349))) (node (node (lf 828750302635278472) (lf 954868684319883288) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 9002857885867424759972) (lf 135800423866400) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 70925010313249) (lf 8191291192222633558024) (lf 70925010313249) (lf 70925010313249)) (node (lf 139104664527037) (lf 129753110380576) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 122606352326799) (lf 6641611585233067819048) (lf 122606352326799) (lf 122606352326799)) (node (lf 68723839311917) (lf 891800691847618592) (lf 68723839311917) (lf 68723839311917)) (node (lf 62129454227497) (lf 129751768203276) (lf 62129454227497) (lf 62129454227497)) (node (lf 3522863) (lf 8560181053094384680996) (lf 3522863) (lf 3522863))) (node (node (lf 8412526040113757855876) (lf 9371972904725949218860) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 141300197695649) (lf 1112511165563125808) (lf 141300197695649) (lf 141300197695649)) (node (lf 62129856946257) (lf 90169483231246) (lf 62129856946257) (lf 62129856946257)) (node (lf 139648446742556) (lf 7674737344151785357360) (lf 139648446742556) (lf 139648446742556)))) (node (node (node (lf 1879154698) (lf 15436677222) (lf 1879154698) (lf 1879154698)) (node (lf 8781505959783715618958) (lf 1117010368754810966) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6376087635) (lf 8781343808202534502408) (lf 6376087635) (lf 6376087635)) (node (lf 974951) (lf 8560081968405024210970) (lf 974951) (lf 974951))) (node (node (lf 102265185853586) (lf 6420223628153316507676) (lf 102265185853586) (lf 102265185853586)) (node (lf 1564823) (lf 999897532694511624) (lf 1564823) (lf 1564823)) (node (lf 1153045214564941984) (lf 9445795890026731372552) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 9445881521099734106334) (lf 8560181050895361425440) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 88521357631641) (lf 116561655693352) (lf 88521357631641) (lf 88521357631641)) (node (lf 106115557073053) (lf 891811143516471332) (lf 106115557073053) (lf 106115557073053)) (node (lf 136905372803273) (lf 8560181039900245147660) (lf 136905372803273) (lf 136905372803273)) (node (lf 3514795) (lf 8781695104366632828964) (lf 3514795) (lf 3514795))) (node (node (lf 89464347826477860678582308) (lf 9150611976940543574062) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 114912455614601) (lf 1112516664597741638) (lf 114912455614601) (lf 114912455614601)) (node (lf 62129454063665) (lf 122055320911886) (lf 62129454063665) (lf 62129454063665)) (node (lf 102265856147496) (lf 8707863098672456384560) (lf 102265856147496) (lf 102265856147496)))) (node (node (node (lf 95668115988614) (lf 126458870415456) (lf 95668115988614) (lf 95668115988614)) (node (lf 106114751783085) (lf 1135024768069632086) (lf 106114751783085) (lf 106114751783085)) (node (lf 138553499295956) (lf 7674584199774221926408) (lf 138553499295956) (lf 138553499295956)) (node (lf 1153058410315284664) (lf 8707800036183045177370) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 51129505521677) (lf 900825489059872796) (lf 51129505521677) (lf 51129505521677)) (node (lf 16711622837) (lf 1112503466565697548) (lf 16711622837) (lf 16711622837)) (node (lf 130307497681061) (lf 8117261023746805940236) (lf 130307497681061) (lf 130307497681061)) (node (lf 70926889590897) (lf 8781650066171335786528) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 2617548835) (lf 9150620980841263448104) (lf 2617548835) (lf 2617548835)) (node (lf 8523341855) (lf 12617441340) (lf 8523341855) (lf 8523341855)) (node (lf 68727060930605) (lf 8707863078881247084556) (lf 68727060930605) (lf 68727060930605)) (node (lf 3539325) (lf 127555966140476) (lf 3539325) (lf 3539325))) (node (node (lf 128105521225897) (lf 1008922876843917364) (lf 128105521225897) (lf 128105521225897)) (node (lf 1630351) (lf 1112516666074136668) (lf 1630351) (lf 1630351)) (node (lf 141303419347121) (lf 8781496933888400261134) (lf 141303419347121) (lf 141303419347121)) (node (lf 117659287601196) (lf 8560226107782356140102) (lf 117659287601196) (lf 117659287601196)))))) (node (node (node (node (node (lf 18692905713670) (lf 138550008840236) (lf 8707854103567829532742) (lf 18692905713670)) (node (lf 8560081976655523119240) (lf 9298185932829023305780) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1712209) (lf 1153043562411065438) (lf 1712209) (lf 1712209)) (node (lf 141303419117745) (lf 8781541969884674048014) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 14161207443) (lf 126459138850916) (lf 14161207443) (lf 14161207443)) (node (lf 106114751766697) (lf 1117018066141511780) (lf 106114751766697) (lf 106114751766697)) (node (lf 1826911) (lf 9445471630853560107016) (lf 1826911) (lf 1826911)) (node (lf 8523833435) (lf 8707854079378573721626) (lf 8523833435) (lf 8523833435))) (node (node (lf 51131384569869) (lf 1008916278163537948) (lf 51131384569869) (lf 51131384569869)) (node (lf 16711622825) (lf 1044933529236733964) (lf 16711622825) (lf 16711622825)) (node (lf 9003074085041039229092) (lf 87970325725196) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 70926889394241) (lf 9445795903220870905888) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 1351717) (lf 900815594528817196) (lf 1351717) (lf 1351717)) (node (lf 12819325103) (lf 13960110160) (lf 12819325103) (lf 12819325103)) (node (lf 558506284292014124) (lf 9445777877827245113356) (lf 558506284292014124) (lf 558506284292014124)) (node (lf 3539327) (lf 120959567364166) (lf 3539327) (lf 3539327)))) (node (node (node (lf 9597689991) (lf 126455917625396) (lf 9445723872015111913552) (lf 9597689991)) (node (lf 103915728511141) (lf 1008916280579457088) (lf 103915728511141) (lf 103915728511141)) (node (lf 134155184283858) (lf 6936606350433440595976) (lf 134155184283858) (lf 134155184283858)) (node (lf 2023651) (lf 6051252716781923729434) (lf 2023651) (lf 2023651))) (node (node (lf 10671546515) (lf 6420223625954293252120) (lf 10671546515) (lf 10671546515)) (node (lf 1532083) (lf 9150621013826612281444) (lf 1532083) (lf 1532083)) (node (lf 6510338129) (lf 8781442887394336833544) (lf 6510338129) (lf 6510338129)) (node (lf 114852675792889672121417788) (lf 8191093047033168429088) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 52229017165851) (lf 954855490582806558) (lf 52229017165851) (lf 52229017165851)) (node (lf 68723839311931) (lf 806234503587856410) (lf 68723839311931) (lf 68723839311931)) (node (lf 9076843046387410583718) (lf 8560027917512914272268) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 9482770506747171700928) (lf 8191147092427720228900) (lf 9482770506747171700928) (lf 9482770506747171700928))) (node (node (lf 125905692598437) (lf 963880282963492908) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115691421857) (lf 17180917811) (lf 106115691421857) (lf 106115691421857)) (node (lf 69826438291503) (lf 87970459942926) (lf 69826438291503) (lf 69826438291503)) (node (lf 92369446043676) (lf 140752253354076) (lf 92369446043676) (lf 92369446043676)))) (node (node (node (lf 110512261243017) (lf 14228652096) (lf 9445804943405474496604) (lf 110512261243017)) (node (lf 61026184060943) (lf 9298276011418640646208) (lf 61026184060943) (lf 61026184060943)) (node (lf 6510272537) (lf 8117206978352254140424) (lf 6510272537) (lf 6510272537)) (node (lf 16712114405) (lf 108861986488346) (lf 16712114405) (lf 16712114405))) (node (node (lf 101165808427144) (lf 1117002668952191000) (lf 101165808427144) (lf 101165808427144)) (node (lf 417831) (lf 806222407751811080) (lf 417831) (lf 417831)) (node (lf 141302345490653) (lf 8191345235418162102280) (lf 141302345490653) (lf 141302345490653)) (node (lf 9445872513900345000124) (lf 8117360113933724549152) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 8191210140627843104918) (lf 8412526037910170271784) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 68723570745373) (lf 990879885126164512) (lf 68723570745373) (lf 68723570745373)) (node (lf 540493534982864936) (lf 8117360102938608271372) (lf 540493534982864936) (lf 540493534982864936)) (node (lf 3522871) (lf 8707800041680603316260) (lf 3522871) (lf 3522871))) (node (node (lf 11745419427) (lf 8855301942174068244526) (lf 11745419427) (lf 11745419427)) (node (lf 9445602264933595480224) (lf 891816092325429308) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 70926084202577) (lf 8117306060842591354894) (lf 70926084202577) (lf 70926084202577)) (node (lf 14228373534) (lf 8781541988576371720240) (lf 14228373534) (lf 14228373534)))) (node (node (node (lf 10470137988) (lf 15034122336) (lf 10470137988) (lf 10470137988)) (node (lf 35737416622121) (lf 1080989268317175908) (lf 35737416622121) (lf 35737416622121)) (node (lf 53332555816989) (lf 7305631303900850290696) (lf 53332555816989) (lf 53332555816989)) (node (lf 2023639) (lf 8117414153830718210074) (lf 2023639) (lf 2023639))) (node (node (lf 51129505521691) (lf 6641602571436743295004) (lf 51129505521691) (lf 51129505521691)) (node (lf 1515577) (lf 1071955126732570632) (lf 1515577) (lf 1515577)) (node (lf 15504007331) (lf 7674485122781442850828) (lf 15504007331) (lf 15504007331)) (node (lf 2105473) (lf 8560226086891635212320) (lf 2105473) (lf 2105473))) (node (node (lf 123708011454623) (lf 963886879764824104) (lf 123708011454623) (lf 123708011454623)) (node (lf 9298023808194401697964) (lf 1044925280483172388) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 9150634525732254580904) (lf 8191291194421656813580) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3391859) (lf 114361021104176) (lf 3391859) (lf 3391859))) (node (node (lf 128104447402149) (lf 900822192135553076) (lf 128104447402149) (lf 128104447402149)) (node (lf 1044949476249747592) (lf 990906279244038224) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 132507192107185) (lf 7305703364793423233038) (lf 132507192107185) (lf 132507192107185)) (node (lf 126455112319016) (lf 8117459208518689669180) (lf 126455112319016) (lf 126455112319016))))) (node (node (node (node (lf 1204359) (lf 14228504622) (lf 8707863110767084290118) (lf 1204359)) (node (lf 1417261) (lf 8265006138411358617658) (lf 1417261) (lf 1417261)) (node (lf 7516979281) (lf 1153049059969204328) (lf 7516979281) (lf 7516979281)) (node (lf 9445818464106941382832) (lf 8707800029585975410702) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 3557007385) (lf 131956831289446) (lf 3557007385) (lf 3557007385)) (node (lf 864788446912544936) (lf 1144046260975550576) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 69825364418591) (lf 114358336749576) (lf 69825364418591) (lf 69825364418591)) (node (lf 17114816699) (lf 8707863086577828479002) (lf 17114816699) (lf 17114816699))) (node (node (lf 103914386186381) (lf 1144024266984898588) (lf 103914386186381) (lf 103914386186381)) (node (lf 94905178124558541550665754) (lf 1071955127001006092) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1099008067021611172) (lf 7674566187574735667212) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 70926084087873) (lf 108862657576996) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 55528894308389) (lf 900818893063749676) (lf 55528894308389) (lf 55528894308389)) (node (lf 17114325167) (lf 14765416540) (lf 17114325167) (lf 17114325167)) (node (lf 139104396091565) (lf 6051225688587089690638) (lf 139104396091565) (lf 139104396091565)) (node (lf 94568200896536) (lf 130855172161606) (lf 94568200896536) (lf 94568200896536)))) (node (node (node (lf 10134610055) (lf 139650057355316) (lf 9445732879214366670928) (lf 10134610055)) (node (lf 130304812916909) (lf 1080980471687282752) (lf 130304812916909) (lf 130304812916909)) (node (lf 16376365269) (lf 8190984947447971807240) (lf 16376365269) (lf 16376365269)) (node (lf 2056403) (lf 8560009910810986151962) (lf 2056403) (lf 2056403))) (node (node (lf 1253401) (lf 954857689203441688) (lf 1253401) (lf 1253401)) (node (lf 3825639461) (lf 9372081021903331885156) (lf 3825639461) (lf 3825639461)) (node (lf 53332689952801) (lf 8560136001704948105224) (lf 53332689952801) (lf 53332689952801)) (node (lf 139105067180221) (lf 96767761055776) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 52228882915343) (lf 1080973872335814686) (lf 52228882915343) (lf 52228882915343)) (node (lf 33539064438813) (lf 1112518860668239898) (lf 33539064438813) (lf 33539064438813)) (node (lf 62129454243941) (lf 96766418878476) (lf 62129454243941) (lf 62129454243941)) (node (lf 3547567) (lf 8117414159328276348964) (lf 3547567) (lf 3547567))) (node (node (lf 125906229502117) (lf 1080973873275338796) (lf 125906229502117) (lf 125906229502117)) (node (lf 141300197744801) (lf 891811144321777712) (lf 141300197744801) (lf 141300197744801)) (node (lf 16175194343) (lf 7674566188674247294990) (lf 16175194343) (lf 16175194343)) (node (lf 105563585773596) (lf 129757942218856) (lf 105563585773596) (lf 105563585773596)))) (node (node (node (lf 7379454317793297612932) (lf 136352327729216) (lf 8781713156148537688168) (lf 7379454317793297612932)) (node (lf 105015240155279) (lf 125358554284132) (lf 105015240155279) (lf 105015240155279)) (node (lf 6443155480) (lf 84671522357256) (lf 6443155480) (lf 6443155480)) (node (lf 16980549845) (lf 127553684439066) (lf 16980549845) (lf 16980549845))) (node (node (lf 3320675157441081655306) (lf 1080980469002928152) (lf 3320675157441081655306) (lf 3320675157441081655306)) (node (lf 1515687) (lf 12013600776) (lf 1515687) (lf 1515687)) (node (lf 141302345490593) (lf 9445723832432693313544) (lf 141302345490593) (lf 141302345490593)) (node (lf 2089087) (lf 8781442900588476366880) (lf 2089087) (lf 2089087))) (node (node (lf 1318945) (lf 8412553059507934543912) (lf 1318945) (lf 1318945)) (node (lf 139101174472891) (lf 1153019921635999776) (lf 139101174472891) (lf 139101174472891)) (node (lf 132506789404873) (lf 7305757406889440149516) (lf 132506789404873) (lf 132506789404873)) (node (lf 3375425) (lf 8560280132286187012132) (lf 3375425) (lf 3375425))) (node (node (lf 15503515783) (lf 1008916279371497518) (lf 15503515783) (lf 15503515783)) (node (lf 6845808711) (lf 936857586157355078) (lf 6845808711) (lf 6845808711)) (node (lf 62129722695761) (lf 8781388847497343172622) (lf 62129722695761) (lf 62129722695761)) (node (lf 131951999451166) (lf 8707800048277673082928) (lf 131951999451166) (lf 131951999451166)))) (node (node (node (lf 1171471) (lf 16913170556) (lf 1171471) (lf 1171471)) (node (lf 62125695672361) (lf 1117019164847833190) (lf 62125695672361) (lf 62125695672361)) (node (lf 558499136593936412) (lf 8560009900915381501960) (lf 558499136593936412) (lf 558499136593936412)) (node (lf 8121032761) (lf 8117459189826991996954) (lf 8121032761) (lf 8121032761))) (node (node (lf 33537051025421) (lf 954858788983521308) (lf 33537051025421) (lf 33537051025421)) (node (lf 4362543145) (lf 12013633548) (lf 4362543145) (lf 4362543145)) (node (lf 59930430971941) (lf 8707502790911056789516) (lf 59930430971941) (lf 59930430971941)) (node (lf 70927023841345) (lf 8191345248612301635616) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 123708011454617) (lf 8412724196293774934056) (lf 123708011454617) (lf 123708011454617)) (node (lf 9298023808193998979228) (lf 1112519960850972708) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 7315742819) (lf 9445669791436188024844) (lf 7315742819) (lf 7315742819)) (node (lf 3408249) (lf 129754184122416) (lf 3408249) (lf 3408249))) (node (node (lf 101716705222821) (lf 8265006135112823734324) (lf 101716705222821) (lf 101716705222821)) (node (lf 7114276874) (lf 1112516665268830288) (lf 7114276874) (lf 7114276874)) (node (lf 141303419363537) (lf 8560081961807954444302) (lf 141303419363537) (lf 141303419363537)) (node (lf 139649252048936) (lf 8560280145480326545468) (lf 139649252048936) (lf 139649252048936))))) (node (node (node (node (lf 9463472261) (lf 136351119769646) (lf 8781695123058330501190) (lf 9463472261)) (node (lf 33538393350157) (lf 1080973874214862906) (lf 33538393350157) (lf 33538393350157)) (node (lf 16174948553) (lf 1153051258992459884) (lf 16174948553) (lf 16174948553)) (node (lf 811059) (lf 8560289127390813863950) (lf 811059) (lf 811059))) (node (node (lf 3489890322) (lf 139654083887216) (lf 3489890322) (lf 3489890322)) (node (lf 1080969475564880040) (lf 9298185957018279116896) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 17114603743) (lf 129751499767816) (lf 17114603743) (lf 17114603743)) (node (lf 70926889492541) (lf 9445795899922336022554) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 121506840682637) (lf 1117009266290393116) (lf 121506840682637) (lf 121506840682637)) (node (lf 1126004373065261234) (lf 12013649934) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 61029808365639) (lf 8707583855704349605900) (lf 61029808365639) (lf 61029808365639)) (node (lf 141304358904001) (lf 127554355527716) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 450388552992464930) (lf 9297996777246626889772) (lf 450388552992464930) (lf 450388552992464930)) (node (lf 35738221944865) (lf 15570722920) (lf 35738221944865) (lf 35738221944865)) (node (lf 131957302001836) (lf 7305604285601620901902) (lf 131957302001836) (lf 131957302001836)) (node (lf 14228324376) (lf 127557308317776) (lf 14228324376) (lf 14228324376)))) (node (node (node (lf 21991843241990) (lf 123157785346106) (lf 8560289170271767347292) (lf 21991843241990)) (node (lf 130303739076749) (lf 8855446067257749012544) (lf 130303739076749) (lf 130303739076749)) (node (lf 6376054855) (lf 9445363544462503018504) (lf 6376054855) (lf 6376054855)) (node (lf 1728691) (lf 7674584209669826576410) (lf 1728691) (lf 1728691))) (node (node (lf 2214797321) (lf 7084333434206809341976) (lf 2214797321) (lf 2214797321)) (node (lf 103916265447589) (lf 9372081028500401651824) (lf 103916265447589) (lf 103916265447589)) (node (lf 6510321697) (lf 8191246156226359771144) (lf 6510321697) (lf 6510321697)) (node (lf 141304224653501) (lf 120957017227296) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 122606352326811) (lf 900814494748737576) (lf 122606352326811) (lf 122606352326811)) (node (lf 35738221977629) (lf 10737836064) (lf 35738221977629) (lf 35738221977629)) (node (lf 62129454243881) (lf 120955675049996) (lf 62129454243881) (lf 62129454243881)) (node (lf 3424553) (lf 7674737337554715590692) (lf 3424553) (lf 3424553))) (node (node (lf 8412490009117514285188) (lf 9371954890327439704108) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 141300197728417) (lf 990890336124108848) (lf 141300197728417) (lf 141300197728417)) (node (lf 1974385) (lf 8707583856803861233678) (lf 1974385) (lf 1974385)) (node (lf 131951865233436) (lf 140753327095916) (lf 131951865233436) (lf 131951865233436)))) (node (node (node (lf 122891) (lf 14362935382) (lf 122891) (lf 122891)) (node (lf 1071961176731410598) (lf 139652205445246) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 6241869907) (lf 8117261021547782684680) (lf 6241869907) (lf 6241869907)) (node (lf 16443416757) (lf 7674638252865355120666) (lf 16443416757) (lf 16443416757))) (node (node (lf 86871888846994) (lf 8855464059666025971736) (lf 86871888846994) (lf 86871888846994)) (node (lf 1466535) (lf 936823494652878856) (lf 1466535) (lf 1466535)) (node (lf 141302345375905) (lf 8707908112678497615880) (lf 141302345375905) (lf 141302345375905)) (node (lf 115457138711701987074490430) (lf 8707709967489032486944) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 3542063110672340975640) (lf 8412580081105698816040) (lf 3542063110672340975640) (lf 3542063110672340975640)) (node (lf 106115557138605) (lf 806241101328810020) (lf 106115557138605) (lf 106115557138605)) (node (lf 136904835899593) (lf 7674737324360576057356) (lf 136904835899593) (lf 136904835899593)) (node (lf 3547567) (lf 8707863092075386617892) (lf 3547567) (lf 3547567))) (node (node (lf 57727649128485) (lf 1008922876441264174) (lf 57727649128485) (lf 57727649128485)) (node (lf 15503909063) (lf 999907980940656710) (lf 15503909063) (lf 15503909063)) (node (lf 62129722499121) (lf 108861181181966) (lf 62129722499121) (lf 62129722499121)) (node (lf 94569274638376) (lf 8707854091473201627184) (lf 94569274638376) (lf 94569274638376)))) (node (node (node (lf 207182076540174342) (lf 138552827412566) (lf 207182076540174342) (lf 207182076540174342)) (node (lf 504438345926295596) (lf 1026938377012543574) (lf 504438345926295596) (lf 504438345926295596)) (node (lf 123709890928797) (lf 6493992579054663139336) (lf 123709890928797) (lf 123709890928797)) (node (lf 141303956185273) (lf 8117504225823265783834) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 4093911069) (lf 900818891990007836) (lf 4093911069) (lf 4093911069)) (node (lf 12953526453) (lf 891811141905858572) (lf 12953526453) (lf 12953526453)) (node (lf 107598678076773038304280612) (lf 6936669403027247153164) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 70927023743073) (lf 9445723845626832846880) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 1008911880453079196) (lf 9150611973642008690728) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 8523341883) (lf 16577331248) (lf 8523341883) (lf 8523341883)) (node (lf 68726792478765) (lf 8781641047976964751372) (lf 68726792478765) (lf 68726792478765)) (node (lf 3391869) (lf 114361826410556) (lf 3391869) (lf 3391869))) (node (node (lf 128105521160357) (lf 116561655791668) (lf 128105521160357) (lf 128105521160357)) (node (lf 1712271) (lf 1153035865829670992) (lf 1712271) (lf 1712271)) (node (lf 132507057856721) (lf 8117414147233648443406) (lf 132507057856721) (lf 132507057856721)) (node (lf 105564659515436) (lf 8781713131959281877052) (lf 105564659515436) (lf 105564659515436))))) (node (node (node (node (lf 1105927) (lf 13423247412) (lf 8191345275000580702288) (lf 1105927)) (node (lf 59927477723173) (lf 9298167921729048674362) (lf 59927477723173) (lf 59927477723173)) (node (lf 14430150867) (lf 5682227753418909384712) (lf 14430150867) (lf 14430150867)) (node (lf 2007267) (lf 8781695092272004923406) (lf 2007267) (lf 2007267))) (node (node (lf 10268893331) (lf 6420169582758764707864) (lf 10268893331) (lf 10268893331)) (node (lf 483379) (lf 9298276029010826690656) (lf 483379) (lf 483379)) (node (lf 6510338141) (lf 8117360100739585015816) (lf 6510338141) (lf 6510338141)) (node (lf 68726792364093) (lf 6936714450018637217824) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 990895282651873420) (lf 9150666010240467468316) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1548349) (lf 1112518859862933518) (lf 1548349) (lf 1548349)) (node (lf 128108608643271) (lf 7305649320498383061004) (lf 128108608643271) (lf 128108608643271)) (node (lf 141304224686273) (lf 6936768495413189017636) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 99517413499043) (lf 8855301941074556616748) (lf 99517413499043) (lf 99517413499043)) (node (lf 96718788228421268288241712) (lf 16577822828) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 62129856929895) (lf 8559982882616152113166) (lf 62129856929895) (lf 62129856929895)) (node (lf 136349643374616) (lf 122060555403356) (lf 136349643374616) (lf 136349643374616)))) (node (node (node (lf 2684551177) (lf 136351925076026) (lf 8707908158857985982556) (lf 2684551177)) (node (lf 1062946280693858444) (lf 9298185939426093072448) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1108003719927611542) (lf 78074452492296) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8121131061) (lf 8781388854094412939290) (lf 8121131061) (lf 8121131061))) (node (node (lf 87971199107208) (lf 116561655562264) (lf 87971199107208) (lf 87971199107208)) (node (lf 1098981675520925874) (lf 2023475) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 8657838161) (lf 8560226073697495678984) (lf 8657838161) (lf 8657838161)) (node (lf 139104664395965) (lf 130852622024736) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 87421577519247) (lf 8412499016312405999656) (lf 87421577519247) (lf 87421577519247)) (node (lf 68723839311901) (lf 891811143248035872) (lf 68723839311901) (lf 68723839311901)) (node (lf 66527500738601) (lf 130851279847436) (lf 66527500738601) (lf 66527500738601)) (node (lf 3391797) (lf 9445624768634053771300) (lf 3391797) (lf 3391797))) (node (node (lf 3154452519) (lf 9150666019036560490540) (lf 3154452519) (lf 3154452519)) (node (lf 141300197630113) (lf 1044933531652653104) (lf 141300197630113) (lf 141300197630113)) (node (lf 62129856946225) (lf 6493992582353198022670) (lf 62129856946225) (lf 62129856946225)) (node (lf 94568603549726) (lf 8117459201921619902512) (lf 94568603549726) (lf 94568603549726)))) (node (node (node (lf 2952896522) (lf 16107765872) (lf 2952896522) (lf 2952896522)) (node (lf 1071961176664227982) (lf 1117015866312949856) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8255168603) (lf 6051252706886319079432) (lf 8255168603) (lf 8255168603)) (node (lf 974935) (lf 8707655920994969059354) (lf 974935) (lf 974935))) (node (node (lf 1286173) (lf 900812294920142876) (lf 1286173) (lf 1286173)) (node (lf 2023615) (lf 1044933528968298504) (lf 2023615) (lf 2023615)) (node (lf 9445746397716005126304) (lf 9445804897225986129928) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 9445881521099734106302) (lf 8707755003485306273824) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 106113677910173) (lf 1026930677478359080) (lf 106113677910173) (lf 106113677910173)) (node (lf 139101174472877) (lf 1112497970618089508) (lf 139101174472877) (lf 139101174472877)) (node (lf 136904835670185) (lf 8707754992490189996044) (lf 136904835670185) (lf 136904835670185)) (node (lf 3391845) (lf 9445777891021384646692) (lf 3391845) (lf 3391845))) (node (node (lf 89464347826474012186542088) (lf 9371972905825460846638) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 128106595147913) (lf 1062958375723958342) (lf 128106595147913) (lf 128106595147913)) (node (lf 70926083956785) (lf 127552879132686) (lf 70926083956785) (lf 70926083956785)) (node (lf 105564391079976) (lf 8781650074967428808752) (lf 105564391079976) (lf 105564391079976)))) (node (node (node (lf 1204243) (lf 131956428636256) (lf 1204243) (lf 1204243)) (node (lf 132503030849709) (lf 1026943874570682464) (lf 132503030849709) (lf 132503030849709)) (node (lf 123160135106716) (lf 8117306057544056471560) (lf 123160135106716) (lf 123160135106716)) (node (lf 1121531563521933496) (lf 8781587012478017601562) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 51131384602653) (lf 8855301932278463594524) (lf 51131384602653) (lf 51131384602653)) (node (lf 12953526441) (lf 990890333708189708) (lf 12953526441) (lf 12953526441)) (node (lf 130307766132901) (lf 8191048000041778364428) (lf 130307766132901) (lf 130307766132901)) (node (lf 70926889590881) (lf 9445732852826087604256) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 6644080675) (lf 9298194933431208296488) (lf 6644080675) (lf 6644080675)) (node (lf 12953575611) (lf 13288128563) (lf 12953575611) (lf 12953575611)) (node (lf 68726792429613) (lf 8781650055176219508748) (lf 68726792429613) (lf 68726792429613)) (node (lf 3359103) (lf 129754989428796) (lf 3359103) (lf 3359103))) (node (node (lf 128104984289417) (lf 8412724202890844700724) (lf 128104984289417) (lf 128104984289417)) (node (lf 1958111) (lf 1112518865097424988) (lf 1958111) (lf 1958111)) (node (lf 132507057660081) (lf 8117459183229922230286) (lf 132507057660081) (lf 132507057660081)) (node (lf 123156845821996) (lf 8707800060372300988486) (lf 123156845821996) (lf 123156845821996)))))))
set_option maxRecDepth 524288 in
private def p30157 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x196c36940d180b20342067c059019d033602c80cc80eb015c03a42b5853a0ad203bc05700ed01c602b807080c301540304757854e44223a6c7570e991cf63ab873c8e771d5c39d475b8ee61d6a231c75d08c51d9e3bc87668ed71de43bb475f8ef21d7a3a5c7790e9518663b686188ed31dac30c475b8ed21862231c75b08c542f60848066a0b7015c82d50bb8cc2433a2d2c37b0b4942ce33290bc84b7198c12d50b1860e42ea2a4c54921651cce33290b08e2f1c5c399496d8cc225b283fc66120fd42463309090a10f198484350818cca4202106c66504191b7633186dc863b0a9c18e46e58cc61b9236fc6630dbd19fe330867e8cf7198433d46798cc219e2371c6630dc5022e155808a857f0a9415f45278cca149a124c665049114ae332852a8a47199429150538cca414a292c6650a4914a63328528830b0aa40c2443b8cce10ea221c667088510f6333843c8883199c22050ef8c5643ba4acc55912b1455602a80e900c1454e3688ab4a2a319b444941d1849607428a7c6d10b5902761dc82f280e7009402b8039007601c403983d1013a0de40eec1bf03b94536110805ea297015c01c8071015e048c0b942f380520bca8a4c3ab04a20a5a02ec05500b90bce01582e483bb00ec01c82f303b9150e28a8542a28f045c8835145816a00e28a1c2211e19014e0ff805180a2002402941bd83ee0b920dac1bd001a06d28a0c13f05c944fe10082e48e8f0ac404b42c985921d5c3a3513d8ad615a4272852a8ce719cc396513b803207e40de5139834e081a89bc39d1f05261601191309307086c7bf4319854e0c624b8c98312e21bcc4c25135859a095a899c21700bd44b61c1912d029509061cb8240a26302dc01c512f90a62124379884ea25b0b441e0512b820204146b2512983b641b23b3c7670c3143ce34f90f2a24f00440db5125802206ca891c0b70f25448625b846ca23f0c041e082dd0185447616e83c0a23711dc51751198166024a88bc1c304ad44560ed9113816a00fa18bc2a7062d444601380170099443e0418092a21b439c17286770e59090612087f6a217006405d81f500a544263468316a20f005c0334951872e09da4a4c95106422522882c3010781440e251846ea203076c614443f8cce10fa87fc05f1a6543f62608412a1f7130c20950f98c9e1b1287bc4bf082543d608b8066a1e708642c250f18bbe104a877c2d70c6a1492876c11902f543ae10d805ea1d3089c14750e7875e0ef417250e585560aa400a50e38966130477750e1a1c2438c25384b32079438e8709027093e40ba870c4a9097e12d480f50df801601b286ec05521b703d402e50d9827204ec17247538cc60e2c3a946e18cc61b822d2c6830cb61bac2d286d2a1af0a9417d82be862b0a9c18a50d585a20b340a650d38992120a18ac389062919f6330867ca1a3351c0748e588d031984340506b8cc241aa867c30920d5433605080c0861f0a7c064830ea1970a7c18750c985a20b340a14781859a03023a7c74f0eff1e043bf50c78cc20c1c33d50c588c204bc06650c385ba0f22860c16d078d42fe36084828eab1d543ab877c8e931e043a450bd838a149a15ec64d05fe0a941ad81a9057942be3308307215d42ee33085590cf542e633090ae8e8b070c12a473385fe0e1414683c283bb077416487450e651d0e0828cfc8e5f1cbc3a147718cc61a2c36e4763854a0d6c17b8651057d1ce63b187388e7f1dcc3b842c3854a0b0a0a4c73f0edd05160a282dd029142de31686c2a16b194436350b38cc2191c85882cf0cf51d96330864b05fa19ea398c7310eca1862858c4e50a4d1cfe3bc873e8ea71a3c37047378ea61dcc39b50af8c8a19ea856c63105c942ae32a82c0a153198c1c786e10dc618c412682e4a14f0a9415e42c1854a0b02852cf6f044234ba851c2231ec50c3614f830c92d306340ee425b8d161b7a12cc25905b6096a0e8c18103a1256e00082b101291b3620f842a85770a9415d46c98d9a1874364431b854e1a3418d49598cc2191c843450f854e0c52284c66112d10f2e33281c909ce1492063c5090c3e143a05fc0c705a202fa1e3c3cb059a0f1a4aac95b12aa1bcc4ac50a18d6a1cb423e83070c9219fa84fca3d153a1c2c5504ab3860a031417082089483290455986ef156942763298504a1370eec1d682e4a13308dc84bc01b00d1425617f820b21270b6c1e1509186061a02847c661060e1a02844c4ed0b9a2aa2217d08905ba1b8a214c4290c4210ba846c61d0c5e109a845c22900d14226331843d0c5e1b72106c1c50a51081e10382cf0419421e183867ea10b4214468496d86121a024b4c3090cfd259e4b68969088a259a842c8cb210711144645081839a1394292507f8c8e19e283ec21300bd17462e8907b89da160a83cc2f7078941de0ec803aa0eb0bfc101507387ea0fdc12f5071848e41a202fc05500bd41be0ea906d804600ea835c6450cf941a602b8072a0cf0044006906583fe0132831c5bf0b051d163c08744a0c30e0412f505f848a16dc149505d83e2013282dc02500e541660fc804ca0af14544d6505581720b92558c665038a0b9218cc38b0d1e0c624c0c19d035600524bec30102d20302124c1cd0a5507062d181c1049114be2978ab10a7a25f2297c52f0a662602829c1c50a4906960fe81eb05c9066e0cd81a50029) (ReplayFast.packedGroup 6 0x4a5606f805ca52713fc2ca5291834a0b941d88290a51f0ec40f78298a51b18142b5528b80424512450c2b111414a26071805ca50f0c041e2528585ba0b34062528387ca21528f0c00923c14a0615884f103b2251a93fc5cb081920861588820a4fb1304205527b802606e293cc4af081549de8f08048a4eb0c8c40e5273825e4422938c1d3007d49be080926d843a0182935c4371495387623a864f0d85372e70e8dcb09da373270ec4f109ea3872537c11b00d9265e21e865e932720a442683211079239e19d8341065e2792359c6b3064a239c19088ea864b1acc192832b13192596111899692c329bc4b2853512c1262e115859891d3088c7be46b391d2262c19b899286d30a9c15283688ce71acc339526982320daa4cbc21d1e311d863b089a113220c844cb47618ec2264c196898c8ec30c9c19c898a8e7b1cf43b040a38146027c00a52678fca15044444b1b8042008c58d526582321ae4240436982320edc35c8368a46b0ac40cc4fbb8bc6166279ac021004a30a2794c0a900293c7e0dc861f057d007600e80149a4f195c1604a5d8446088478f48c7918e3eec10e8f28918f085c1098f348ffb1ffc3fe84451009230e69384f51b050dc6010807683c31a0c91a86a50ed61e0a0dfc37104ce06fc0f0444b889623044618445118d2306224844714bd112e52c88c108962972931c02500ed28661a2832b143149862538410a4bf076c0eb8c82a3ff18fc8ff525d8e5e1df2842c6410d45246e29c891a8e931d243ba4a6f8a8214dc5374a7b81061d1a53ac0210075285e080805c925f285c48480c9125d197e842865f14f6111c541465f8cbe112453a525ba4b64974533853f14e1497629e854114d1496e4b189650a76257a92cc5dd0819495e2b683eea4ab086c2df8584a4a71284236525188b6039c890524f804a0f4a8f9c01723e549363688494a497046c116806aa4930ecc14a51eb821a035a067c0cf012e0cb4238517f8d3e11c28bdc45b22fd0de621b91ea83bb45ec06b409b8042433c038803b00720de404d826303b9491e253840aa48b008c1e852438966102a920c0f100b948fe05882ef81c2443a0f0c2ef03c148f637186dd059a187433e523b839a149291cc2e10a4d1cde00a90e5038e0b920f0c1e10e6e0e8a1bdc37b0da548de2778582a46b1a0c36943a18dde0dcc1d052338c3618a4215523186c6435a299c53312ca2584298895e8a6714cc29f853914c914ce537853314d148be2eb840ca45b1a2c370510388aa440a915c5c308190e461c886e4a45312e4845c5c708111d06088806a8e73006c84547358e721d0227bc73509ed1d7e086847e8e6b1d7c39a5227822e4732912c0f108b611b2911c6610ac548863b181b4a43f07cc90ec22b0531486e1e88447012548661df8298a42f12ec20552158d6a11f2909c40d2423008c1e9853720d9483e2638482a41b0bec06052058caa4812905c193000600ea8f6c21523d948260e98292a40f00940385205835e429a901c24700e9476606d91d901ad480600b91f6a3ff0bb432c51fd85c2095a8fdc083223147e6049800100714506041914087171a3c1c586dea3ef044403351f58ed61a8a8f9c23100d147c6011915ca3df048c03a51df8042477a8f6c4f520c715b4831513f83da44fa8f5c461024e124a8f4c0fd00b9479e0139158a3cb0064013905ca3c7108c21f44a5894a463a8c8c001012545060939190828305048a051e1802206e28efc12b00e147761c48316a3b715b42d18582a3b30e243ab51d783b241b28eac2fb0189474e05b915aa3a3128c23551cf846e006c03651cd846201aa8e5c6b520d546d632591b4a30700648c151c98c960afa8e3c437237d296e28a8a5aa38b00448dd51c3825e01d28e0c4d5090546fe28a83cea2a719b48a951bd826e035a3aec08301d21d728ddc1b3036e140c15f51b98bfa1ad42cc407f802601fc0d982ad012946de21b83d089d3060c28f84e8a36b0bf433e51b3802606da8d8c2fd057d45f6074917ca35f08ac8cd51ad820601728d5c12f00e146a63588638a34f1ad42c9409d8456027201ec1d5016a00f28d2c6e50e51468e396872b0d161b928d0c38b0d1e1b928cfc4e50a49467638986c6a337179c2cb5199802e01a28cbc5f90a1546562f08596a327076c01d519188c203328a4c65721ad027600c85e703e20a4c8a48299049a415404e518f88aa11b282ac0bb20a9463622a916ea31719b454151898bf213fc2cb51878c9e1b1a8c2c01b045201928c1c1f900914606214886ea2ff020c07680cca2fb020c066517b826a036c8bcc3170eae45de31791758c3a10ac2425173822e01aa2bbc57708e145c6007804aa2df127c236516d805a00523c2c2f300911d6e3ad8784a2d70084838451d830614728b4c3bf02e1459e1df8178a2cb07fc14b47878e9a1e1a8b1c6d90e51458605c8772a2bf116c1f740cf88b6020c067515d8a2a0f4a8acc01922b1456e0108038a2b307c40245157886e1db2884c02100e1027604e80488a3b13ec28e84e8a19f008483450c58d1e0e2c18b5083848e416a3bcc12f0eba000403845ad8ada091c2d64777841e0a623b9c1e903f60b923b6c02507a11d7602c90c48ce3195c215442f8cc610ba32fc44b2105146e32e851a8873197c21c46598cb219c236ac65b0da91b5e32d86d68da7)) (q (ReplayFast.packedGroup 6 0x7600e9358830b194415f401da6ae007203cc2b70369007603c801d05260a542cb8599057a06141bf8756830b0a7c14e881a803b01e486e8403003a093c2cb9081166e061414c83bf0536069420086e285371d5c2cc41eb8caa429a0d2c29f10762e820c2d231003a100c2cb9081049e092c03c829f053a2e840c281a9103620a441383170b421a3c4174185853e0a74104813f05f20c5c40d413f8c3a18b42854079a1ba48c403c83fd05260a540e983b3159241b459e407987ee007420190dd00f20a641d98b4280f348c400e829b080643742cb84eb049642040c2824f053e0a740e981a903de206c03d83fd027e01e417292e90b3226049ad809f06a9061659b83b305320a740e9820905420be41838b671052209c29a882a827f2ae48368ac0805f1994911401d803a14b413082c5058e185430b829f0aea00bc00e8b50805f061c27f81f30b2a0a4c1278757107a1fd43ee883909ee25a200ed0dd003a4ba409f401da1ba0a6c00e8293052a01f40f583a5076600bc55e9290803b437414d923100b6092c1278b37157e0ecc14c8b49034a00bc2cc85970d7a1abc27c8639030a021c00e413f85362aec1498295074a0ecc55e8b47034a490409f8b2495770a6c1278b37076604e40998299034a2aec9208ac2969313fc9a481f30b2a0d6c0da4b4396862d249158b4c85430a8414e8194a6bb1b0408c90d2a6b746b45a35231a4624d661518b14a6ab03ec02e523187ee48c241dc83d1086168441d5231a46217e49aa534b8da2225a918d34b24624d562019354a6974d2c9abc5ff0bce17e49aa534ba5d22e32918c599053e0a740ff930705260a6412792310eae206a1d0c6ef0741239e02c915e8eab1dc43aa432591ce0c9291bc221246d15de1f685768b5b16fc2d6404f8456013a832c3e120c905261768148a6131bf49844a5d84362972851c21b2145450e1119142a69317e490f530784564622833c3e120cd47fe1c191fe8c7f0bb431f52b180324ac2932c4d524c948c61ad9306a1631c6c85d4d2785f6349a5bfc65124611cc632390b085470a8c5d38731171a1b042cc934b0b6e4d642f28ba126ae00949a48b7ea6b310345c25349880e4d229a5d34b171a1cc4360822f0b3217fc2f39355a6aa2e829abd07116e5227644d88530e0222729a8c3b305311cc65bc91330e622dca566c2bf03691cc639882a380ae0a8c1508acd0042001a398c73126a22d445bf935326aa0fec5d05355972a48ac5c25353805a0f7482e4b5196f249bc5a847318e622e9e107805e8e634d445bc8ba7171a17e49378b5109fe07cc0da85950d6a2dfc5c283db0e612e9e5c685f924de2d4427f91af0b2a2e8435a8ba7269b171c206534ba6a24d4c9a68b7e809f07fc2fc801909fe06d48d781b70302060c2ca86b526960044027534b87be14ac8da8562809f4d2c027535387be2dfa9a8c05705460a840128006a69b4d349a44b8da35a2e329a7c10d09054d36151829d103e215420586570d9a02542238856a69742ec2b5534987e22e129a3c38104b94cf6360933ca68b04c40b8534383f2014297ec01925f94bee1f080530c0a07fc97d841aa68304d41d58176a0a713942a59052a67f12742054065802e019299ec1130909103e2e1840e894b03e4252533b82160c4409a80d4a2c34cec025916100994cee015802920aa1dcc0284355869e0d540b85339826e4cde08580d6a66b08e4034517d88c245f282ec01920b94cce33e861f0c8e14ac2b25331861219f2997c5150a894cb626092a2a657091c8e1514b8042452a994c4a108151cc68da856a8d4b1cc43ba86a4a64f02fc3cb532581c247ea8a0c0e1228147e605880f923f14c8e2de840ca41309149045321804646da98fc45508e14c76834803b04d2103298dc08f007d4c66269841aa62f181420d5315883e10ea989c45507dd4c462b685b90b054c3e2e7840ca50f091c12c880ca3ff058c943478787f20ffc29146d386ee1a2418687870da5052631f814923fd1d563718753070a0daa1d0c6830eaa0e824b4c53d12d14c3634286a48e9f0bd432c46d78e9e1b5a985c38704a94c2631e85410cb11d563aa86a28c7f18fc15a530785ee4c1632890a6a6071c74181906aa603028406252ff84423c4297ec1f1036d4bee0b78298a11b0e3c37146d58d061b5270ed08d1c394be635c8482a5ef0b8412f498b8bce262a97ac2f90caa06a416042fd8c960bf2979c38307890bf617e867ea5e30bf432590a6a5df17f4976c6b70b314bae1c3850ea5d31b042cc52e78c921422972c42910cd4b8e4b6908f00a14b861ae83c68e230e6434c8710a5bf006415b81f503654b7600b92b2a5b708444a852d982364b3a96bc11100d94b56259840ea5a714240bd52cf80364b3a968c01b046601a2967c23300d94b3617d82ba82ab02cc0aa52cb805a0132964c62f0c3a10aa963c30921714b1637d8a2aa24f002489352c3804a4572960c4e50a454afe3368860a57b02bc24e8178a577009c0fd81e921b201f2876c3b321d94ae608a822d00c94ade042813101ad4ad617c82baa567045403252b183ca06040d952af83e20a62956c50309fa18e2955c4a108214aa61f583f107d14a9e17d80c2a54b16f420752a38bba104a950c4ff046e465294fc23900d54a7607d8060a53712fc2055299804241da94bc02307a5) (ReplayFast.packedGroup 6 0x16fc5a483a51e8538ce01f8fcb00b2032c87a90f32556100c719845b26c6398a955c0cb007e3f2c95990f321ea3ddc7c9917588b603cc8bf50f381963e6281cc0b501da024a7e5c0cb1a69398e92b8fd09c673d0481291ed1f9124b67e591751fa1033604180eb019907b62df856d21e504f62b685aa819700fc0f692ab1c6640e420180cb00364e14200938d094e04f48b9938724c216f49c7413d841e04f47308e35092316f4769413d89220e9204bc2b101d6025a065ce332072100c85e90f5271243d485e8e332072100c01a813d07fa0f94496803507ca3f6472c856d019524b62598429149a133c20485d326fe398a065c059085202d4041892d07de032c0495039a45e38ce71984011fba02d4253844f086e0ff47e24e33a072006c20092471c663d5a81cd24721ea490c2009038a71f4dfc730538d9e4e3f7c72d84f50b7a15b42c18b8d041e45cc7e9538b89424dfa9c2c00b0266042406b537f88b603b423652ab807e07b420192ab270a4dfc65385bd08024984650537f88064aac9c285d72716006c200926126fd4e2e955938b0bae4b529c5d0f52556100c64893858802005c8a390bd270a4e269c3938924c216f47b853899cb62e347ef53879fa639648ba8fd8a70b005c85e93850bae10049308e4d171a3eb29c2d381228e10047cf52ab8806325c7b7914708023e8c7d58fb50b964aaa9c1d26119254e062eb9260a27f415489f8048a56708cc959537f99020804669537d8cce198c24d537b8ba643da0f6c1ed1a5d4de62de9260a6ef177c87b537581e611ba9b9c13323d507b60f685d70802498469c537187fa0f8a9b7c655057d2dfe8a48b7f08f94db68a482bf0ca212029b5c49d08114d66013801907fa4d6215bc01901760ada9b3c381078507b620092471af9034e82a9182807f034c01f936703da3d9a048c2b101ee02440cb41ed9d6a323c0f68f988123001404841eda6d23c440f691f91f2507b696c81ed1eed4da627a821503aa482a890c45b22412d461cb80b316a14d9e01f8d34a6cb0e14371403f81a600fa9b0c5bd1fbd00fe01f927d1d5d4a8e2e990faa227008c8a24f2ba4863efa01fd22f007d38ce0ea9112807f00fc75e4b77816a113a1e7cf151e3645d4719403f832602c426090fd228a07b495185df00020254229803f03aa05220f6c0f7228a000488c4193a4fa31820a3c56d0b09034e0698b8b01a62ddc9178b9e81a7064c7b3819303da0f3c201936326c2100c01391831e563ad49688f77072e005c9b08027230601f40508401220e034c872878101420b940a38301240210a442353639f3647b478853618806005c034820f1f2e17442b68f9a81a70b8416d818101a52cde9008b36a6bf359c9adc4ab23fb10dc684c0b3089d0f3e0c98d3483db3e640c9c3fd1a120f3c0c98eaf03264d6c20181ed015e10049af85d7169215b49308efc971b016422d9256840315b45a441ed804e005c024804b07c608042af81ed08064d6c0c99111171a47f4200844109b610a432f4b8d802e009c03e812321ca05045c6535f9d424a44753535b8326005c013935b26b13cae79580c123fb0b748fe535b880202bc75c8eb32523129c94853598096460c1f14b8da2222e32754c4f509da3aa25c6ceb722f638a20c9cb8d032643f42de8401015e100c7ef8fc709824a4289ac0f908e53cae16791349da713d48274193971a005c01380490096074c1f191831da616f4200840300d23f7c7958fc7041e13d40c98003236d3b4e01391830802005c2018069041e3b4a9abc2a5055206e2769ced309ea160c2b6829d1fbd3b4e14e8f26892315b47b843cf9a120ff40138ed324fa3b7c2008efb094e10dc94880af230644447798455079e124420485a108063c12948c437089d49069928e5ea223005c8838069023608f2769ced3202a3f142ee84030c1a4902769c4030c1a3b4c7f08fe50b8614541f19111041a29b2769c60d1da649061f1885ea4630a9415486230c6a14140dc522385c20b3c0604d099a1249f468b51b383ea07941724d09a45e49f468451758ada0e92853c0a105c9254610c8950a09f15b42c1503da64a390a77fc5cf24c13b4e2e585dd209d38b62ee9260974312bc8714b8d8bae43f25bcc5cf21f9004e00981b281cf116c073846c810b028404280d682b30e742588158837b079c0de4b73810a03725b3c11109092d4607b815a969b044406c43a580b20e925a4c4f5042a160a069c14701a600525a3c38307812d0e07480f5020638b259ec00b23652cde75a8f95094a3e4a592c887111214d44454b15843a3c42564cf41094a3d0a561c3b306dd2b0609980d881e303c407781071d1103c673580f11fe52afe08181011da52af676c81071de92aee099810d01ae0364007808913020c5c3ab9174957304040304827904e3c6a4c0c24f027601f24b4c45b08aa316241dc4a1097233521aac29906aa05ea417c3b3077e3e0a413c21d1f011af611786c10b29185e25084b91dfd18560818ef089ef0f8c0264411845e4ba21d2c46107dd0d560579270860f17e4949407983de01e2163c45b08aa39e2162c2ab054e036a151c4af098640f200ecba70546007458a42b783ea0122150c653085500761fb801d170a2e3414fc40d0b6e4ba214ec4af08210a6e360859a803b007402f8b73042e2de20d2c66d08a5))) (q (q (ReplayFast.packedGroup 6 0x1824126825105724154008915895c34c3c9df42b9803207c497e81b3054a0ae49e08ae08aef17349e64079803e015403c80df0232042c7d08e4f0aee457a03cc079003e15cc96383551f664dec7cb83b3041e0dc464a92af0b6e17cc9e68fb11f423d7434893ce80f3007c2b983551f664dec7cb820f09d646b47d0811900f22e6c1d984d3277205dc87680c3003207c41478b3d224e0e3439b4ae1803207c496f4adf95c22b7c17252c7844637541aa8de5258e13b410785cd274237649e68ddb02324f4a9e6c69502064f329e9d3cf0d223d3c1fa8de2a79f0ecc269817706d640ac1c484d3277205dc869814ca78b02bc04c52c7803e377a7afc6911ea93d762b685bb0b013d5626984829e9f15b42dc85808ae7007c1aa93b10ae6017a79ec1011fdd3cce0808f769c8304047c145738ae621ee1d991428ae7450c9e78573044215d4063887b1e2217cc4448f170b9a3c7243dc05d01be15d4063885b1e6621ec7b08f5f235a03a42b685b91eaa39042c084d30d2240aa43dcf3310963cf42e68889083221ec0bd87070e1a2234963888a9e7b4f142dd8f5c9e6715d47a58f450c12173444443718042456c01d80af03a605c41b8828e8ae7088c110857309da3ccc1d991ad1e9e134c08c817702460fc49038f3ca7a3106430453c591123d147af85f308323d749e2887aa79f4534987937b1ebd4f362bb8580a78b1c1c2b68580a7430d546e0d37b1bc90d461a880da8ce3174c64d401f86aa370402f820f0442007c30292fb0ce24e841d9829903a629d463a53a1844608849458c789e633cb48ab8f308ce3181410792fb044615d40f98b1905320a4c7c183ab048a19c43648f790d2a218c1ed905b1ee919c626983f307ea1b8c8678cad274232ca00fc05f044237041aa801f278a07fc1118221041e4eec9a885b70ce14eee7c1929b1eed007e00f93baa7970a941538364803f017c1118355003e3e0c0f98b190b6e10347ce401f80be088c9e585b7003e10347c98695096a4f1e0818472803f07cc02f820f1b82088c9e585b7279e0ecc147824500324b2c9e693c70aa638cc00f9068a79f088c2068f76a79707cc9e553cd83e617b49e5cb1926f63dda9e4c45519594f1e11383b3051e046497e818104be0e340bb84c9080937066e093b0a36f370c01191b6a787133420d4dc19b8218140f98b1900be088c6ea53a189521b442dd8a9c9ba313d42c44dc186aa4eec0ff805f041e088411193a11b8a37446e093510bda4d346e741478b76051a9ddc05f04424eec9e193c59e22088463a8223081a16dc2e9882f272d4f0e9d893bb80be4e849df81f327764edc1118b1919154eee10790cf048a4e969db8292a743017c6ec8355274216dc2f690f7264638929d0c1f30446083c14c937b105d413e27a85bb209d2c661d993a086ab2c641df83550c0e135c9d7805f041e0a64023929502f51cae33086630e553366872905486ab4eec2db835500be0884338c40d1e210d569dd85f10b6e2c641aa83bf003207c402f820f04460a3c2068f770ce23e4c66c80af27494f063138504a74b01547cd810300fe15b498980931f2a020c99c8e4899b307c48ac8cd900a119c61df84d506d243b408c92650d7202e405d817724662b0c338838d08420bcc39b52dfa5be4e929ddc3552776017c1108f1104424c3c78b53bb96320efc5d392ae99b300b41f14b19a776336458c8607277f4a2c6474b1986aa4ecc58c53b9a77205ea58cccd927760efc02f820f191e008458c53bd8ada41ea9ddc35519b24ecc6ec53b9814205da9d9d2a9275f181c9d64cd9a75e0d549d9805f261e0efc9dc932319b14ee69cb93b78b6e10329dac3390fe54ece98783bf0be2017c9cb8c94a76345346de53af86aa4c3c6ef477787d6217a1aac3bf06aa180c0ff8776a75715b42de858486ab4eac1aa914d18e94eb626b841aa75707cc30183bf0eef1ddc02f53a9859e097a9d3c12302ed4b2e1ef92caa74b41543c253a3820e01829d0c22705311396272864d0ad54e7e1108dbc86ab180c1df8355272e017a9ced1ad1f250d561aa939ba35a376a9ccc5010ca206d21aad28b06a94e5e010820f1633433c122868f8522074c01d435580be088c110820f06aa36f426a8603077e07cc6ea8b19162e0a4408c86b924d2093412887290d1e0c7495b910c86ab0d546ec93231bc54e5612886db0b6913962b5856909ca14321b8c123048a0dc20bac12302e946de8db8dc88cef19dc06143558c06135c1df805f00ba083c06f8354a6c3097c82cc2cf01850566071812702b11976241865b81be01822d4c65b0cba16a2815c113090500fe01f8f6f205600fc82c5359801601fa82cc401080610349239360a05700fc7b34451880240ac0c39359080602bc81983fd1ffe10dc8df83d1089e114400084a9012602540808148807f00fc87590591f314e4e0138e32a0b300fc9c9821b080641629c9c05f007d4e462b685b920f54e3e276938d8b724cba9c4cf95074a39229c3c10d01b14e1622a917ea6c705dc959c37f069e1d5a955c10d1581060e0c180148ae713d42768f4488bf15cc22f83eea1e704642405059a4fe3ed27e5c2f705c9398e86e8ebc9c67006482c492d84263c62065c01b256500fe49680cb007e3f2c7248b49a70a42f2496c0cb1f9638cc00d840121e6100c4968f9b0ada) (ReplayFast.packedGroup 6 0x3862654c20f0c0a0a4c12283f107e637548678cad22ae32a2866c40d0b6e1042844ceb709723b0282fc09f1d7905d610785f920bd01c68ad840b00e202bc24e8174a0bf29d490490ce9f97102c03a849d274d18a60108a75081a41a40e9905e884f18a42134f4b8bf2165a7a2c09f1bc12cee230812f249919c618480c0813f007c04f805f0446437475845cda36a19f432381b88afb100475c45778762433222fc4cb08350f3e33286610ad1027e04f805e83070ed414c409f813e0fdc338809f03060f3c96f445d854a0aa40d943cf841e027c0c1801f21ba0f3c2018eb51d7e4d3476043cf876a117a0c1c221003e437474d409f841e19c400f845d0aee0f3c86e85750a5a4d4c0f880191d66369c59c8b3b004a457475f85f3251e0a4c14c824d04a20ed417282f30f0a3b0404f85cd0cda25b48448a8b030642722bbd0dd08ba007c9878eb488bb083c338801f08ba15dc86e8ebb03e2006430283e120ca4a3c0288029018115de338822108ba3c5c10785750c0a0f840ff829907620ed4272885f0afa218a272d06b09c9117686e83cf003e3aec33881f1041e007c22e8eb5081a4dec2de8ec11d7e15dc1fd824520b63aca786d1ad18d5370682d85a3249d19c686e867097f346b46484be3897a44d2338c0d30ce12dbe044863896d341ac33e86490909094e1298ebe96bf0ec414b4547854a3f2a069c0d321ba0fdc00f928b1b4d034e06990dd0a8d034e06990dd003e4c3c75d4b5b84a648ac75f43cfa1ba0f3a5aac0f500c121ee7cd856d2711034e86e80d28aef180c2bb40d38a8e034c02a90db0ce11bee9918c988ce3007c63040d380be034c10782230df607cc338887b16aa4c8c4c28f8f1eea17b414883b525463e425aac253264626147c7487b83e6088c107801f10f64c8c7588ebf0bda0a441da937b1d8121ee00f825326463afa37dc671079e26148a68f0e8ce30ff40694577876a0a421e7d14d003e3a6a069c0d3191e0f3c069c0d30aee017c8a6820f0ce231d22bbc05f041e034c2bb867183e64e922bbc2230aee45343388603272e0ed47864671a29a4dec78e457781a6017c107939f03e60a4c3018dc08a8f007c75a43498d2e0e6c1a440d381a6151c02f914d18ea083c111845f076a322a2a3c0d30a8e0914867805f041e088c22f83b51ba9151e12290cf2761117600f8da681a7034c64783cfa516007c1e740d381a619c420643cfa1ba36ba069c245219e370203cc6cf225e1bd437d8880803f007c22e802700f20ff41fb80d3027307c400c84f681a7017c00f845d004e034c03e813907ee0ff403c8981080615d4107822116a60f3c43d828f077e18221e7c1d30ee62dbc5af938f16d1034e03c801f08ba034c8f283fd07ee0f8a069c0d300be01e400f8403044221ec8af81d307fa4e82069c01f08ba100c125802713020a0c02f8401004e08848a18b5516a6415402483cf001604cc99b407988ba15dc0ff80d316b62eac2a38a9700f12eae1df860322c9151e2bb801f08ba100c1fb81ff01a6151c5adc20f044620bc1474a67803219842ab935720a916a6085817081a715dc00f845d049616a4069805e8d4b12445a940d383fe009c4c0820f044621ec069882f08bd16a600f824b08ba07fc1fb83fd004e260420184010aee180c06985472726460c00c82b70aa602bc05c935705ca2fe4604929117c5151e78e8fb909223e72069c2211e3a2ea45d580d288bb007c201845c872716f41c9445d80be11741078577003e457c7dc83bf08be144c1fb8f9a8a274c3c7d8445f83e6180c14c445d803e0fdc00f8577041e088411193c107fa3d2c22e93cd279e322c64692c7152d117600f93c107fa10042bb820f0442088c7a583e70ada15d402a80c71e8a13b42dc8f1514ce1824989845f07de0efc7a785a908ba0a3c0e98545271e151c2898b5b0c7a1a927a2d3231e893d2e4178295051e16dc301860503e610347a553c1803e09149e083f707fa4f342dc93cf191a145409e53cfa64647c47c253cda6463e5a9e0c01f07ee15dc111882f041e4f040f982990c064c8c7ce53c184424c8c7884577803e0fdc02f801f08064dec1118f770766083c2bb86e7003e15d4304829903a63e5c7cd938f07fa3e129d0cf0f271e3c5a9c6c697028d4b7e9b891e4a58f13b40e9938ca2bf088478d514f894643a622a846a90f7083c43d829896ef3eb42e9926095c313d42c34a97876643a251fcab9196515de2bb805e8b5710dc5bb4577803e083c2bb81f307ee16ac12985ed052516ae2d5937b1f3516ae2bb85bb0ada07cc111820f003e10042d5914f048a0a3c1d98f7711d312b420445aba6463e522bbc01f0b560fdc2bb45ab841e094c2f6887b052915de1108f1126463c6a2b9c4f509da3c5a2b3ca9715561c3451f43938b7216ec81843718a1a159a1aac011001a012a15cc135072501e655c8f82803f017c00f8355044601e47c188e909da17349878f77279a3de41fa8f811e9e1a4494a8f5480f34a541aa801f0ae64b1c03c82b909da0ecc107837115c215dc0f89353255e0a3c2db85f3048a16ac7c892c31f7116ae27685ab279a3e922d5c56d1e9e16ac34a85151f0d15de2768c9b0aee3242570c3b309a64f3c0bb869102463d3c1fa8c9903e24d4c1478f8f048a498a15cd30f0766083c2ba8b8b170e2b840f892af051e)) (q (ReplayFast.packedGroup 6 0x3ab428a81410b86389c2a2917b09d60a6c75b424989e23afc75985c3265d0576360902a81e33b044748eb88143479404f8027080607fc028804d00160284200898107fa02ec05c815d04963374372837125be17e418b83cf227a415431b86230c6a10ac33e8249077e159414c85910e52127426a816502d62e1c06a89030812295c52885a101e10dc605c844106e2415431b862317be300c215926a82bb02840ff8051004e053c296809f080600d403e8bab0266058c0b2815d22ca17e47cc8b4301d2237c48388fd097e06fc4764b439d2a4d3474b4905920a242c22289068143009c0ff804d0016027c20180a10496398c2fc83cf07fa44f4715820f16aa2d0a715c299260616625a1c5f900f6018406f80e90202035c7158411168502860ff8051013e009c201807d17f202842fc860301820c04147820f16aa3ba4782934d1e0d0bbe1778e489c1f044c04243718cc2199430d862706e137ee97f8f98854712ec15144bd897a407a66ec625215932c623f90f909050ab68a182ac97f3009c03e829701422fce18080c081fb03f46d880fb1bed2c7e4b08a7114da14e44b14ae58f6e1ebc37c87bc952f04040748c5292cb18cc2854737a13a18cc21540038006017a156c9651efd069625a81a4811b04dc266817680ff07c489381b522b20ab49e24003800601d602e80f520bd000e02e8f4500aa027c06f810100ea000c7bb83f107ea3fac9618ff6800701540018f4501be03a403a91ad041e027c04681f1163201fc81193530be6401c961904280ff07c454b82450766416c03f84d323de05da03fc1f1152e00645f98e7d1ffe065401692b7056e456439b80af00fd023602a91ad0a5a027c063808d1ea213c41a8c42910d1023606f83b31e8a01d404f8f9907e2134c0bb8123240e3e3203ac20f011a33741df8074811b0ecc03ac40d1f9616dc12282948007017402a8003011a01d404f928b17f106260da8b3d06a101d602e809f01be4a2c0c48ae515c604040748cb118b60ecc0ca92b703de2c7c66084d302ee2a5c091824500e92c7e04f924719a248ac1ff8cda963b17647c1408d813e023402e809f235a384c58f8b1d0006015406f810101d237ec6d083b3256e06540f78f4b1c1e134c1fa8a9726c205ea0f7c1ef03c60b927a5d22b1c46312c8a2802307f638120cac13506224e1a001c055013e06540014bf981ea31c20cac09f192e4a6478c40038a5a312c6e68dcb03b241dc02e800326360652038cf51231a3d5a02ac07100aa46b47d044f9a2f6020c9bf8123257a024a038c4f900e201545fc805d01ea3aea5fccbf906de3d2c50b8f7707e60fc47fa91571fd13d2e02e8bf906de040406f924719ba3fd435a920e97f316dc2ff935686df04641d9822f0d820dbc35e92f526a113e602a8dde80e3015404f8fae80ab01c42fc805503fe2fe41f083f107ea106c0288ba709f13b5e2fc859321624a3227cc5f905263d2c2cc84f9216209242b44bf997f23b5c8d6919b21ba3b8a8cdd27d219b46b475b4ed797f23b5c0384eeb87f63baa76bced721992c5658a8f76a19b017407a8eb49e3b087478e4ff19d62087474d4ed7a19a102c66e8e31893a32a635a84c497f301c402a805f25be07fc2fc820f05320efc50b93ba8ab7477406b4175816a22fa02ac17500aa4a2c5fc405580be05d403880550bf2083c9458ca900ba38c4080855b271132a610785f90d7a16548cd938f0d764dea0bac07100aa017c9cd85f9267205d402e81011fe2156e65484d30ab6106a0bac20f0bf216548cd86bb26f6375410e8dbc80ab017c02a8175142e3dda0bac05500e2083c718939c80ab01c476b817500a94e3e645821d18e94e2607a810118c9015602a8b7d80ba0404645405580ba01c400e810116fa01529bdc1f3036a1d8c66382be82eb46b40388ed7219a05d46485339841e38c27f8c0f5020236aa76bced700ba04046ea4ed7a35a083c6ed8e318bf24ba2663c29116970b3c66344e5820e0172262d295090501c60388e3100be18140ff820f05320f84028839508361274057809f235a131407a815a898b18141f0885f03fe0a4c14c838100a20c0497d83cf08362d2c77982f309a2131482e83f509ca3c1c37188630dd62192718cff1013e38c486e8ee89c633fc404f91ad1dae38c493e8ef29daf027c86e8a171dad38c67f8805d01ea027c0748e312536102c783849d23071ae48154ff180e2017c7f890db813e3e627f8c20f03fe4edc9a88299077e337602e929b1c8101c604f807119ba43746384cdd80e24a2c04f808da1ba36da038c071011a027c9459182811b027c86d8c4a80e33d1404f808d031201c48d6902280e3017404f8071076646b40808ff0831346b4665407181be01c2046ccdd00ba027c0808f7e80ab008402a809b22b629d40c4808d000d337602e809f19ba4dea038c02100e133769c483b3013e4a2c92380e919a24a6c62d93390992337404492650ce610aa9c4c09f276e3e629bdd28b19814d5e2068f96a66f08bc14d50bba1764c0c0bd4cc7859a097a41dc83b198e12b4667533385c6097a96fc1ff0bf208bc9a852c7a552106a07ec0fd020e36aa951c10722071a648814127824e3662947c3e50ad5493635e87570b25482620d83cf09a20fd4999913ca3070fc41f9915f9972455c66850db87e20fcc656ce052642) (ReplayFast.packedGroup 6 0xff403e80df02be13dc87292bb17fe13e4597425387ee0bbc2018f9b04a6113c177840308023afc7d88fad0b9e0a72129c2ef08063e6c07881ff002e4b2c17784030afa094c7c784c123fa10047d6457d81e207fc00b802700920bbc2018bf9080216dc9308fac889f0bbc05084031f690bbe1fb82ef089e4c8c078801700d2083c9c88f96889f0bbc0508f9901e20284227840124023ebc2e1840917423af2177c0f1002e009c0ff8049015e15dc2be8eb505de100459b457d81e2005c248820f00d115de0788017004e07fc02480af0142019c03480df045a02641588f7e889f39449928ebc81e3100c02180f11a7d0de620083fd0aed03c61fb8379080203c21bcc3790086113c0ff8a69077e180c14c820f092234d2227c0a1008634f21bcc3f706e31004021837107fa15f21b8c043014234e41fe84a724c216f468b91fd1abd0286021837901420dc48f984031a562c448f381f10456113c1258b3486e30fdc1b880a123e6010c9838d1a81430fdc8f98043080634fc05081ff06e310048f980f1808634d469c83711a7502861fe840123e6010c20180a107c6014405780f11ada35fc9488d6081e30ff41bc80a107c6014402191f314da092c0784a6d808647cc1fe80a106f20f8c02880b90176009c4c085a195e22bbc17240f1815a17f453440a1804e0de420091f30086100c96f80a1049601f45d58123026629a46bf8d031aaa033623080cc81430de496f91f30086100c57880a101e2340c6aa80978106025a078c37901e2028601389810266028405d80b920aa337415585a08143009c099807d0142014a078d1f300862bbc2fc802706f2260482a80f100f643641dc916481e30de496f91f3008603c4534cd3512734d346a049078032117247ed3251a0523b6278932e86f30fdc1bc45a98da234b22bbc5771a3115f62be8d0e86f310041fe91f30086341c69a8d3906f234ca2bed35f1aad15de6bf83791ac112fe5818b0121364d346c044518bb236321bcc4c123f90da696680508617354c0728d14855b26e449c853913750666278819883d303a4733414189560de2025d3251ca1010e1fb804326e2017c10781e900960ab41d98141013e07fc14c83690b6e0c2a227c0271302479c00c845d20a90c2e96a8fa283d3010c9b882ad00960ecc08c81e9041e4f2c0a080271302027c0ff8299051e16dc125830b06d311446fd430b973e41549b5817a83d3010c9b8804b055a04641d981410802010c04f840307be0da4185901b2096129c21b844f015e018403a81e901d22d0a1b4c14121b50c2e185804b055a0ecc0a080271302010c04f813303d24dcc707807d008a0aac1b4824b227e4d3460c430b8806012c20082ad02320ecc0a0809f061602e41b4915516850da60138981175649941b486030d721354125923322190c2e04f817b00ea05c424e8b43024610242e3917d20990ab60a0802700962604021809f055a479c00c81f101720ff41f1830b041e117459a824b173e44fa21dcc13182a0b92207ccb1259211fa156c141055a0c2e0a0809f15723dfa141c5d911d107a609985a88283010c0a0937082f34d347c141418096100c0ff930725be17e402f820f104e2c5414c934d077e3c7441740ad804e01f40b182968143092c0ff80270092002c2fc92df07be4c1c4c08401026602842d087570c5e18742cc859308760b0c13e8557015a0c2c66e40f1a2d2459c26a811e80eb0efc26a817a80e31b44442404b80ea4374025805f0086083c8c493708097010c025805f1fe2100c078814108023ad475d80710b86176478441418282121c2be414180be3fc42fc8eb501e213840a0908925c905062088ff080970ff402540f1845e15da050c07b01b901c60788eb4809707fc1f14043813e016c013840323ca02840a084011302017c10784bf03d223f414182810086012c0058907081e01ec0b8817900e2166423c84d90d6e047a038c0df055a0464038440f8806009c05081410802260447e809f23ca017c25f81fb03d20a0c14088ed0086012c00583fd03a60834536890709e22cac0bc849d14d202b43b98b8b081e2e92534c20d08761884319841f210e142c5298a650a6a29a2595c12316564362536cba3170e170c5ad8a6d0a2a2d72313c5c30bb23d82021c02700863364107861b0c4e142c2cb8b9e91db02840a0805f097e23f414181e903f6083c1fe8027130210048f2809f173623b4025800b172e1dcc86c80ad08761884319850b0b2e3eba47ec0a10282017c25f81d307fa009c20091e5080601f4091813311fa300c95d8b2b965645f45c94c0397462e1c2e18b5316b713c49978b80897f083c1fe8027130247942018051097e2cd6013807d02c60a3a483d373026605e426c85a101ba187434691a1210e1c9a47ecb9717364aea25fc24b0a5212fc0138981049623b65cb88ec8b43037406b810b062d12fe2d090550c4618d428484be91db2e6c82a4141a1ba05022d0c61b0c4e198425f41418142050475a8b5b1d7515de2fe8182897f142c29941418142479404f802708060ff403e805f041e12fc2bb81d303f607a486e81408aef009c03e805105260a3c2bb85fd23fd15de013807d00a215dc14744bf880212fc93e8dfa897f3c047748f051df60dc6253840e84930e2418e4141841e048c75d8ff11d6a09247508b351666)))) (q (q (q (ReplayFast.packedGroup 6 0x2c8b84a2f945e28c45198705152528c637586f9146128be5468a2f0dde2a3a496c21b125941662148854a067041c936502b84363d927ffd1571af93fde21480c71186293a7fac04300053fc65268a4b088a295252ec64d216e1432007c00b001e0132463ca5d118d0036008800d00992ade109821b1ea1291e44e8a41948e290455b8ff0948f1bc437c86eb148d2ade38586f5156d3fc637886e914852ade3808ab69fd71ba43798a3a9f970b6431b843c9ec30a0417f93669187230c694c4ed09e234a20aac4ab02a93d7624f937e9e8b1ad48e04f07820a4e12782c23914dd345e09f859299bb370420648f9817e1e2a479c13723d51cd626791628e471adc7dd44e7821e4b3a0e4c1c909ce149a359c04300a9154639185510cf5077e15a873503bd15362a686790d02187c1678524864b1acc19288f911e60c8c47a48f9866a0ca447c4a4999ba292451c86f9154133de10e8f6294931bdc3878a4899bb1c2c38486f1147933666a880ed19ed2f16870886697871ba44284bb780f22212344c2e120b1185634486151a291a2607c80f51ae50c36344830c971f1ad47dd4423884602a40454b298fd21f7c13587d895ff2d6c00f836c8d1f2bfc5ba436d973a0db45c78b7b173a0db43478b5b165201725c7c68f16b64a5458a4b2981de041c5948cd9171d2d763858148962b0a9c15283b3045e0d92347c68f15de2d6c3118637239a489c08a842d16a60a944108b7a95ff47cc567468f854a42645798b070d1e48ac587468fa1320a945798b070d1e2c4c575c5d908191a3e5ad90990456100c5758b9f158a008483482450bce0efc3474af3845607cc27f81b486db2e741b6840d0b6e2c5457985df0bba2d745db84ff21322c4c8d3924315fd2ede16b82cb04163c1c5834b5d881a2bcc2ee85df173a0db458a85b71e0a017c02d820f1a2e165435b8ba895e72e741b6840d162a2edc5e18b5d09fe4a84579805f041e46525aec2a7162a2d6c16b82cb054a082c5df8f070bb22bcc5e2805f041e33745d686b7076e0d9a58acb1516ba3d145db83fb17852ede5ad86230c6e171c9218bc5176e3d2e35a84d5085611f27a2cb1516ba172c1fd8ba296bb101c1f2911305960b5c1018b5d0fc13c7636090f2962b2c5492383ff15b92b460ec81d715a13c1e15482a5003608dc0d94f0589fe2e5a713c115253d337610b8b7499b30434162436d973a336416b82d505960b6478285a106da389c02f436d99b22d6c152823519ba0db45d08f07235a2eda783d259172d3c1666c8b7505ae0b5416582d91a2e017c2d04cd996b6451c59b8b8119b22c5c5ba8f05171d336600b8cd89e0b0094838932917460ffc5c84ead808600fa71ec2a7054a08b471e4823906e208c19688829ccf04248834e639066207c19088449ca314d42a087e6975f097c1474b5d96ba2eba71ec3b306c938ae117924886db0a9c15286c102320db2713cb7504262d4a6fdcba3048e2c5a695c0f51671345e5d0821716f5337611a84ff2275336601390e49963005c31a862305520a9411981bb036607e42824c19802e4cd260ac21116f5300e15382a517ff2074418832d10a12d7656a81d516b92fe619c832713d508a631a862305520a94114801b173614140dd4b9b8452006c5cd4be384422e725d2c229120d2cde00b8b3697430b5416582d905ae16825cfc22b120d2e6e0f9845c9727111c205490783e2241a4adc95b22892d6e93e8b38968702c43cb4b3785520aac8b64b3582220b12597c83710460c844244b2b847201b258acad10b962b9a1b1c22f03e613fc183836303692c469e48caa8b5316a469243b1876219f2069d3230086034c86e8c2a81a734d402180d29607083496083cb036d2bc608891f70016035c06d838922f12b26087929e94db4c9462d4a69a64a314a533d3251899296634a8be293030bec9b6457d8afa010c64789850afa3ad243dc5fd0aed15f6889927d0a9d15de35a8594869303dc158821f0691153e0218c60897f130c845444f8fe64b343c7437987ca1e521b8c6951eb90bbe116810f00d50a7634f847284f71a7c89a425388521e5a0e8c45d045648c20afc0ef24d903c623c8598815b163c24140a5814a1102050ca63085e2962021c0f10e720fdc07881f1003202840218027080635b405683fd09ed02b620180a100862c3c58880f123ce009c1bc8981015a4152078c0f10142100c78d40a183a21ce405080f102be10040e8914716920fdc1298f1126f23c52129cf471eae38f49c58f5083a30fdc0af825323ce02e41fe80af03e200648f28027130210040508043080613dc13d80ad14ce074457e8afb20a907462de934d081249846c0849d097e180c8d140ad83e2479c8f2802703a2092c2a780ac84f735ac6af92911af9094e078804304a60fdc69042538802010c69280a126f234a20afc3f701e20dc40af87391d46094c9928e3684a710049008ac882bf0dc407882530e7210042de815e84a70dc4078873901423c620afc40924c2130475340f18142100c078801704a610048a392b916920fdc0af827b1f023e947d68e5301da4e1213dd0332086412c9c58e9482bf03c41298b49002e4ae4200840302be09ec248887a84f715b410f8f7b074a39120afc57701e2057c1fe8017004e13dc13d806882bf03c41298b49228e009c00b80a1220e) (ReplayFast.packedGroup 6 0x120649690a486174a9c018835906b61204693835700320c2c187c1e5036d0c2e018835906b60d2c1528663241a058c1d39055076e4e1c171d37d0cc2199c1858b2d18120c3c171462180620ecc06044698c421eca1bac0ed01d235e2187c30f06ea03243da86ff0f750dd642086ff106d0c3e3e586ff0fa50b8e3dc883f01921f420f4c03106b60d5c2cd403185f607a401892cd03ca030a018c76305f64724018419f86ea0c3a018d14910de0bec01881e905b60f040b4816f2292120443387c905f600c40f482db07861b9c1e0816322f24524234819f126228741ba80c906661a14865874d0efa0afc31d87d4833f1f2423482fb006207a416d83c30dce0f040b1816f05c645e48a482a50c7a1aa43a7853f0ed60ccc7b181d703b63cbc65582f30032067a3b5d14905f64dbc50d474f8dce11a431e874f0ede1dac41a87d586664c32354c927129a0dd406483330d0a1aa498647c9806207a417d82db078205a48a487b280fb009c03e47438f761ef437487b88ad315043a741e983d200c48a48569078e05a43d9456985f60a942b482df21ce030232ac52d0a4e14ca0f4c2fb03d219521c9c4a721c5067e06f8981259a03641c981e3033e01b232ac0df0ad20e0c8bc80d901be2604966916d03c518868be886e8ad704147bb448b82023d8a244ce850cda3a2a185c30b09161f5424487c8891b3e0c7bd84ad1eed122e245848d10f115a617d91910a8d072e1c081cb0a8d0e4e17d8aa483df0bec0f4408b8dfe2482018c2fb0062030a020c6ff1f0500c60f782fb057e1884045865500624b34022804101820eac554819f833e00520f7c2fb03de030213ec0430d6633b20f7d17902c605a406c41e982de03020dbc181036d078e3a181e3020607a20f1c74319b1073e402832f107d07362be8c66835b15f46864031a1ae00c432a828d05160bec966912720ba030a0a1cd5302063fba018d2cd21ae192c0f18143039a25f48c2803102de243a018d0d70c36192c15282fb039a050c0f1891b075607bc018800f018500c6152917903c6435c30d86510c9619540a181cd1236058c1d58547006207bc1df841b12fa461406a81cf035a09f4126859500aa0e4a0d6c181052606b400a41cf854a45e486b861b0caa192c4be914903c6050c0e6891b02c603541d5854703de0efc20d861f0396073c893822b0ad615a248dc97d230a243e30a87b08287078c8bc82fb039a25f44c0918502de02f402181f1001e050c06b80e30f6115ae8c28663006201548bd8d011aa603cc4814569839a16d48c283930ad2151c01880548ad330445fe8c0d24522fba1c9cd011b0636141c9892e839b07cc2b58569035e0734149430b910a21c424787ca81c7038c1858d0081c7038c73480fb1c5d038e07780e31da9239627f856a91c72424485890f0de23eca0f1c52d05fa078a470c8e51236238429a88e29237150448d48e591ca247c29b891c82870e0c0a141e385f64dbc0f141cf8cca073c2a38527075600b494246638cc60e142a34aa78de61bfc55741e385f6030c17d82bf0c36078c14592cd25fa06042a383ab0181078e59292cd154e0a4c0f181af24ce2ab2592caad154e0a140e68b250a82394629c888e964b39443f441cd870219940e68546912314dc448414381b6050a556c1e321ae19544454aa7a59a07c48ea92cd03520a340f182fb054a0eac5588b2483c74b3417d8aa703c62ab41d5910d2323186c15f4aad954e4b340f891d4954f2a9c9064743820203ac3a14aa985f60a9415f80c30c3641540c092fc954f4b341d584eb05f62a9c1458aa89557218429f87e095530afc30d854703024bf40614aa782d2058c1d584eb259a45e417d852f0cca151c0e68181039e0a4c0d6801501b22a9615f8621011525d65568aab0dda2a52297c9750a5e2aa45528aa6a31303fc8aac21f0d3e45528bec46910cd45ee0018d7284970dfc18b40318062092c03e517985f60dfc15f861d062d45c61ea843e92331a7c0828918a2db006c0335169895201c28b3c67920fe19142c951638256480a36bd2070eda122c20546a783461a9a1d1c6d70745113621b84a9089913e607684f896d30c0c5b45143a3ea1dba780ce8f02563682500ca01064228ea754cea922863c028aacae107da11ba26ec72509b92a9629b897692f704ac0928e8c92eb455455289750a6225ea552c53f0a722a928aac5410a6a14ec4b9514389da13c4755513f85b60b34101513b81c61de2468c8cf115615044684155825605524c8c08301d6024a4c6c08301d2024a19fc08326fe009490d433b8842036a19bc33706760d1c1a089f286770cdc4d0834513190cde19d833f066e2642354c74921951a9e17c93048c271a9c30986a8a21b0a9417c82e493cb1c4c3b8433186860cc44f250f9890e4382852d0a51e1527b6191833d066a27b2520c1d503b63c5a367c6cf14813fae37a8fea99ef084c67b50f3829e15f230bc4bb0c2d154618185509c7b045471e4229a13208a2186c37706190c1e115830685eb0bd498440a98152478a5a2cb5b16892fc61b68bf0a1431cac8504037a32200da86dc247101d43660598452a16f431424d50ad87b64c5a84ed05b048a2eaa84dd0991d59422e5c78f82a113075453a5071846e165a834c56d24a9417e107939095270f8430093ac94671a5434f8f829463)) (q (ReplayFast.packedGroup 6 0x17ae57f8ba08aa72dc49c68b58891307bc5d1413d8aa60fdc09e446992aa25c437787010e0e2a8221dcbfb26422f4a0b1caa712e904f65ba82d705aa07bc12e85530c62188c16582d9027a058c2968dfb0bd6122421d85fb0dbe19ec2348c1a891307bc09e81631bf60b5c16a825d0912154c1f88b808bd707bc0b193911745122628a881288d3122420c8811102e1bcc40c43a78ada174209ecb170aa607bc87785f70a222e740f785b71746091c09e41638aa6058c3008b9682c717ac16b82d503de09742a982cb0e3e1d3c305846907b60f0c3a6816315ce091c1d341638c4618c4362916b02c6306a3a7c5f7172d11a62a9871f083217ac0f7860b07b615743a6846915c645ac6094469959e0b6431b843f22d61ff4234936904662db23a6cac7163645121d3cae315d218c431182d505962b4c1e186c5074d1c7e0f782d505ae09742c6880c8bd717ac5cb45ef8c460b2c33e45eb83de163416a855305ae09741f0880c8b1b37ec5ba448993a6261c4ea858d0a6227420b1c163179911a602f8b0e874f0e6434b89c886af0a9c1528943065a252a171c2a7054a252415382a5064e0ce44a041ef88d20e9c0f7862305ae0b2c1718bf106ae17cc2f7820b0cf6305c6058bc103b619b43f542e385c617cc3b781ef0596188c17185f10cf60e9c2f586350c620b5c71e82290d8a082428384890e9a13bc38f8b7116b21a5c3f6474d854e0a94412883910022234445828b065a1dac425471f854e0a9429f84ef107e20ac44c832d16b112261528c0f17963c5c34b87ed105a063c44642e383de2e5c1d38acf0bd60e9c17181ef16ea184416582d704160a9c15281db0fae1f6c3ee84890e9a08cc7bb8321065a1f7c38f87ec8e9b18d431185070f6a2d82244c1db0c6a188c5ad874f054e1f7415287db0c62188c00d80cb21ea1b2c3f6832d16f50b8e1d381ef0bd617bc3a682cb05ae082c31a862305c61224968850716ae2b443dac4ef0fc912267b986310c460b5416582a7054a0f0c3628bad0d2e068460142e38596188c33d82d7041618c416a82a505c64b441e186c50912076c3f587db0fbe1fb419c876b8e023e0a171c6350c460b8c3a7c50709da1f923a6c5eb0bde0b2c16b83a703de082c31a8623177e1d3496882e30a0e3c5c27a87e48e9b18c431186c50ed51226574816315a50e9e0f786350c460b2c3a783a70be617942f78bc1177e19ec3a68f72874f1d3c0f784890f6a1d3c2448bf10c6a07bc16b85eb166e149c31182cb17662fb42f88ba50cf6141c5b084ef074d1ed63da8bf0874f221c400888b051214e41d3474f83de1d3c3e387c98aea108a3e3cbf1170e1ed69878b968edf2d6c5c3474f84c218d40f782d70bd62cdc2938623059617942f791070cf614143b782050e9e045408d810f0f6a0e9c5cb47b5972e441c06f81d716662d8c8908b268e9f098416582d7040a188c33d863105aa0f0c362876b074e075c3a7816316b11dbe31182610c620b541658cb107861b145bd816317511dae13082cb05aa0f0c6078163179517ae2f58b8703de2e5c987836c8e9f303c0eb8b708e9b19b428284ed111517ae2f285eb173a43ac577466389da2e5a2f5c5f316e9154e9db8b86891315d42f3836d176511a62ba85e508470db45c343a78fd61f9c29887e486b325dc4b789790de61b4a1abc36d15b2179457142e394820b5c16a82cb05b22b7c0eb8aca83df16dc20685eb170d06de08a823c834320b4190884082c70e6460140c98042456c5c983d0811728d43808a94808b220444186e9110900c695381ef00620d641ad848308520a9417d803106960d649068163074e011485581b1036e07bc1d983b706ae4b7497a835b034203247b984691776351c179804d05c6244404585531faa19b43dc42e381d2036472c41a1854a0bec018834b06b248340b183a7008a42ac0d081b1036e07bc17192f512cd0b8e33382f3002a036421140c980620d5c3a68031008a06dc0f7920d076e0bec85581b125ea0e9c0b1835906960d6c23482e301921eca171c2a5009a003c01582f301aa198c17140c98f8e21ac43688350192154c06c84888e9b09bc3fd474984de3f52354c6850a8209bc40246859ca2224a31dc90b11be1504484408b81162494381891e81171c2404546218b32031a2bfc6e90fdd109e8cb850c861f34dc7b482131e250c2e1c286e0808b4a9c0188357008a349c32b830b05f60a940f480c1074e109c82a41e980320c3a022c2fb018200c41ac835b02de11a4022419fa14a085468d404580620ecc0f4819f0616011469b80cb0afd0116018804506ae1fe20f4c30b03d200c4906816f06b20d6c2348fa28aff3da410a8f12833f07bc0cf454787060e0403e419f80620d5c3fd803106b20d6c23481b7008a0c2c0f4803106b20d6c42c87b110c6067c0b185470afe21a22a3c30b03d203d4779419f86960c7c0cf857f1f45067e44588390f9a1bfc31e8685033e1d243ea41b78c9600c417d86a90cf9011e1fc83e6808b01140f7804706163da417d8620808f00c41ac835b08d1011617d80c3006248341d3816302de1d341ab835906960d6c02380450c762cf40db80d50cc60b8c2a3463b80620d5c90692dd02de0c2c0f4835906b61fec2348ab70c751d3601882fb0d530edc060463b9aea085469141e18dd20782185c1ef0615) (ReplayFast.packedGroup 6 0x18c45ba8e3d0c4647cc00b90f50d9618d40c6850d17e20a940f78f7716c22f9c15884f50d3e281a0f7cb7523e62fc43188e3d0c46005c87a86cb0c6a06342868b370c4618dc21682d90886022c0c881ef17f62d947bd84b3020a45520f7c43717a62f1c0e8c4a708aa0414236419194ee29f42bc8a78831b2dd45cf822917e217ac5ba801f15f5058e5ba83f100860fd45908be122ae301209ecb5b027a058c5f583f117ad058e09e8b5b02c606340c883f517c106465ad813d02c60fc40c6cafb166e2f3a0b1c13d16b6058c5fa83fb179d058e0b18b7505b2010c16a814b054e0aac06e83f5164244ec5984163827a2d141f88b3e827b2ce49ad8b9081a7020c81c4073a61e01ca05ec3e12785022e0b180d3011615d41b6813d172d022e05e808b173a08545a940bd831a02f209ec5f7170d02f6045813d032202f4045820f05ae0b5416582a905b20a940f7855503a206ea0f7c08b041e0b5c16a82cb05520b6415281b303a3006c2d040bd817a022c10782d70596082c0e841918116083c00c845d03f22e5c069c0d3031b15d41b68163170e17945d183f107ee2e048418b1681a702f45ba80d3011604f610d8b9c81a714b416b82d505960b64069813d0b42022c05e820f05ae0b2c8cc820b03a22d4a0b1c0bd16e904f60698b5321322bba069c0d30aea0db40b1813d170d058e05e808b182a2dd209ec0d31742389c29682cb01a617ec16a86310bca1b7c05e808b041e0b5c12b90ef030e081415382a507920d9c2c5813d07ee163209ec2a50aa606340c8893c81a72e7405e808b042a2dd205ec13d15de022c06985ff17c6034c2ff8b9d01a6181c2ff86310c4607bc36181ef01a617fc302808b041e2d4c48381d1051a034c156808b041e17fc3038163054e0a941b2847901a617cc31886050596188c303867b05aa1b7c16c80bd159e2ea459c80b100f21e8a0f7c13d01a617fc302808b041e0a9c1528b5303a20a341b38aef04462dea0e8c6350c460a9428281b4827b034c30282cb0c46181c33d85f321de17fc045820f0c6a0b5c8cc87390412141c09e8f17082e14ca09ec0d30c0a2e5c06986050116083c39c813d0cc617fc31186350a0e0b5c16591990412181c33d82d50c6217cc36f90ef054a14cc20c81d103b2062c5748a0913fe1bcc50241d1811604f410f80d30c0a083c39c86630bfe188c31a850705ae0b2c8cc82090c0e19ec16a86310be61b7c8778261054e0a944bb894f128e25cc4bc896f05da0d6418683770b4e1bcc3a5893f0ea20a141cf8956827b034c30285ff0c4618d439c85070116083c16b82cb23320824303867b05aa18c42f986df21de2b8c3da8c0b182e076429984f112ee10644bc86f312dd034e3e480d3011604f40e88b870c4618d42838bf1041e18c431b8b5b1c7a45cc331842d0d9607bc10f8b7a83df2d645b1869f151107460698b5301162fc41108aee827b2e1c3018bf10116083c5ad816316b6180c2f680d30116083c00f81d1027a45cc10f8b6316da48a45b841d195da087c57a41638766074209ecb5b1c7a05e45e640d3970e0b5c16a82cb05b208a457f85a0811707bc09e84890116010c069836d0516058c5f88f770bf208bc8778bed0ace0f9c82b827e851704f4069828b0bfe2e72145c56704fe07bc16b86350a560a2c09e80d306da022c021848917e217e41158bed07ce415a145c31f027a034c1b6808b00861d3c24481ef0c6a0b5c16585670a5609fc23486050bfe0ab4605820916d6076428a82e3127625fc14583568acf0ff404542ad8c62188c2ff86070d8909fe069836d027a2f3c2ff8bde83a318c431182a7054a0d9c1b281190d85034e069813d03a2181430184890d4a2fdc8278b6081a704f40e886051736122404580d30c0616dc00f8afb162610044748b0083a3022c1fb857503de022c09e81d104fe0ff48778043091218d4318862305aa14141f384010dca198c5358a650b4e27420e8c575027a12240f785b70c62188c15382a502c6182430581d116b638f48b983bf0d961d845bd41d18ada027c83d8b0681a7034c5a2416387ee022e244813d03de18d4318862305aa0b2c15684690c0a17fc30390ef0dbe19ec04589072332141c3b5874d0cc626e44de89bb0b4e1bd44c482851339022e234813d0bfe2e7409e84690c0a16dc331808b0d221622045c13d08d218140e885ff0c4618d428386630912181c0f783f10e9a0a2414582cb0cf60b5431886df05ae022c9e88655172d022e2b3816301151d369c88c0e83a304f41448469055a181400c81d08aa70b2c311867b127e27144ee89df13b61bd429c8c0e855b154c5c3813d0bfe0ab43a6876b80062c323a6c13d0c0a0ab43a6809f160d11a62a98b86855b154c09e82ad0c0a2e1a156c1ef21de04f431a862305ae0b2c305867b0ed6061c213820908d217fc1188bed09e20ab2234c2d705961dac0c382090c46182c33d82d50c6207bc36f90ef091204f42db86090f8e13c429982ad27221064145822d0e9e305c36281d908d11f1e7698c0a8ed704f43b587b50e9a1ce478b47b58e722daa3b5c5ff21322d823a7cad90bfe2b8a3a6c4890b6e4ef2305c489027a181c2fe8bed27222fc22a9c489027a16dc1b6860b0452154c301871f89224e4478b455396b608a471e836d0ada1c7c27a85528e3f160c1b6460b827a))) (q (q (ReplayFast.packedGroup 6 0x1b0420685b7174e166220bd24721ee3dec15a8f8285c7040c20b80e9063a0b8c627444982ee4ee41afd0d501850b8e22480f501d238a4269810101be0fc417183e115260fd41f9841b0c0a3d5485d8771098e3a647358e911cc212a410d87ff06be2eda263c3e1083618141fa90eb1caa396c7b98443886e12a436880a085c703d40748e290892037c28282e3003e110c7aa869120d23d3c72e444387ee141a171c0e908920fcc28283f10aea01bc00184c705c613b422142e385c639748e38e548a0f13b46cf450581d20fd4729446b8902017a224c0f501d238a408080df089211ac1f885051cea0fcc8ab8e8e8a0b0fc426983f51eaa1b0435a90bb1cd239947358f830cda420c2e08f630bfe0fcc54c84a91ef5131e73890831cb511ae18e80f501d238a406f846b152e117462d446b89a60f8454983f507e6106c2fb8f551d2e3a54747877122d1112618e80f501d238a423584488913075c476446b89a60fdc61c8da108d30f842fb841a88930fc4074844907ee365a224c0e908920fdc6cf4449820203a407a8e2908920fdc6d0935d07ea36748e38da2889b19b4226445d8d823d52224c3f71b29110e0748e4e863b4a2c18e443b90ae1114430442d803e3dfa18ed145063a03a4724802307ee0fc46cb441781d2392a1c1d2471d050c76074831d07050f1698785c30bb23dfc7358f83174e2e3a18ec05f020203a407a8e29078a105c06f8e431c8a083c18e8003248e027c2008e8e884701bc001431d816a49c436083b324d245dc18e8387051d105e130927f082e0b5c6d14417880e39ac01f924726ba3a421e2c0b501d2456c2018d90873f03a41c1c1031c950dde35b85f50b290d9e16882cd0295084e109805e86cb041434f847107da16021acc4550d2a4742067c08308b6033a1abc2db059a082a186cba725d10bb61c1814a831715b40c542e38436418a16cc2151ec50b5e010931c858b0bfc0e182028427086c75e82c50426083c74d82d709fe3aec92c8eb505b2445463042d989fe3afc13082d907ee4a1c6d342d99d763afc2e284eb07ba3acc9608515237e150c2a28669088a1aa420c887c85af0b141098e9b09fe3aec92c8eb5042e3ac410785e525d24332162c217041e0b1486642d5a35a3bda162c29b1d610ad62638ca8855b00848c942a9803207e496540a381460302153c5e70821062e2dc9236806f02d404c818b006d0a9629b840c851b0c0c33d428b871a429a142c64106720ad213fc64b236102ae0558f28845325b428486450e5108263b88598840b005c0f7c1ff2595064608d90be82e7046c94f40c587da127c2354063827a018c0f7820516ea0314031813d0c460b2c31b82d9054a082471e80c3085605cc3da8f7f016a0ac445d41738c4618dc5ba8191041210ac16582d9018a04f4061808b07e608a40b9841b132e155c0b1422996ea064406292270462022c3118e3d0c62135c110c6c70b3108260c881ef027a188c165863705b20fcc7e58b01018610ac05a88c9086e0fc457b40c5827a07bc03180c5040b2b8c3478ac4818b0b6409e82cb018a188c31b842b016a1e5a0f7c1ef1a5601720f7c191027a2dd4045820500aa07bc29684d3258d07be1028b7503de0644311863708560b2c09e805b01160154296867f258e0824030820f07ea14b404582d705aa097c877829502da245448b8535122508265ba80df162a0b140f1420587ee06420f7c19116ea0fdc001419180c6108a0b9cb7500c604f404586350c460b5c16582a50e7238f4285820902c6302c3da92811efd058e1188596829b14ec430406396ea07bc09e814d05960b5c16c82d500c62b7c39c82090cc618d431185750a1a022c31b867f018610ac92d852f22e2234453b8449150d053609e8b7503de1ce416580630cc618d431185750a1a18dc16c80c3085602d4466406382c62dd40f783f10c6a188c2ba87390a1a04f431b82d900c62b5456584f5087e10ac53b843707e62b72031c16316ea07bc04583f105ae0b6409e8221006618d431185750e7214341658637018610ac0a6806302e608b405a88cd119e15ec4574173816a0812031c08b0aea18c431182d50596492c1f9806309a219f437086c5078a02d446a86cf169e301c8ef8b2280c70b6431b808b07e210fc31182cb0836197c872847f0abe19f423e80630e3a0a620a6c2d505b20fcc71e8191166a045c269814d02e5064616c8637087e15d404586310c460b543658205032210ec11484d7077e0fd48d242298c460b2c33e8a3308922a42110c3f702c508162ba808b0c62188c36588cd119e15e446941ef96ea027c5774163970e2dd45ad801f15de18d4311857516ea2d6c114850d1c7a0a945a98b7b09ea0ac4412413d82c6108c5ba80430aea000c5778163027a16745ba86350c460b5c5d291f3166e14342959199041e07bc16a859d05ae010c12f808b0c460b2c0ff85630cfa2eac3b74163827a2dd4021816307e2081458b822125862e02110c055160d081609e816316ea47cc8cc820f03df2e749c88b9682c72dd409e859d01160b5c16a862b07c207fc20d83f120e644f414b87250bdd04f60b1836d027a2e1a0c6c52d00a904f61f9813c82c704f41f9876f16ea007c5778b75174a005c87a86230c6e10b431a85750a1a2d4c27a8868827b04f40b18b75031a2bbc00f8422831b) (ReplayFast.packedGroup 6 0x416a20fc0e900b90f662ee85cb20a10f5e2b685730b050e8e08a8066819f03ac067439f85a2430a1c8c9a9134e11144d842e7a5ea0a62165c42908490afe085813701b10aae27f8d3a84530aac04492ac83570b3c15f92b0826304c45b94047887a0fe421f4009803213fc2c58047258e0022071c5d91ee50026004801909fe0faa023c009003213fc20a83ea8013162c00d81ab0012011c11482cb072213fc07182e687231adc267871b07210b2e2c581ab0452011c165871b00390e46090863b0bd603dc2c642cb8596011c24e800900361a441c8839f1aca43a46b3439f8b1606ac11484fd09fe0fc41fa852305cd0e461658229001200640d584ff0b1646b4173851107220fec1fa8cbb252e3fe21c8c2cb001213f427f852307e23e4a173d167163d0b2e2c5864d0b2213fc0d580470452217c3f085d90bba1504430871b01360a647b94229808e12742058047003613fc348822905960b9c1f98d6885cf12749e342cb8452002427f83f3204108a6023849d0012006400d84ff0d220b2c1c8822905ce40dc1f8932120090b9e24e91ad059735cc8748d7a808f002400d84ff0b16011c16582e6872340848148103263d0b9e173841b1ad10b9e20d82e686e735a4173d1ad20410b2e02380090036002c27f82cb248635cc02e80df0c2a46f41cf42cb859635cc81b805d02023fbc20586b7095a4102165d1ad265235ea114ccc9235a30c20d8c6650cc22c7a04dc71d0519011e00481b109fe1644326858b0852026c330867f22ce4c0c16882cb0d6e1aac956804704523ddc4d289f7066a288a114c00b07e60fc42208424808f162c02380090852026c981864d09fe19fc17391670dce08a435b83730012006c21481b10b2226944fb8a23117e0cd4047805d1aa10dce5298a4d14ae288c2e185dd097612841b983a2813700240d5858b0135038e27e84ff0f0d026e214895d14a6150452a401d8fc218d442f40098b1606ac292839100122c7c27e84ff0f0e18ac2c581ab0a4a0e440048b1f01c6006427e84ff083e026c29340098722038c21885250d6a1b040238019003613fc00483f307f2125c1ec8ced186203246ae4009803a00241c880e30a4a006427f83d7083f0fec8cf809b8d12112a00ec39101c6149435a86c1008e006400d84ff07b2188a004c39101c610c429286b50d82011c27f85910b16002400c801b030e188c00e805d1c8210ec2f7841f1c062f6c04d441fa48a008c460803887b30174720885910ca1bcc430400981c610c429286ad0d6a006400d800909fe0f641f886670f924ab420f847f01be125c02e8d7b1b0e182e254840a892f38349458cbe887710ec24b89b70de226d22f7cc31195e015410b8ca281c71ad427f858b22ce162c27f84fd03561ad429285ef0c16038c23a86ad0c622c7a31ac54110c118c6332800b09fa13fc31584250f924ab2315c3d724721102305c78720fe2c7a2f7c47508f2149400d84ff0bde34ec07489028bdf002c2f740e388f2149435a86c1008e06ac00d800b09fe162c1f884d307ea4b0483f8b1f0bde038c47145ef88f21b048ec443187ee1ad427f907f0a4a1ab436080190356006c005864d0b16100c20083fd25821f2458f84310d9a11d42f789050c16188e6ae8d7b086e188a305c0e9020203d49b98ed48c133e0c10b8f72886313fc00c801b0016182495684250862182c311cd5d248a30c2305c05d01be3ccc99f847e8c132fbc608934d1819149627f80192551126602a8dee892f1bdc38489c2887726fc4e086f313650e4635a84ff0b16459a192c8030fae09a43f8425b8732267a023c43b036200640d584fd09fe16442c5804704b60fec1fa83e684b71a2c00d800b04b61dc41c886e523421adc35a871501ba149408f81e3064a238424b8d52808f0fcc02344978d6a1adc345801b00160e448d080dd03c6017221dc43b036206ac27e84ff0b22162c304443b87fe125c27f825b093210ec42c425b8e2642e4166825a8c131a2c00d800b030e18244f2877107221b948d086e70d6e1ad438a80dd0a4a047c0f18b1f0c4518260c383fb0c121b9c35b86db0e2616cc305462392160c940a488f68c172c7c0c38757103e20cc43087f906520522304c68b0c121d4c18582db059a149c85c8b1f103e20cc43088450ff2217c1948b5c8c1348b41ff86de8a4b0b6c36d85248be73bb40848d6e85170c1414545ef88f6461a2f6c3950b6e09cc59445eb957e16340828d108b4f194c39b45a183ea0064028800d05f606ca2c6c58d01ea03e46a8458d957e342a2c4c37f07850b1614082c48af71cbc3ac436186c21a9a143c2ff050e0f0a2bcc16922090f0617f8287078115de39885948aa3191c2a845678c920a320efc0e919f9063e321818f03bd15568648b468aa708b48cc45438bea15da283c45b1cb512061079199033f067c2408d3c833f12040cf450588b64dd2145c1c305150c7654c8a9b0e0228da171c4d50c061cb2074c31d01d20b8c627441789aa4be21e2c64925a50b8e1e280e905c639221e2c50501ea03a4714839f0202010c7fa850700aa0f1420b4507a6ba0dbc2db85fd248e43dc749450581ea03a471485050a0e04041cf854321d63dfc35c83b7248e3a3c20685b70b961cd474a4543a1d64ddc74b45098b8e3dca282c10101d214141cf450781d2390a282ce45098f)) (q (ReplayFast.packedGroup 6 0x326a3d8c1c1000e04448e783cd0c96451c1ff802524c200f6649803d0e351cbe0e0800724021cba39ac00b23ed1cbe012872f0e6a4514652473585ae420c66d83ff248e3342397c025245e45143e940a991e6132409b80d9015242da37dc03f1c2507060e08007079a192c5a48509a486376a274c3ff1bd90e0e93c80fc83830f34325874d000e399c02cd2431921001e889800700b20f341c1864a800f49f402c8407079a03f439a80072226045c9259147079a30fc39784e8800f1cd41e680fd00b2045c8c2850903821bec3d880070992452a003c7b501064c8c0038f588f6301641e680fd228e1cd492581170f6a101c1ff8f7b0e5f03ac39746fb8a1201641e680fd228e1bec2848059079a03f48a38735022e1ed48c28083038216741ff800719011cd6203873500b20f3407e9147038214242ba91130e9d1d6601f8dd28e6b1cd43a6c0252289001e003840c8e6b01641e680fd228e07046444509a4fa0f3407e81c100b2101c39a874d1ec61424713873c8a13016408b81c10f6a14223a6d24b244e3dfa39ac3cd0e6a03f239ec03f1be11cd60758059022e451c20383cd0e5f0f943d845099ede3dac1ff8f45081a14247b8466580460f3489880fc8a37046c88341c18eb248bc0e04383a28e313a0e0c261080e070401f81c100b2451c3e882d71bc1070602c81c10802451c88992471925070602c8117228e07049bb87c88383009413091450f8d05fe2748c4282fb0454595412d802e04b202cc3cd00b2192a096d335023a019a02cc0590e72490c39a838280b3490c1c1805926463a242018d9b0dae0ffc7414059a4860e0c02c93230a36444c3978ccd0806311a02cc383264610341c192430a36020c1308f13000f00949878059000e481c82d924f02fe05f409681c08a3715d49918665245e1d347ec41c183821cf428d47dba24e13da1c1d2431f4642641c147d787ce1f821c1c407079a0e0c21492432506005c8f992b91d0e3d4404b8f7e8e8f033c41784f887070e0c3a392431cb11d1e3ea8f6887071f5c3a383830802490c3ee8d9a8707490c1c147478fb6100492180830fba384c6e38e27220e37dc06f87468fbb420c1ff8fa48fb71f6c9238f9e8fb7101c9bf80cf09f2128487083b71ef51f5e2148407079a4a0a3ead37f019e13e425c8f63076e3dca3e9d3230f0e329a3e8d22f192d1f267a28de48f8f30fc6448c4f210632641ff8c930f6b04bc903478787fe1b5c650476f87fe3daa3b5c6d7004a457492c8fd307fe3f623acc3cd0c951d466f88c4b20de37323a7c03f18811d361ff86d71fa51d2e9218f688e6f474c64c41cb8b8e172c7b94011802200a40e581b28e6b48bc7b4472f8086376a38ed1571a491c6e1ff8f1486f302fc05b83788dc3153c7b9839b1ec51b7e2a383c08db319c41e746d59bbe010c7b646cf84aa16d2032c22d021e0192365c4071d5a3782362d3231f4919f61f3885a8ccb101c01f8e13245e37aa331d1f31a75192e93e80fc8a9f0e5c89b454b9a8e172c6bb40fd81fa3aca16ac6d909b503f607e854f013e198a0e6c25f05c200c495840fd8a96101c2a7864b0cca153c07e84c70a9e192c07e81cd0d6608bc33e85e7081a176497682d48d87185c77b467d8a9e192c07e81cd0d6610342e1867c839b152c0e685e708223c32325cebd01fa153c263864a8d53102c24e84c48cb308d4949464ba35a192a07ec6590a96101c2a786a501fa19966388ead000503f633286a90d6608ac07e8b8f081a176476040fd8086017407e86c3020e3ada361c3ff0dae3dea354c6650d66017420685c302023b620e6c54b080e07346398c3b0d4f4b0c02a46a584263aba33ed1ad1de9153e2a78d068ccf0e6442641e983e2010c11585f909fe4d2414981e920c11966352854f0a96341c32c86a70cce010c359867d00051a9e50b8e9e8d4b153c683868f24de084c7b146a3942e3d8a347c2131d390da695a83688cfb49bc02f922b081a3b6410785d92115196632c867d00861acc915805d01fa2af436b83ff24de3dea33ec54b0ccf49bc63246599d3e1394752454f8cce153c2a58eb30e72318400b91f300d2083c75e8da70cb23afc2488e9a8ccf3acc331c54f0cc619641ff92471b6519661ff86588cc7153c6d38ebf1d66420c757454f8a96153c20186628ccb152c63046639d5e49fc75f465f8bea469a0fec1fd16bd196636b8eb88cab08b4537464b84263b1a2a5d1131d65073602181cc897712ec11d41c5838a152c39946478bb243ea282c69f0a09190e15880b3013119065158a27088a2892195c6ef0dea226217cc83d0f6e0cac41441eb85f206a40f5463b85d24d1a31bcb1f2102496a31ac8890a7e224a318d25b0e662c7a315c0e900c10a96152924e850b0ce41424623876e1cb216cc21f05b1123e168911c835b06b48798d56850b1904142925d0d450bae0878b2a831f0bac0c742f18c7a0bc48a1865886fb0df424786d48bdf1a2c322919c8bd7086475e458d9ece091c6ec452585a20b841054511806a0fa220bc119082d13ee11792ee89d3010c6454331867a0cc225dc4fb09d1026e322809a879f0f3c89e42238446017a04ecb9f0139125e0978e2885ef0dfc17b834b0785112e1ad907885d30b3c849428585d20a1221fc0fb041e018221ed027094a40ba21dc657058510c602f840d04ca) (q (ReplayFast.packedGroup 6 0x4d6406b42d382f215d4203922f0eb105e601e81791fea05e4217840705a6337439e42d382f210bc84186ca82f30b4c217861b079a00f407a80fd01be3d1408084c702f10b4e1e681c106ee08ac30d82d300790dde30d842f007a0404081922b085e07047d084ff24fe3d8c11a8377269a3dca217c03d085e010c001861b038208ac01e83cd05a703d407e81c103e200f420686b30b6e17649a892191c81027611581f10032027427b82d32389186e02e803c8a87040c79e442f885e150c30d462587fe3f7230dc6cb085f00f40e0842f09fe017c107840d0b6e165a2a5d2171ed1142602f82171ef113a610b929c885f10bc27485090a8710c47f283ff0dae3f72284c03d098e1aa435a850900be18249bb8f6c89d310bc27485090a8637bc2018fe28a8700f435486b50a864ddc2018e208a874ddc8284509807a131c92c86a2885f10bc3a58431886200f2217c42f1f62490c92c8fd889d3101c01f8de0885f100c284403da4fa00f2187c6e709c10a6e11a829a844308ac2f3809d03e2186c31292191632088201ed24700790aae2f191a6807b00f400383ff1a7103269218d36807b001c69f803d264613a201ec7fb0382001c06484ff061e00f41158543127100f601e82aa861f337401e80070fcd032601e8007061e47c40648cec861f001c69d81c1000e101c1e68515055608ac1f1830f25863072187c01916062172155c0071a5e001c8418ce08397002c93d403da2260f3407e81c1000e0c3c155854b007a1004021842f0cbe072c6c08751a69a35fa0e5c007039635346c6871b8bbe49820e5c1cb24c110be01e80430802152c0038407079a36146a58d7b0b9610ba2a5c0070a96100440c454b807a4ca402180070a964982187c3cd01fa070400384070a5a1c6c3a88401061e35fc28a83e310b91d46003922b18691c6e38d852d079a03f40e08007080e1f1c0218027061e1dac15b87fd0a2a1d443078d8d0d0245423a8c487079a1d423fec0fd080e223c30784d5094e21f23e3c007238e30d238dc0070f8e001c99491c71aed0c3e01382b700324b0458185230796083411a8f1e838300e418781c0807300e48eb871a8ff7001c69f47c7880234e238dc71b061e00f238dc71b007214b420383cd07c61db42058445088e21843ca92e710a91c6e38d830f0072001c20685c30bba338c2018d4c8ed7170c2ee8d4c8e370c3c003882a89d3001c69e430f861e484c01c430fa48e0c3c3b584e90e351dae274803925863c6a187c30f09d22092172c25105ca41549a244e9a35a13a23a8c4a7086e1f1a33ec20f043a1d42274c0390a5a101c1e683e30cfa10342db85d900ba037c07a810101fa13a482c8f4506de3e0a274c3cd00ba03d407e810101d200e420685d90b8619f492c8f731ec61f4c3b584e88fa713540ae467d8072496498783cd081a176402e80f5020203f47bf867d1fae105c7b94751971e10447c1467d807213c433e44e9807249643a8840324b237ac99484e88ea337cc7ec840126523f7a33ec0390a5a101c1e68003018e010c33e4039a22600e2397c6f110c9174e9908cea8073174c01c81c08ba700e43a88039007a0f3401c864b0fa6001c921882b1a6e4a6c39785d30ff633741ff87fc8ff7001c20687fb1b823622415c04319c11cbe923872e8ba7001c20693230ba6102c253882b105a001c20685d30816129c415932320b60ffc1228bab1b1920b602183ff19e120ae0218ceb213a360201cc82b00460f442058447007120ae3e986b3248632443e986b300be027c64b84c7271d209663a80431b791f7671085c71c3d1f4e3e9830f0fba001c671840d000e491c6a4800707fe37046a647dd8fa60c3c0038401248e3522235c3ff1a910c3e23587d3061e1f749218f248fbb131c351430f88d61f4c00387dd24860c3c02f4817a48637aa3eec6a90d8249bc7b147d38fba1f4c0e04813a48e30ba3eec40d24fe48bc1e687d30c961f740038813102e491c1ff8819a48635c240bc0070fdd204e2ef88130ffa177c2db80070dae0ffc6c0905b234e0994134841709d648d47bd47fd800e1ff2409c007102633c420092471afd204e20183ff100b491c67547fd9b1a3d1406f810d0232340c53d8d548fbb001c2038d890fba1fee00386d707fe35f23f7d2431aed1f9e9218ce88fbb00fc67747d380be1f4c83e87dd0d521b0435a840d0bbe1f7e304805e8fbb48bc78c47d3a486001c187444f8562113a3e4c6ab0e4d10be21b84a70f8e361c30786d110e610bc44b47c789aa1ad4438931508f911ae003846a8ea3001c69d472f800e34e20e0c0071a3500f66128007879a001c01e864a800f07040888006807b00f40e08007015343d4005924b03b900f600383cd0ea202a401e8dd28153070400392010382001c088916d007a001c1e6872f0c9607041e68b4901521dbe9238ddc8e5f001c1e6872f0ea32d24325472f807a48bc3a8403d879a192c1e681c1000e1cbc3b7803d02223d147b9860b01524d347ef40a982224d74054476f807a1dbc0e083cd0f8e451c1c147c7879a192c003872f07fe00f401287c7228a32823e3c1c102221ec67a2860b1ee500f60e083cd007a451c325403d807a1cbc0e0800702220f343258f45081a177c2e582d719bd00f60e0800702221cbc8e783cd0c963d148a383ff004a1ec42ef803d2642) (ReplayFast.packedGroup 6 0x21923e4c7c923521c9a19ac335065249d219ac81b066a20c2193c3271402287a193c32706720cb4507432793d20c9c4f74635909a213c378885282f305e431a85410a7a222a3fec39914510c8e19a832313d51fee40b8d688feb2fe45058321144106865ff81a1064e0ce440d47f387d62c7a3d8cd6f235a409a3b3c0551ad11d86524909f15321bd451b461b820204146bc43318c361d8419889f30652284a33ec05d0cf91aa636186a911c11b0e02a8d868d53040433ecd81265235e230dc39513da1d82257c3eb07071fe440f83430652218c3ab883285470a8c36140d181a2131c1fd8f8483f703ac72b41d5926e254c19a894481a3131c1fd8f0f03f60fec26380d107fe491c65b40d18cfa03443f985e10d520fec26384af0706209420184af07fe3e243b381d521121fd430d920a8ecf39549398de68707131c1fd867d01a20ffc2578f890f6204441c18f450ecd1fd638d8e088f63044493c87b101f91fce26380d10cfa0fec25787f324b20fec2638f648fe7131c1fd8f8a895f0ffc913823101fa2e3c257840a8cfb0ffc33e4767881a177c7c8467d87f6131c7c384c726523e22153c3e51cc503460688f1101a20a9c3b3437b8fe61fd419087f6861b49bc7bb42a781a234d415381fb01a2323a153c2a701a21ff2153c0d107fa21b414fd2991bb10346263884101a20fec68f829f0a5a17842018055061a1fea14fc4c701a207ec1fd8c7b1e2e21041f3829f1e42081c52085dd12c6178c1ff8f3f11d23cea14fc2a71a3d03460fd829f098e0fec646400181a2000403b429f853e0fec1bd429fa48e0a7c42084c710e20a9e153878300bd0a7e420867d053d21c61ff907d1ed519f61fe85e700aa0764278920b15d619f2436c3fd00a921061fd8840909721fc37e8880908321042638f86908346b41bd41fb880607ea41fcd690cda35ba41ed0331eed20e6092812b1c7507ee1fd81fa906f0d9c9794835856203dc47a44af898612bc809482d80be3572175c01705d520ae02f8d42904b3c3c7ba82111ec907ee0fd84c70c963e123c1cf0f0f0634ca0fdc3fb098e3e140fd910701be451c73384c707fe375c9218e6f0ef2400a40bd02120624a8c81447fda0fa3d9a172c2e500bd1f9e071840c85cb087458e840c81c7177407141fb87f60b943f384c703f634cc2f0830d098e1fee02f86b399ee3c8410b8f2c85cb131c0fd86b30fce131c0fd82e5098e0a7c78b92591e410a7e02f820f053e33da3f3c4c703f61f9c79b84c71aae41f47de47e7898e1f9c26381fb0e8e131c921907d1f7d1f9667b805e8e8f490c6ac46b39f7a3cdc83e8d5685cb357492c8d4283f707ec2638d331e1e179c20884c70fc907ee26382e5170607ea172c4c70a5a1acc69941fb84c2018c26383e31f0a179c3fd822f1c564d440fd82e50fa2217c2ec8f870e8e391a172c3b305c91fee69987e50fcf490c79c47e58f06017a3e8d24320091f1e39985b48f0708747ba4767898e3e121bdc4c71a6504e63b3878306f500460f88019002204e23c3c22903b91dae251918e8e9f1d3c7214087856227da00ac2f3010e0052172c10b049a0b920eec10d03b91d6698a84848333075c10882b103311d3e0678f688d470a6c351474b9b2637ac0678f628d47043435185928e9313e49bf83b709723dca39ec4db0e4710a48708a4c8df747a47c946858586195c35d8484898f131c1ff86848daf194c4b2842a8ab718bc19d80890ab51b2e1e387c28d5308e497444978256125a351c6bb0d5a2dbc8ec4685800e1a1229dc53b00bd1a168ab8f948a77083c10b853a8ccb44cc7bb461b89d60aaa29dd2e91eed1426059878c815702ac22044c7800e100c6ec448b800e3d9a218c115239910be63491d71d450f3673380cf1c910dde26c8bc485a741f478842a58e4646ea14ad1571af507063428541112106260dc81c90a5d05e63f487e50a761faa039cc8f14823f340ec8f22807b49e4668403b80763222003d11302f200f4039806f000e000c0c4840d038249fc2de8ca48383336c9178ca6831300f4039806f000e000c0bc878702f21f42039c03d02f2001c039809f192d01ce20386a3085d001e003803d02f2131c5be403b842e322a003d243052a0b4c218803d00de001c00181c1030e2ee47eb8bb500e5001e037803d000e0154152906c800f00f4206803b0382001c1bb805d0312122a1bbc05f04de41b20c4c5b700ba037c11a859520da074c02f818904de4342169d24305a50a561bb803d0382027c9218509081a16dc14a80030cca484c81f805f03e6100c107904324324d34822429586ee14249218ddb038208ac130861b01be103403183cd130a03f49838403081612747d085b7245617648238c01077e4864145c17702f60a2c14a4509a4860ddc0bc8c47038205e401e809f19964c1c2018cc9245633321bbc61b06ee00f4921848b0a1200f2351d22f0e9d10be01f8c4a86ef0ddc2ba8407007e48bc40b43778c36037c1b6803d0382101c1e692430df608d4169840d0b6e00ec2ca86b706ee10bc6f58bbb01ea03a407e8189256e2b0418881bc885f177c7d3437786ee3dcc2ec8fd486ef49642ef90408077008c01e81c109fe484402f874900750b4e6488179807a05e404f82d30c36037c0bc81c1007a4c3c02f922f041e3db40fc80e9240e1db42058123088e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d4c1c385b486432384190889c865b2ec45e4913315f108a626383fb0aea0ef402280d10a6a42640d586c10d5e222c00a822926760cb2114c88b04520cb200ac0152559152631a8f831ee644cc6b141ab87f60f8c0d5453d8e661b3a12dc58b0b221c2c30488e11056154412d432d91da1bfa0d5c53d01a20fec2ba84c7077a01142c8858b06460cb429a8503035640647e18fe90aa21ff20d5c1ab0c6114f626383fb0aea0ef4022858b06460cb4360801d10f914d61fd8575098e0ef4022858b08060c8c29a8357038a48b43a285b48a6b0fec2ba84c7077a01142c58323065a0f9c2c58535245a0b6c3188f8a8a6b0f9c00e863520310cb685c8549059e0b349168898864715d426383fb077a01142c580d10b220c8c0f88291049a0f8c196434597a22f6493c8b40865b162c0f8804323e60cb2191c0d106460fec2ba84c7077a0114857909908061fac1f383fb038a162c194c85f10c214d442e4323898e0fec068909908060f9c2ba83bd008a162c2c8834483ab0c840ea83230a6e285419489f8877b0db45e7404587fe01121d7d1e1056d0d16148824d065b41fc31887ea84db03f476d419d90b606d43fc876504da218429f8fc2808b01142f1819d0b2506c616d838507021f1a0cec0d107f606741158235068a06bc0d384c7113a14f40d883e300a2218c40f9105065a0dfc41941b1808a03440ce8345034e14f41fd83e30bc60fec26383af03622f721d7c3bd075e034400c83fb05e613da29ec4c707f60674068822b046a22740d781870aea068486283e305090d16068819d045601142f183452272164a1a2c0d1033a08dc10780450bc60d141fd83e7098e1f8442f885b0a7a20b21a2c0d107f6067411a822b046e131c0d7889d07ce1f84431881f068a01742c491011ab916861f385a08e2f110416545a190b621143f0885f0a7a09cc7e141f587c616820cecfbb0089005600c81f5033a00548d945a1803201342d082f28dff01746ad8d57265235622c4c05d1a850cae1da82d486070f9c00e87ea851b3ef42568fc0808b0344195823510a2131c1fd8f9111920f1c14687e7111e1544181804507c6424443186ff10c10c0e0b783e32122014442f8717102d011643f80450eca0c0c2c488229193214419584c701a20fec11a87e7111e0e641f18844911f23d47f445518bb6177c7fe432b898e0fec42888c90656166c2cc855107f60f8c44740458b620112195c4c707f621442cd88c90b3241fc2d8832a91ef49647fc40d58396035247acf6324b23dda3edc0190fb523b60748d5901da33e2474c703091a355c7fd92a31ff123864708f7483cb006417082cf03ca4ac4018878491c70f8c40b45438732150a470cf65042e34ca44cc5b5080609523f3cfbd0fce3f0a377d00b1ac647a477046099ac6182444c428d851a164c2d884c707f621441f388d1102e1d9484880d107f60f9c37748d1a00240648098e2d1ee521c684c80d0851b034428183fb07ce21440c384c70aea23443a985b10b3216cc438885f046a44e40d7885d051a1f5c29b81a11fd123464688765051a0a1206ac0d503c523562988f8a91a3205c464d001203249647b948c19aba401480692a31fd122ee80591ad1ac522767f48f771ef638b47b14899a016358c9d18f8291233ddc9218fe68ddf061c2ba828590c6207c43288450d061bbc142488d90ca22347f592c4911f16c440b488d94c629843748a5e91172f445ea932917b121f67fe900526524032438c86310c2217c37e9001203217747b9485193160342008c0d104560fec008438387061c2a3f5c0551ab91c2e7bb8fe726523dea376c5e101a2185e27f8592898712343f544bd90922204385887e892f272437689ca85470a8c2618617097a3b92093c497024e36ba386c70d1ee5213e05c8031256241523f4c8710fd21c1438588988fd3213c37e88508fb31d9484781b48e1b1ffc13288108e131c3c384884e80f344bc03c8bb70e1a226a30bc4b109463b8a261c4c30c2e12b477743758eca431c0da43258fb20c92131cb29064a098c137881483bf0dd40ef91ad1a091f663ec87e904c62052420c87d1081222644988970dd22252443ca9d15361bbc51b4883909221fc37c888490fb212c44b86ed1129212e38486f71135150643f88810a821f8a3ecc26f04ca1f62420c84b110510f672680cf1f3d0c8e1918a28864326644c7832113290a8e151843d1dd90b5639682d50e4d19f633e87b08027002c00948079eee3d8c7c188730bbe1cc4426880304da1fa23ddcf771ec63e0c24685df10822a643748a9c867b0cac19e46358c6a1bd637a870b0df2226a3d6d12b1eed1bd644986f5112d186e41287f7276a201a19ecf830c360cf43d787bb03460ce43d6433d9f06186c3d787bb067a1ea2439cf771ec63e0c2ef8871912a224c380884c90db163c910437b891e2fca19ac33506f5053642f814d10b51fd63fa8543942227c41968a428287050c2a181051ae51fae7bb90f11ec51c0e25c84ad0fce40da199c7eb1432279c19989fa84f309e47b1431d863a1c0c54f870b14751c0e38287030dfa28e2420cf771ec612342ef8a9a90631bac3818a3c8be7017c2f947ed80be361a3f5c90d11f60cb447b47a784ce1e9a195c89d06562f0c427457f8fda15fc3f548258c12350240dcaab10b5205e43188610dd2) (ReplayFast.packedGroup 6 0x131c1fd84ff0bc2011401982ab1f2218d4068801107f613fc2f083e50b661582019c181098e0fec4488033035603441fd809d03460a9a04ec0d1002213fc8ca403383520274022818101a2004426383fb0a3a13fc2f08575077a06ac0f38757218a0c6c16e82df0f92165c0448033033506ae02280d1002213fc2f083fb251d02760d484c707f600440c08891008a178404e86350ea61a2c85a89930e12136425e41a9898e0fec06880110302224402284ff0bc24a4c3f4809d0e4e43140d081a3251d0116068801109fe178402281f70b26472c0d8404581a2131c1fd8011008a0604330851d09fe17842ba83bd07ca159429081ab0c8a06c415586ad239646d431c82d1059a072c220922d0eae0954212847503520a9c7c141b181a2004428e8575098e0fec1de8661035619142f081810bde06c43558639112206cc13f82a683671d5c18d82dd01121c5a0d8d0e1013a136444141ab8dda00420d4c883091a0a341cc8b29109a0676134880a82c309fc0e58993023e036c06e8161165e062638786f710a5047e0f1811f15c90606068801109fe178411a8596829b46d483581f7036902768009243201501e60b890b102ed011606880110bc2487a00ac0551ac5004626383fb00f2178c2ba83bd008a1ad404e809b0e420f8c008814d10b23ff425990048023131c1fd83e300f215d41de8045013a026c00886ab0d6e1ad42f180d10b2200241ff81b1045200540c0887c802b15d41de801521320cb204ec3ff0139041e1f18854813b131c1fd8575077a011403c86b701a2178c04e90710022062435a8691113a041c1f1814c831306242ba84c707f60ef402280790d62421a0c4c3ff0aea131c1fd83bd008a034400880790bc6027483881890d6e1ad4348889d020e0f8c92d41898806034404e8189003215d426383fb077a011403c87130bc6004435882fd0cfe06e416782cd03921b3a0c4c4c707f601e42f1809d0022168204ec0d121320fec04e81c501a206a403c85e307fe15d426383bd008a164435586b70d6a222c38589590452005436d85b5070e0cd204ec3fb07c6131c1fd8575077a011434880790d6a03442f183ff0d6e1c2c08380090b22060426383fb0aea0ef4022869100f21ad42f183ff00221adc38581070b22027416d873311c226bc49b8537135902762c8827f0eae0c82008c87101a208ac03c85e30b2e01e404e83bf0aea131c1fd83bd008a1c5404d80d104561adc2f1800907fe0a0420181ab068a01e42ba84c707f60ef402287150bc60a040688009077608ac00885b503920a9204ec0d1235e0ffc0688575098e0fec1de8045045601e435b86b50bc61a4404e81f10522094412687570e16041c1f187330c6209fc0ea41079ffa40346ae900508aa1284083846e813b01e42f183fb013a07149ca80d103520f9c2ba84c7077a011411586b70d6a0e0a04ec0d1045601e42f1829880f3034484c840307fe0fec0c48079013a06cc1f180d107f615d426383bd008a163c8d786c111c2026c2d7819d105906ce2ba84c707f60ef40228079013a026c2cb820f07c60534416409d8aea131c1fd83bd008a0624356807906161b042c581b1013a0ba429e409d8aea131c1fd83bd008a062435680790616162c06880090b221b0404d8281035602740d941ab87ce1fac0c0c631059e06020c4c40307fe15d426383fb077a011403c80d1044207d40c481ab0b1e06ec47088bb113a23a446087ff1056430447b90f10f52041c6ab41bb8aea131c1fd83bd008a034403c8221054600640fa81890356163c1ad81bb07c60d5439e816f0e4506ae2cb82351ec20a1c1c281ab0b6906260fa80d1098e0fec2ba83bd008a01e411082a31f2221b400c809b0b2e08d417488c10a5e0624293862d216907d626380d107f615d41de804500f20884151858b0362222c0fa82ff002a1abc1e141f58aea131c1fd83bd008a162c03c81b10442222c2c880d103ea0a8e04d8575077a0f9c430822910b60a8c3eb82ff0a4a0d5c55888d510b90a8e29f87d11ff908a61f3858b10fa0ca40e2801c844303442f3822b045208842cb81b381a207c400c822b0bce01e42ba84c707f60ef402281b1245a112c0d981c90b6a0d14008422981a208ac2f385970bce01e42ba84c707f60ef402281b1245a08a4140c1c5050216d2114c3fb0bce15d426383bd008a01e404d8302830306048dd41aba166187c31686c6833b26ac4d88531135901e61ff80d1213206ac0688079235e15d426383fb077a0114360819d041e08a20cec4c707f606ac0688079235e15d41de80450d820672114c58f11a2227441585510ccd067647088d1113a20ac1cc87f680f313641148575098e0fec1de8045033a42bc45d85b100f108a60ce84c707f615d41de804509b242bc45d90e10979067606883fb0aea131c1de80450546163c0d582290fb60f9c3f0819d10890a8e06881ab20e208a42ba84c707f60ef402285a10b2e083c12d81791059096e00c8765217247841848048845303442f3921c83570ffc2ba84c707f60ef4022858b01a2164419181ab215e06a411490990a921d4c304422984520fec0d58575098e0ef402290af0a6a162c36084df0546306425e86ee84530fec0d581c501a206a42ba84c7077a011429a858b0646164484c822904b61ab419680150b12182619a889c8b13)) (q (ReplayFast.packedGroup 6 0x41fc5234009a13200240178031003a1b0403c402f805e0064008804503f24b2c20240458062038c01780d5001200443b88011008a11d404d886a81c700c401780d50022099a06ac0d501c607e483591b5075d038e857825a81ab006427f85910e6242e43b281ba8137038c0d18f96805f00c400e86c1001200bc03cc825039100be018801d0d8200240088771005e1d8c9599303008a11e40b38281270e01e426182f90bbe172407740799ec607ec17c85c701d23532017c09b005e00c400e86c10012004412c87710c6a09fc03c819d03ee41aa03cc01100621dc400486350cc213fc00e86c11ec6078c25d86a30636264c0c4888308f241ac86a8078813700bc27f8031003a1b0400480110ee206143b192b3029a011423c809b1eee3dec38d8f6281370a040e782f90de220241978842805f00c400e86c10012004412c877101aa16440178f731f3a3e0c1ec811f013642540bc8fb2823f06741b083570eae264a017c0110ee2047c01740d58d8203547b98825064a200c3f8909504d61fda06ac6bb0d8203541ba86350ec642540da40d58d8206fc06a811f81360fac0d940d58c6a42bc3b28263066a3d8a00ec03102c208d4107801d09fe0024008825903aa1dc408f80450dea18d40b681670ec64acc14087ad01aa074c09885df05f209e2098cf6305f2171c0e2411f84b21dc432286c70d1a4c0c330811f02620ae40de819d0285058600e8009002209640b08030830b053431a416189fe00443b884d921c2053443f80450e1900be8b38634803b00240088031003a08d42c882590ee200bc13486350c8a42bc363819d0d1a050e0b08f62803b0024008801d006100be12c81d4803b09643b88185003a026c0a1802e830b09641b987b1034620542c68228803b096400e802f83963dca00ec771033618d200ac10b01b10026018801100122bcc00a8763045613fc36081f327320a1200ac031001208ac0f98af300221d8c1488b4b030a00c4115800909fe2bcc3b1801d03e62cf401793990a5a1abc0d58015029a158c472851f07aa0b2c31c41ab800e06346b7401d801208ac27f801100621dc40a68220801308ac2cb80310012095400e86c1045600440d5809b035e1b0c1f581eb20a60ca20f5c3b904562c7c1e591ba835700c412a81bf0d8200747c1822b0022094436181ab03d60cd20d5c22b255e004414883eb03550076115859700620a1c04d83ab04aa1b041158011001206bc1468f77003a0af4257401d8ece0fac00e40ef9ada03bc73f41af875607c40d7933305250a3600881f50eed0a1e018822b00221dc41288634850b0a445a58acc837f1b04356831b037e1d5a0d7c3ab077206ba12ac25500223e74361840d0b8636348d6904684d3136404d804484ab00c412a801104d10a063dc87b70de21ef2134c09b04cf1dc40a14255806200443b8822b044209468578cc72171093681284a3205908a66b691ad2049088687084d90ec107d62ec85c700aa3612018c6170061078e2458f6483ab3dcc7ce81cb834e070440a82471bc907166a68fd925463f7a0e0c5cb034f490c823419d9652069c2f6819c834f21341338814806300c40d38117239d069e0e080310396159c00881a7038a4d9447141a7838200449b280312122166410781a703aa07220d3c02d0032069c024816902de120a0d3c1a70b2507561f58816839711f40b68484838307042cc820f0393017c6a041c59f22001c7ce41c183961fa20dfc2df0f0d06ee89282b6835f07c40dd414389b20112018c0310285068e2e085db1fa1038e2ef80e30b8e3f8a0a1c011080900c684c81c5002206bc9b29091028600b42cc822b056e438426c83c30f760b741bf80310346208a018c019009200c44114143802207140d790910b3208ac84a8143037e05e20a1d3651f6607540a18742837f166411581af038a4254174801104b242449b2919f037e0fac58f880d10be21742d19050837f15fc0ea87430382050a0d7c593002207240d781cb006a08ac12c814f034e438426c831d102221243f18541037d072e83f8592835f0724115820f038a053c00881af03460d5c371908f10e61fa40d0850f067a1fb42f980e303c622520d7c1c90456004412c81af03961fa40bc8f732062414471085cb048e20520e5c187002215d40e581e78dc61b74166861d0cf5072e3b281e6835f07241158011038a061c2ba81af039621cc0d0838b03cf0fac14241e3909a0ce441441c98392165428181c5100e078c86381eb0fd2186a0f1c5950a06078c33c87e883c707240088f7304b20c920e4c5950a06071400881c9218e07ac0f18a4723420cc424684d90639078e7c183370cf9072695785950a0613f40088291211a48ec0e482cd0cf6291c3f986c2839300442ca84fd052248ec8468503038a07245238f8303c61aa43d841e381be19f20eac16d1081072e281867883934ea433d41c5846a16620ddc84f0f0900462018010808b011442588930de6225a022c88511021bc443f4011802201120d9c85f0e5e21820d8c4b721b102a608480a8835714b431b41a98e020bc20cdd07f0fb1060638288308073061c01c40d180ae495a019c3bf05c5004601980d100220c1c3b18af2813b05ac0284033806601160c084c707f6034400892a111c243fa019c03301a2004411585e1255d00ce1ff80d10022) (ReplayFast.packedGroup 6 0x17c67d419180be343a053c133007e3ad4095819103660d9c0a582e1014e080c11f832502264c2c06d414b82960bb489f81ba836708fc3df41919eee090c1cb87f7225a1efa03cc0fb034606b401f8dd90322005c01f920100ce06d40d985bf07f601e477541bb871a06720dac111024e05143e741ad807e37640d693be83673e143da8e48835f4a2c61541ad834643ac0d5d1471a69068e07d92471f32068c01f8dd9035606b4647916b07f63e6a0d6c0fb22ae3e120d5cf93035a00fc0d580fb035e37641fd8eb522c63e6a0d7cf071eee045488341ad9f0a03ec01f91571bb106ae0c881a3a70203ea0c8d0eb1a6906260038f8c830b02d40c0c0b318e105e678b82b11fdd059e0038d32826b135408c83b7026a0f14932416183b609d209ac4d50d72188a00ac135062200520acc5470af1053607b88a08277086c69a4133842a086c69041318966041423940fb9ed63e5407d8007201e0fec93f904a81f748bc7ca40ef8bae0802071c0071f1101c60088fb0805f00bc7ca802f003a004403884bf1f5901c69a68efc805f007437380110c160584038802f01c603bc7bb83c70dc203ec08891cf0e821a1409886d1026620d47914131906a3d2207dc6e70dc23ddc00880fb00f21b440998f6681f71b9c008820900f21b4452285c92282395a077c6e70275038e017807102c2182c00e86e70022038c36880ef01f63ddc1e386e1026204cc5d38d4482671b9c2e48a450dc6468409941318dce00441048a450b923d9a07dc30f02b903be3058161005e34d47b381591c91038e37380111fa235b41ce80e3174e004410492e91eee0f1c10b89a281c700447e884b1174e0e7437392e91eee0f1c07d8217133623ac4cf84790dd62682017c07102c212c4305801d0dce00440778f77073600bc1188f9b0da2038c2be806b02220ff48a08e6c81c7004411882091eee038c088918521be1a1406b836725e624044d1834113e9038e7bb801101ee049c0a2818102cd00be0b0860b003a01c40778f77005e038c21f83fd0359038e038801d0c16058400880ef1eee04c437386d1096213840a6402f8022182c0b08071003a03bc7bb81310da20e6c37381790a5a17040c2822b005e038a0c2c0110412038e071812b1bb1060610480f111b505e602a8d3482cf049c0a2816726ca24aa0b3c127028a24ca098d3551ad903be3738011096204c436884e10dce08bc10486c10d7a03bc23e8aa30ca61bf40c083b1154104c6270801102ba01e68a08e7e80e30584258860b003a1b9c00884df02ce3ddc0388079026203fc8814131a04a17247e4407182c2182c00e86e709be05e411886e7002208242588071026103be37380ef153a0e543b8908d063a15dc148416782c212c43058179253e037c087816708da450473b417982c2182c37d8d3482c300743058eb4829b00441048884827713840c840e3926a20dc5224079878e1b8451b403181f2463a00ec01d1f2a0074008934d1f59007603c8031029a04ec2e4826101c61b4400e86e7002204349b992ab01120e2c49181611eee0e6452282f706fe0f0c5068301011e23620b0c6c1267a10ac32986490b2e0d3452340798062053409d85c901c61b44373807902c23ddc1cc80111a6a392408b80eb12464d9447f41338ee20b342a192050b2501e6018813b01c614ea018c13b01c600c40a685c90da23e4c7bb84a30e2100c601880e302c100c60a6813b01c6007403c85c90da21b9c008817902663e4c2518031234200520bccf93094648947244167858e118473b41619c4e34d209dc01d0276038c7b38043191e4c847c2413b87fa0072071c14d003a1b9c00885c701c64d943b8813b07fa48f41f28a7114e61c0451440e381c6053209dc6e3211a04ec03e414d8022182c7cd4143904e28fa08fc0111ee1007608f8f95023e00740b08143029a1724368858d0dce00447138f770732059c846863b1489059e4f19365138d058608f814d02c241f469a41618dce3c445c38008829b007408f8f668287047c098c0111f35047e00e80110c16047c93f8f6a823f4ddc7ef40ef953a4d9451b40d584b223c200ec01d244e473406f80d51f2a1dac7c940d5803a47340848431244e182c022c43d1ef5007600e8d35003a00443058750803b063400e80d5008a1044186404580221b9c1308063001200bc06a8f491e863c5c36885c10cda2ad48488681211e011206ac18d002207d4206402f8dba1dc468b401d805e34d401786e704c2018c00480d51e86407c00e883c81ab00bc00e80799eee4a8c7c9402f805e004406a80791032038c3f740d5805e1b9c13080630012004400e807901aa3dec2728f9e81ab0354071c5c7269503568d68ff324de3d4a03cc6e726ca1b743b8908d22ca18743f490c7052d0076017826100c61b9c96f801c805f01e469a818d005d01e6017852d00aa01e204dd243185901e669c93291a6d00c626c8a9c805f1b9c13080630012007401886e7002207d4017841280633ddc3fd8031191d011616782cd04be0a5a018c29f1e21007600e8031076600443b8822080630ecc117801d00220942017c83b095a12e47088f4d253240da00ec009003a004401787e926ca026c444402fa1220044004801d0136079c01784d9110d00be04d82590e0609342c689e10e0e125a00ec011045e0ecc2ca813f0dba))) (q (q (ReplayFast.packedGroup 6 0x326203824300220324201800283a334c40e88d388487090c06491ad049b001c1fe8f868487090c12691ad25163852126c7ef04870324120d22b00a908f600393231ac108a608684c9026e03649b190d2844337348e98eaa83f708ac35a85fd077e21ec39690a10522140c0fbcb4b0cfd07d605a879483d704dc9c341e78fba170c2ec8e2483b7189c78b41d5877e1354394872d23424bc419341c98b6e07242e184508393101c0178d86837f129c8244079880e16dc03c41b7880e004464c41598b8634ea077cdb7002236e2024c573018e1f32013c0270dbe056402440ed8d3e13d423883ed0b0d024e34b86991fad00760768f67003a4edc04981c8800311840978000812703b404981b7007e03bc0df84ff053619920dfc1bf012506de07681b6839f085c4c141b79bb203bc04981b7055206fe00e81032266105c7bb41b7836e3e6c8418f84836f00440df40ef836e024c0ea80ef228e346a077c01d228e34d41fd81db228e34fc0778d3d0bea073c6a041dba4b234ea0eac0ed05a5073e9a68d3e836f06dc049914702ce06dc0e4c1ab012506de169800720fa3c3a0d9d2611afd05f69308d80820f43ac8034093812603b69db801c8197091c69f40938126005c06580ed1eee05f475640ed8126032c5a48401220e037c0d940cb8126005c00e80cb1cce426499a80691eee163c07685f508523e4c7ce869910dd03b60ea8f9281973e4c0658093020e045496e8f990d2a10a4373837701da0afc1a9886e820f032c3738f770d921a648c040cb812606dc0658f77020e409c81a86c90852033c48c81091d01041e04981b701963ddc08382a9003a16dc2f481c920462fa45f290251c163fe410c856d048e015c01283d30a2e160c27992570b0a16b493183d10d0e10743ad837c8393024c06583cd1eed06de0498017220e06dc0344107803a183421483fb020d040e30880110c1d024e9ce8d34803b0074081801101263d9c9a68f70803b024c94d801c838b085c13b41c1848e3e3a00ec10301260074200801104b237647cd82470b9220520d6c0071f0d068e4b691b5211e41fc93b4191800e347a081c1032536024a0c7d30f1ed9040e7b38f99012617540e49147085221aa049c1a30206024c1fc81908127068c1fc809281f7091c7d2409381f6005c049817d1cce00448a3810308520714003886b0b96025692190088127068c1fc81a301f6399c04991470852040c20080951bd6364c3a4874a812b068c20080fb099e399c8a38103012a001c6ff4095839e12cc2eb937f1b41024e0d183f9020603ec8a381a3085200d473381ad0382076c29684cf249e1db41ff81e71fae3f6472c85bd0a32020c5298a81088a111c54580950126157c2ab80eb12d6063c54241e783ce4b542de859f11ce397a0e0c429000e21ac2eb9243200d06b61f181c1000e06b442f41e78faa39820edcfbf1caa033c27c83b71ec507060038fc5261e3f0a0d6c5dd0bae405207dc103034603ec0d68f730022070493f8d8c838300440e0935d0fbd07067b981c1081906b60ed810301f6068c1fc80071a860ad40d641db83460fe4081800701f600440ed927f1ac1076e08180fb0022068c93f800724860ad480440fb83b6040c0d183f901f5078e851805e83b7040c0d181db081a172c1ff8fb483b748bc08141cf89662a02081cf670206068c0e7801702fa399c008914708023e4c2148f7704b2033c6cc90db1cfd07560678e37033239ea0e7cf9d0346133c0819147039e04541db81b51f26451c21480ed8f6603b472441cf8346040c8a38f931eee399c0678e7d03da0ffc73f4103820634d20e5c7290e5a0c6417e87f48207072c0d1805d02064d74799410380ba068c0e78103204d073e3d684cf076e06d407441cb9ece072669a81bfa1d63e620dac137021605da0d1c0790022068c7339107228e04540da81c91ed2072c2e581be839310a40e481c48397491c81d41c98392172c43541c99ca6033c7c041c58e9e3d8a0dfd2611f3d06f622d84551ce106ee0038f8e836b068c88381151eee037c8a38e6703673e4c163916f019e39e20d7c0071ac1068e0d18d2f034601e400881af0366491c0d741b3a4fe35fa0d7c1a31a6906b60038f2a8347068c0038079035a0ff40d7819d248e404a0d7c3fd248e001c9219002835b01e40d681af033a3dca0d7c1ad034601e42ba836d248e0674004907d1eb506b60d181ad24863e7a0d6d247034701e47ce939d033b13546544197841e19720c8c0071f2104ee0878f628267083c96b4127a2ae3d92002c197000a025207dc0071ec901e607d924700f1029e0038d4280f33d9c03c924701f501e67cc803f034603ec0d68079014e31146d7813b016204cc0a281271b321e2c07081b502361e92099d1f7003604ca09dc03f21d6339a053c1ad007e01e40d180fb014e04ec96c801b23ee0514093819d1d6904ee07d81ad00f204ec0c8821b185649cc67d41918366064489d8d34827704ec07d81a3035a01e401f8eb503760d9c0de8113260202cc3c480f5035d06f601f8eb51eee44b412041bb9d6a04ac05988f8836b3ddc88f83970f85029e01f80a702663ad48a08e48833b3ddc1cb87c3223e052e059878a826747dc088800b00d6036c06b836702960b84101823d069a4c2c0ce40a78266029c0c881b3227646ac0108c2a8367) (ReplayFast.packedGroup 6 0x9fe01c80c70ae60d4213bc57b0871093e01c824f007a001c214885507be1d1a127c03924864c3c6b9423d8d2a44d20f5d3251cb9072e00393251c8d00e601c83fb0396192a01cc1cb00724c8c0f585d721fa3afa0f5d3231ee106ee9928e34832304442414039807a00e40c880170ca900e601e80390322005c0f780690e72083c38f85128323072c9918167a4fa346201cc0390e72059a01cc039037600f400b8069041e001c2488f0e807300e40c8821f092206ba0e5c3f907fe072a0f3c2dd25ed072e01e9147047905de33681b08073347401c8d4e819b35f42e78d7a81931ad4064409b9c6a05047934089a69e072a03dc5cb0b863b2a02cc66b0741011e9dc817706be05ea01ec03d245e016201ec047000e32341fd8089008e00f493e8c7280b3011c04d8c96808f01ec16b807b245e026c203807b04c200fc02392471c31011e04d840700f6098401f803d07fe388a01ed27f011200f40f3804724964c8c02c809b18e2485c665403d807a48bc04d8059192d00f60038059007a323204dc007019a026c64640cd819a101c008809b1931033606681eb02e649fc02341eba4fe022493e809b03d5033620380110136326493f803c81370334127809b02e6026c1fe8059080e004484c928b016a37f44ad8dce81370ff402c809b080e00449458cf0849f0ff403d8407002201649218e15080e004407d90ce819b01ec0038407002249fc7c7409b80f6101c00880cd24fe026c02f40cd80b210042038011248e3eb204dcde3081a09948674059a4fe01ea01ec08903ce01ec02c809b1026093c01e80cc849f204c1278407002249e466984bf081638c466a424fa48e31b20f5d24318d5016604481e700f601640f584010006093a0f5c3fd03d6093e93e8c2083d7101c0088055056a48ac639864719bd022602381e7032601ec0f38089008e07ac12780071852007c65c424f82320ecc11786c11586093c24e84090b6e0b9c35e424f82320ecc87693b9254d093608c822f0d822b0c8768d271e3907ee008822f175d07ae0038cb5235a30a20dbcc2d09f2307a044c04703ce02240c9c22d022a01aa044c40700f6079c023809b011200441fe827681130ff413b811926ba3d1420380892456102c66984ad19bd026e0f3807b01360ff4203801104ed026e0f3807b07fa026c61a91ad1999026e915809a81b704448c2823121be035c8ec80db07120c5c30e862d0b36109c2cc40eb856203dc04c403d813e00f2023c04700f6064a066c09f18e1011e0f3807b00b2011c06680a9036e491c07541b79576101c008827f184903ae617801f19a1022602a80890499033603d8c8b00f6079c02c804701d606dc6498c4f00f630fc09780cc836f45cc1078117230a489c2018c971932124463a40eb80f6322c02381e700f603ac61241378bf20c1c35a800881d7007c9378c75192e06dc9838c950b864e0a044c5f9049d011e02c84c903f603ac086813703d623cc95b8089218a011c24d41fb80f6322a075c05900f603ac0fd9173022e0ffc10790d30d224eac64c41fb83ce03ac03d801f184903ae02c81e700f603ac9138c9681d701640f3807b192e03ac200822b080e0044264827f186a4d3461b86b50bfa4a4c0fd427f84823262075cc7501d6087461240eb81d6018461240eb952e03ac60f42558d2e095202cc07b00b109de0018c2484d310b46134255843e3742127c02f186d093602a8c308137015404d41e780f63222064c4d508f901ee03d80c9248e3daa0dfd0dd01f9032603d84012516374a03dc4070192079c12683fd00f6489c134407b8192079c12683fd080201ec0df80fd000e093c93c900e849f4c8c2018254837f10041fe8403037e09dc1278fb9203612b42d541bf8802100c08b924b081e12749528b771f7101ee20381e707fa09a406481e7049a10041fe8739022e45cc26a83bf00ea4ee41078177080611fc03d84830c9e1a4420383e50d12030c2158305061218cc14b852b0a1a16dc301853308123c5c6e881be84d30de407e424fa69a3eda126c1e70192093493e8401080e00441fe80fd049e001c0ce826904fe407480b8283202109fe0ce8007081a170c2e3901884d3101c2fc802f1f21093e203801107fa06bc203801108020ff407e824f07ce09a40bec1c902f909a620380110bfa1ad426a83bf026a1cb439491a104fe09a2127c0110bf200bc6a085f90d6a13541df80330ce61ca42c9847d0ab210ac14b862f049e1b92134c0071cc6353a126c1e7049a09a213cd30f1af509a61fe8269000e491c8074277a0964d348264269813e4c8c2018d3e82fb4d340be4267a48e344a126c40103cf079c945876e83cf03240f3824d24fa098e1fc80fc84a3001c6f183fb1bad09369138117099201ac869820f0d22452c1ff8de3275637820f3c0c9080e0934131800300aa00440f3825104ce090493c8db884cf101c008922b1c35079e203800300220154296819d2516079c2064263849a4a2c402424d81920934001805504a20ad4203801124562bac712425180be083c314424da5163382121c0b5013106264738e3a8193090c0648401080e136c1c992e4819303241218251049a10045a48263000e06f40c491cd01be494c7c4426387fa090a12dd24304990946121840304a1095600380fd24f24042128d2430d89090e921928b1bb5)) (q (ReplayFast.packedGroup 6 0x3a842b685b9043e160a071c0e301fa3b2c7f084d3228e43d48b983e90036083c20d85b707ad03f601c8db522ae03be1f98ef881c7024c04a80a7a58636a204ad14722e6083c9c891f11949024e92587390072024c9618db681274e448f8820f2332317c10f8c648073451c1f4803880f7093c69c4071a0be45ca01ed3911f3100e608b84d324964ebc20740099a6a001e00383fd0079001e0038009080e00e40088f8e807b0254004d27d080e00f40048043003a1a9403d4009a4fa01ec038803d0012101c00e8da680e30634038407b80f6096c01e807b0126029c1fe92010395029e04984c1014e172c20440a780f60ff401e807b0086029a049c0e300f749f403d927f001200f4203801d1b5101ee01c8009007a47cc6704071812601ec20380710071024e077807b012600f4021927d080e00f400e80390022076a077c07b012b002412840938126025499680e3880e00f4021801d07fa03f204ac03d0126010c03d8407023e00e2049c07b0012101c01c801119e201ec203803d007247cc00e8011001237cc2ba932d01dd01ee93e8407007a024c00e807a812700f401c91f3001248ac13e404f8cda1b4444d4009807200f40498009000e013c203801105523e3a004d27d080e00f40048261003a013c01c801101c5002693e8095080e00e4008804f007a002400e8ece8013002401c8093045600f40f8804f080e00449218ef5026a4a6c82340098262013c20380390022002494d840b1c623c22004c039012604c4037857506da101c0ce83f90011025620380390022013c0038fc70c96101c01c8011007a024c00c822b1606013c0988007012a07c480b83e3033a10349718960826304c493e803d0072101c0088261003a013c75f4131812600e484c8131009e024c2038039002200f40f48d4c8263024c01c9099080e00e4008804f1a9a013c20380390022059c0988039012608ac01e81f1009e101c008813507f207240d941318072013c2038011035d013e93e8131009e00f404980fd055201ee03d840c809f060c02741318262013a004d3b7001104c60378158809f490c203803d009e007407e80930072426415481310819013e02783f902f9013e01c8093045600f48f981f1000e01bc20380fd1ab204d4027819b1ac61fac1f192be82fb00e40499099007a00b40d382a9080e00440be41a7807a024c8ac8039045607c40378407002217f41498299075a073209ac5fd2431025600384070072004404a4093a4fa101c01c80110126069c20681d1026a076e1098ece83a301bc049818d034e101c01c80111d7e069c20685c31d7506fe83e8eae834f024c0378407007a0074206818d03a206fc2db8407007a007403780390aea0db400880550bb2017406f805f0816083c24e81a7077e4864395828a837f01bc2e181be83a307442db8407007a0074037803900aa06741b782e483a3101c01c8011033a076a0dfc407007a063e02a801c830701bc1204159880e00f4120801c812700e4203840d02b2024c0088183248e3bf20c1c03d0072060c8f9840d012604d20c1c40d02b2024c1334159881a024c13141358b963aba098c4070072004468c85c31a29024e0498131026a101c01e801d00724b7c8f981d11a6d04d601e8039080e00748f9801102b234fa098c5b7012604c409a803d080e007401c802f23e6350209ac039080e00f400e8011077e2eac26a86b50ce61ca41c786e50c5e3d2a098c039012600f4203801d23e616dc00881c9026a1ad40ac8d7f1aaa129c0ea4093807a00e4203801d23e6004469f8407007a00e400e91f3012601bc2e381831a82101c01e801d00724b7c2e185c7026247cc0088bab16960aec69884291041060e2e1818e8263101c01e8039003a47cc0088d231a5a3c5c25983bf099e2eac96f8b4b1a3a10a415d8131145a0ce44fe40938126060a0c7c039080e00f4331801c8307101c01e8039003a47cc68d40e3a4b23c0a049c03d0072101c00e91f304524d74698809719e900e693e8093007a101c01c8261003a3af2049d27d007a101c75680930006038c92180391d7a00f401c91471f45038e01c8d3c813f005c95c4093807200f4203801d1d9901e607f8642807301e4875803880f300e401e84071d5a024c07180790552001c04f8de681c700e4071803d080e3ab40498b79093101e601c8093013e453403c40e38072038c01e84071d5a024c0c190eb1b51060e01e8ff50071038e01e8407003e0072049d22f007a024c0c180e30552063a0c1c039229a3c2c071c4230071024e01c809300be001c81540938072007c0df803880f300f42038ead1b7d01267b180931ee500e601c804900f21032066c22d0305012606680490072491c01e801703de038a066d2470199093e3688d40819b00e40038d5b07f64c8c6bf404980720334024807924c24c3c7d440498e7201220d6c0651c5101260d6930f009249e475d4049a61e01249219036809306b49878ef9007a101c7568e17240205144bd8048835b06b4127803d002e4ae47be8f07007a451c7d04279843e0414076424f9dfe06b67d484ed0b9e00f400b92b91ef6451c1b28f9e819b00e40d69247019906b601c926104f100e6917824f035a00e42a5424f835a101c01e801d04c506b61278739035902460598090835b490c01e824f002e09fc0f780390359) (ReplayFast.packedGroup 6 0x30742e98ce4806700cc612407b8766046487693b90d12030c166825f03f900ce2698605083642b4041803307e601ec2ce8329065e455c67c8d63021a4d0436884a90d0a1b8c50182b11a9d00ce32f86b50aae00ca197c3f309a633fc196d34f0ebe1aec215842103b90ca604b8f7b0f6a353a041c3f3010607567ff8d5e810700841f984d30ada01ec0ea808303aa087c5708691269e33e48ab8cfe83ab3dec8ab8d4e8107087c2b6859d03662b8434883a51eaa356c6c080df0106486c0ea4007800e1eb2039c00700e50b1e00382c6864f001c41f4325800e1632191c0070ad50c860038f32863b001c56b431b800e3dda18cc0071ad90c3e0038d6a861b001c5f4430b800e2f92183c00718550c0e0038d0e8603001c67d42fd800e35ba17cc00719810bde0038f4685e3001c7cc42e7800e3ba2172c0071f9d0b8e0038fd085c3001c7e442df800e408a16bc00720410b4e003902685a3001c80f42cb800e359a15fc007205d0af60038cbc8577001c66142b9800e409215bc0071d890ad60038e7a8557001c77642a7800e2e2a152c0071c910a8e0038e7c853f001c73f429b800e38da148c0071cf10a360038e768517001c7404287800e3152142c0071cad0a0e0038cbe8503001c814427f800e2e1213ec0071ecd099e0038f8484c7001c7ca425b800e3e5a12ac0071f3909460038dd8849f001c7cd4241800e2e22114c0071ff508360038d568403001c7fc41cd800e32ea0dcc007198906ae0038c688307001c64e4169800e2b6a0b3c0071e85058e0038f2282c3001c63e413f800e3a8a07ec0071e2103be0038f4081c7001c6a240ad800e35a2053c00715f902860038e0c8127001c6e2407f800e311203dc71d1a3d01c60f983bf0c0601d414b8b4b018501068a3804107c22a4c26983f107e601c42ce8ce519d6110c679407187c2134c20d860507e60fc454991470b3a01c46b18d5b1a861b442548247139e4234531407187c2134c20d85f70c0a0fcc1f88a93228e167403881f900324d0c885800d0156173403f81191eaa1dc403d886480ff103c5bf8169037214047f8847b085618bc36e9157111a3602038c4d308360fcc03885b722ae35f41008d4880e3167469285a91a5a10dc25480a08083001c0d5403980723adc01c816100e234dc7d083f1008201fc65a8dff055a3efa03fc07f210647c4623407fa3e2327a020c73907d24ebc0208231030617fc09f859680e300e47d0816100e246642ce83f1007210a403f80931bfe3efc123809584b2203a049c20f0072024c8418dda812700e40b193911fad01fe8f99199041e4e447d140718072058403883dd20b101c607e803982c200e41f8807f00e23b746da874d18dd01c603f8d07015a025413080a7012601c2056cdad23e230ea04ac09518ce0ab47614095a10647c4631407f9a0e480471483f100fe3b746da87b501dd01fe68383f100fe029c0b38eb280ff0fc403f9199041e02540569083272236da056c3a71dbd02561f880e31d8501fe1f8826123e6038c038403982c201fc08b916d228e00e41038095039a0fc408b916d228e02b41f480c70fc2216c520857319ad073601c83f1015a038c7e14095822e45b48a38039040e45cc10780950b8a0f5c1f8811722da451c05683e924be1f8204ac03907e202b404a80708073489c1f8803880ff01fc0b081cd19da352c1f890831ab907360b08ce107e24b0c699407f82c201fc0e68ced251630c20e6c3f109a616741f483f3275e106c42c81cd10ba14546ad84a91ac50736960820d0a9a206a03fc16107e201fc098cce5026233b203fc16107e208a40b083f104c2029c69e8161039a134c2b685b909da160c10785810d223d5423e80df0b4e01fa0e6c16107e20734114cd5d22ae0fcc6bd41cd82c20fc413080a702c20fc469481cd03cb4b0c6af41cd8b7205f40e683d70232087c9618d4e82fb4b0c68f4161839206bc0038009228e05f40b08fcd1c1a45ac65f4161800e05f408b914703ca006c036858d041e08a46228de90b8a0582114d0cf03b5079600381e51bb107be0038c8e83cb001c8a3817d00e629d40edc007228e323a0bec26102f907462e09152839b3d7c7a740418e7210a40638739039a02d40e89391041e01ac08a86c9008107467a8904509e219b4466896d150d010605a859d0b7213b49c88a85149e233454493d112da072c53f8041150d073639c8c7f19964e44107821f00d6045465541cb86860d1c12141c9800e3e4a0d9c5bb04a906be0038eb482fb001c0be92271ecd069e0038fcd27223f3a0bed173041e00f6003803d1f2d059e84c85c509123a6a0b1c0a702ce058c6f592c31fa9058e84c84290b3a47cc1f4817d0bfe058c960813f03063bc428a8a50830717fc0b182310b32193471393af0d8d05f600390211e82475c65d416799d24b0c6b940a7800e029c0b3817d1f7a02b4761417da3e608c491383e900d603c41364167814e34ca0acc1e504bd029e003815902ce029c7e680ad1d95029e0b3909902fa029c056d14722e6045c26983e9015a106a0bec0071d8a007479191d71939059e003909923e608c491383e900d603c40b38ee681e317fc078841a82cf001c21741599a760024098c3f3023f4b0c8e38cea81fb33a46b992c31ab101c607e8ec300e23f1207ed24b0e7200e47688ea91dbe)))) (q (q (q (ReplayFast.packedGroup 6 0x2868cc9099041e02841d38de081434e446f8408381061ce403f80830e724b6400d859d0142044496b91cf041e09640a780bf02fe091c8b583a7030204cc7bf417fa7223dba099c0f7113d028639c80a122d64c9462740a1a64a4a2c62840838e72020c8cc920121320fc410780a102fd03568418f8a8143028484183a7264a39d2050d3252722397a041c25b21321ce4041859d0c1a171412392d90636167407b80a102220352050c0a1065d020e09991cf0222020a099c01b264a069c099828481074c94142403d807a020c6ef81eb040e36f40ec81d7029e02fc28441d99b7a053c0f58207188202dc0ec84f1017e22b404980c702e63d8a0f5cddf04a2441c1f8811b1b7a058c0dd80931be906ee278851503ae17142a2416381263d8a041c03d0106058c03fc07f1ed9058e0a782070b3a058c0dd824703ae02fc12c80b3114d06ee8e98c8882c73c2c8b58c74814308641d34083807a020c050919924020fc4107816302ff07ac8419203024a39ca0b1c163207a091c2e281d704e9058e0dd80eba1063c3a050c25b002e3c1418d80a1048e171496d932524020a6a050c31b02c6024e05980ea810700f4888407fa2d6325201ec03d23e605fc041814f017e028403f809307d613c40ba86d7051105fe8f9817f01074aa4041417fa3e603f4072802120ee07f2072c3eb029e02fc14180b309e222fc36b88c4807b00f4110924b065205fc6248df91b3e02dc072417f844236f40638dcb2496053c05f817f016e4aa446240e581ca443a0bfcc4b02fe087c0254289829e028403f83eb03b202dc4af8ab3118908861308017220e47dc034820f01be08848fd8da084431b54025c5b907ad00f6025803d0652492c0a780bf05120882194d24b15e10a2606382891f5e325405b85730f350a2614491d314d90a262dc84ef06520a2453480b30692235c3038c9a865313bc400821f14d202dc3cd4221a496053c05f8af1018e053c53380b70f3615cc1104289816e07643ce82890f1900f61948111007a0c6c32a800b01ae048c88481ee807b0cc4178821f00790cc694581608653053c05f80c707d60ca40fe832f09de02cc462432fa64a0a8a194d32505350ba68e981ee83fb474c141404b802e01a410791f70caa00f41f8804b1e2e3ebc7c58b99172a01dc7be404ba722012a0f9d3911e31074630281f300324d4c83383e120ca4d0c20d802b09960f3c2e68675266102460488d36836730bc618859d0412066c0e88c3682fb13448c1413d845607c42ff829305320e04130813d16160562048c033012233840b5d1d3184902460048033012233841f88d2f07e6420c8b18d5a82630fc46a14091801200cc0a7859d012205ac1f8813081230024019814f0b3a02440b5c3e107e218140ff8051244602ae1e7830924110246004809107e234ca048d2c31a75021e0be8f1680ef087c27a856d00ae00948ab8ae10d3a1a4c1f7876d249e10d428b91db0ed201dc092846280eb087c0484039891e25f2019c0051d6e00e40028033039206cc6ed8075010e006c8b68a9307e20f840fc910b26860fcc006809d014a17342148ff080eb01d4043cf6922d6324203ac3e1220e04541b483f31cce0fc4549801703fa10a404382e900ea17dc20d849d02d60d54055926b1cde2cec80540759d0e01d482242e9a2ae47b47df4087810e3dea0fecf2503fa45ac63f41fd9cce0fcc7928f4d265638e20d9c039000a00cc0e483f107e602a40d98dff188e4c8470841b387e20fcc7cf91571f0d045e79c91571e9902a6302910707c207fc04e841a806734dc002c03900660014038c3f1035d001668380051b4e06bc1f980a9035e01c41f991072332480406f820f1c52045c20d847710a9045e2db85f7022e4d0c057910e822f045c0d987b51dbe47b475041b39df63b4c75341179d861ed476440a9815245ac078cec322ae3b22054cc6722ae31b2038c3e118c245ac75740059a0e06bc39c860524960fcc0028dad1b6636946d580710836020c2688db7036636ea038c3e1264230ea002c3f30b3a01c40338005010708c4078806a80cf181400b81ff00ce4192038c3f324960f84002823100d60444714807118ce07f476840718f6a3ae2002d24b0e7201c46338edf1d423b4405a821f056213d400240718e723af4038924b22ae13d46368f7b016a087c158800480e3455c753406780a2011e01580290db101061238d2e806700e42ce80410066045c04184d300ce45b41f883f322e6002c03885f7244e3d1471381dd08fe3d543278591217610ac319804705d214ac83a856280e3045c1f983f122da01c40548329065e46dc8f68cac865f379c9908dec865330f462091ed189502a6054916b022e0fcc8b9820f07e245b4197832922bd0cbe640915718f502a608b83f300e245cc10783f122da02a47b783298ada3d7c57040a99e4e455c790407189a6045c92580a900e2103a041c25100f74a2c0f7407589522cea038c117077e112403a403380720024020803307e201c403d8ce507e6174a03dc3f300e20fc48b58d4922ae350a038c3f1183a0fcc061403389a601042ce8605215a0fcc03d803300e2020c0618329065e455c67c432f83fa4c846a743299ef633fc0fec0b5132101c6983810d256e01c420740c39852455c61740338b3a0104269860507e601ec85680330107) (ReplayFast.packedGroup 6 0x442c006822b23764d740e440a7814e04c4085415fa2d60c1a098c26107e6007205cc1e51b05029e05383f907e63cd48a28306814f0fe4031809108ca01c42ce80a7001213340e88a9301723dca053c09107e60064232859d014e00741f1820d015a458428a82db0a5210a4528411780be086c17840c383ce0a5a038c071001e433404ecd07001f01c4007809d048e1674061410ba2d6309204ec0d5001e02741f881271ed5030e2148094817b3f6c9618fc08177455c09840b9896a4b9204ec3f301a9014e9458c88801f0354038800f031a014a046c5c10cda1b44449923d112d014e1f991ad0852000c2ff80530d4e015404685c10cda459c545408d87e2402a029c3f109f6045c353926f1fcd003e06a800f07e2014c04693211a6502368ab8c2880a70fcc69c400f81aa003c1f985ff00e202442ce83f10852023405c809d07c24bec0ff805308363b5c0b7859122ca35048468a2e81732a4c04ec2950fd502361f88015093e023404e85c115021054529409da2ae358a046c49f09ae219a00ad2c31ab5003e03880d50122057c0b3800f08520234302801507b642b49d793c3013a30cc6c58d7d02ea453c0b78a530e0a288a04ec0570ada02749898d80802b00546198d5f26420fcc6be40158c0a10a40af8015017a02ec05c85bb0d2a2a3452e84f5150902ee2b68605099a02ec47382791a0a3e0c41781b4817b030c61b84cd017716ec25a8a80802b15b430280570b3a135c1df80bb07e600549898d5a802b4c84473827919fe3dec00a810b234605ec9dc86768177030c0db8279036a09a2046c0571b0615b413c83ef1aa6239c22a83b31a0235ec085808c8173358c9908d80813b16ec34a8a531c3a29ca007c42902e218141f08a9303fe02f420d8053001e02740b78165017202ec8b280d72152294c4818a2314ae1be40ef4171818e230c43441678122057c0b3842902e24a6461941718a5a031c02b856d09de16e45428a4f0c0e106453f804b07de12d42338037186d059e29692c31a660f747fb415f87e634941f891571a3d054617090eb05bd053600e81ee81ab01c400491ad039101c6945814d01aa01c4644908307e232320a6c07b00e31194002807101aa03ac0a681bf1d3505361f084d3083617dc549814d02323d5423f86bf21761b3411f848107210536463865b081d03ae00e81ae80ff07fc03f40d580e211940c680048113007c178407f87c218141f88051083602ac269922280e301c406a807f25161194002807101aa03ac0a6808918c2081c2ce84d30fca04649ae815d01d2054412381d704b223720a8c0e919421de4628408998ee317c12385c509a602249ae815d1902470c626408989a631e40e283950732321c35a85fb011105360a682ad1e16062c7b7414d829a062c64b414d98ee43ac64140eb83de0c9486740d582be01c406a825b01363aea06ac15f00e20354075929901363182075c07101aa4a640f740d582be0cc404d928b18bd026e26985ff258d01c6232800500e2026c06a8465037e001206ac01d029a03ac06a8fc322ae0fcc7ed40eba0fa1f9408c818b08ba4b0c7e2409b9e2e026c0a6868e813703ac04d414d87e2007204dd2c31e4101c6130806300e2026c0af86c1267a08bc919814d035e17fc31086bc829b08bc99e86c102260ecc95b80151eaa2b0c3b9865703f60b3c160409b80e2026c232800502be053402a817f07e249bc0a8414d82fe032608684d30bfe3d543af93410d760534215407188ca0014064815f02ce3aec714807102e20fcc3ae8eb882e34b0c1364167845e1b041d9811915860dac8bb824902e202ec855933682bf119400180048193026c2328005019238a40b383f100aa057c0a8d2c31da103262ce817f09a6000c1f985ff019201542ff815103023dea064c6b5077e032485091a70e5a0a5c32981f68303459c7c185c10cda12a454c417fa4de0c6a0b3c31b02a30874315409b88ca00140bf81510136059c269824d0005059e14d800326ba1d740b3417f9e2e04fc1f892c31d41054608680fd09a63d543af93410c9e000c21585ff029b18cc19d850b2499026e78b80fd07e20fcc7988ab925861e0a041c3f5002101b60198091010605fc9458329029e02fc0c0859d1912026c12c8247022202cc44f9203024605445a680d7116e002c1a6806c8137053c05f814d0222026c6454181a51602cc2ce8c7704b2091c3c8417f81060ba40a780bf029e0fcc0a2817f016e1e2c09581251c9905fe059878b0256049462c4163816620e43c5414d8586194432b8b6682674c94143409b81660532041c03d029e167404183f107c2441c900806707e6046c0a2809b0bee106c12c84d108ee43043708133048e202a099c9290256049472d409b829e051404d813302c63c043e24163824a1f12099c0a122c63dea050c5bf048e254204dc16301363c82041c03d002e16740418259064a028413e813302fe0e5c042c111029e02cc07b889f101602145f9413384fa04cc0bfc31b1e0a0bc2099c397063e0c942ce8259029e202c2aa87c1024a0a92050c08304fa47b407e4083802e47cc102865506360bc407e827f048201dc133403d807a020c6ef80830e72028484c813325b2006c6f0856d0ba2083c96b8219264a3652099d2d91ec631040998df1239e04449928d92826713b49c881cb1e9d)) (q (ReplayFast.packedGroup 6 0x4a2c00580452132011401d800b014e01bc027802d093e119403784290076003c2ce82590082273420a89d6809f30bc1f881171ab6047c6bd4045801e00b4005814f00de02747138045009e016408484650852167403782591912322c123810511dd0166022804f00de002c0a7809d005a389c64580cf189d013e037814f013a441c06f918d005901160538c930b3a003c03782590076029c016846507e210a47b58247008a0f844e640459e2a3e240dd8fa8807700ec007916b04f900ee0a6800f805a002c00780350076011498393b3260e1ce469d8d41016a0692022c00b005a1194053814f00de027421891cd01be04248c680448077002c01d9099001100ee007802d0016053c03780d508624734084810a801f002c053806f0b3a003c2ff803b0e7208ac9838053276606ca01dc02d0016029c0a7806f013a47cc8e680df021225a48b78c92801f00b4232800b014e053c037859d0076003c16583070456127c0f881e9026a0c9c0bf84d908522a0a01dd1f303dd00b6945803b005a324201dd28b00b2134c027802d029e01bc019800b00ba017c074815d00750166016807a809f013c005814f00de00cc02d800f045600b4053859d00b217fc04d930708524ecc104928b199e332436885c1151d016601680592516073202cc00b00de053c019805b001e00b41308063014e04dc1f580550b3a08ac2ba814f00ba037c0808f450636066c1d986c10eaa2184422886310ca19bc02c404f8016053c037803300b6003c01680a7009e026c7cf404f814e098a016c59d0016053c037803300b6003c01680af022e0fc4027816721063e1a027c59d0016053c037803300b6003c01680af009e0fc426980bd048e420c12c881109523e4402d805d00be03a43e988e0817b00b42ce800b029e01bc019805b001e02bc1f88f6522ae013a057c06f00a5013e016804f0016053c037803300b6003c08b80a707e202f48418f88809f002c0a7806f0066016c00780ed005b053c037803300b6003c00580a702e2007411581f1026a05fc0af802d05ae43e426c82d30852462a016c15f003a053c037803300b6003c2ce8171001608ac0f8813502fe029c0ba802d22b202bc02a8181031205bc0b2828f211a013c4c6828b26b247aa0c4c01d045607c409a859d031212a4368866d154242344ec4189803a00b48ac80af045607c409a898d051605749ac81dc830300740f88b9f0456091414782a70756213a0bac59d0809057e005801d029e01bc019805b001e08ac0f8813502e2029c16882bf050219b49618229005a4564057898d08a64d64148849d02ba077204dd3070135045e54983e10bee13fc0fc910b11ca41ac2c940ed8b3a014e11585ff03e24abc58c829307720eac015c1f1045600640c091ba8017002c029802b192e45ac7b7402b80de053c015805b006603b4005849f08aa11b406f810500d608b47bf40ed8016029c7d5400b80de053c015805b0066015c2b6931300a601bc0a7802b00b600cc053800b003645b439c92d1217a037c7bd8c9322fe45ac283400b80a6029c005916b23da3202005c11707e2029c7b580a700a6045c015806f029e016c01984650852008485e8109001601ac1168f7b23b22462010c56d031213d4068845b12d206f4010915d20da0dc413c8e8d03a63a4c7bd86050199014e037814f0056016c01980a7002e441c73383a301be014c7bf918d019e3a3a029d10701be46347bd80ed22fe116c71d873903da396a015c02b00a6057c8b58c9682bf00ac7b78423005634f2045c3f10171014e02981170056022c0af908307e23e320afc3f122ae3f12045c117014e3f741f89083201d014e015814f00de003c08b80a726a6000c0ea402b814e015c2b6802b0116014c0af931321d63daa0afc02b0116014c2b680a700ae4c4c617916b1a91014e0a7806f006643ac029408b8ada053c0378057003e00cc989801f014e34e2015c117014e057c015808b07c2119482c408b8ada015c1f89313031e0632015c15f029e01bc0078019022e029c2ce803302ea2a4c1f082a903f24d0c719910b001a02bc01585cd079e022c8758f73034612a459d81e322ae3efc5d88e55032a0bca0d1cfd3177a088c1798f7b032a263472d417580de053c019815f022e029c1f8818f00de053c01990eb22ae05d47e1418fa1d602f20afc56d029e01bc0078117014e015c2ce9353003e057c0199313031b356c9618d7a83170f849a1415f83e24d4c00c8a9307c241948338605221600ac2e683ce822f045c178806f029e016c01980a700ae15b49898262822f062c130801d022e057a0c5c27d029e01bc0538003059600cc187845501a1042e18d832304864264158810a8303071c12f410b81a60a6a053c10b00de053c053818107e61ce400e418187e6053c03780a7002e007495c831b23e6016c0198e67064606040768b8d0535060606782a2804f0d7401340ed843e03b20bfc019034505ee2f2801082170fcc03d40a7814e042c1f981718a5a063a085c071014e042c1f9817082eb4e44961902a82e311942ce801d03e210a40b8802d22b202bc02a8003045604d40d2825482e300740f8801900aa0f8c27b800312ba00ac11581350a52068c528853914a9042e053807107e6042a0b3cfd525863efa098cfc525863f82085c3f9003a07c400c83e30006) (ReplayFast.packedGroup 6 0x5403790dd012202047b440258092011c014800f0aea00541f890991eca3c2c012915d007500a623284290052167400a806f012900a600a91e90081003e00a859d00de003c1238045010e016c03b8465007a01b400d92d91efe0e5c04e81f904b2021488383e1009a202c9a1802912f902161cb9325010a0a8a04ed28b001e011417c916307e63342043c06f00ee119403dd0dd012101160078247002a002c2ce806f008a016c03b846500da4b64050807b063648041f98259028a3dec09587c080f7003c022806f00ee1194050928b00b601b496c801b264a47dc6294077801e01761238015001616740378429016601da022c00f00de011423290eb01210116007801500de017404881512106011202ec00f0093091c00a800b0b3a01bc03d404587e2041a007d28b002a003c02e8ca5008a48049204045802a003c02e928b194a0b948838fd7096e494472f810f07e2129489a81311fba01241f0804480bb003c02d801500161674037805d08ca00f4036801b25b23d8c023808707e2441c90083e103f20fcc9a18e33001a488c05580a50052028c300897d059a0c2417d86e10a1e190423c81a0810f003c02e8047002a4a2c04383f31941021e00a846500b601bc03692d91ec603dc0aa405d801e4a2c00a805d010e327c1f89199220e3efc0b3820f26b60f849928fd31cb201140878f730092051a043c0f9096e0054073800f00ba10a4945800b231a021c0459199046609ec7b1408b896e328462880bf09ce02cc7b188cb0d3e132c36488d2810f00542b684b701ce4a2c005806300f3441c0278f63021e390a031c42918a202fc63b80b309ea228c087806280bb0054214859d00de0b8425b80e701f20a140278f63021e096419288ee801f01bc0078465012203d4007806f08ca0174048400f802a002c0378429010e0244059800f0b3a091403c4087802a47a47b44081a13201b203dc0b300f311942148077901e019c3cb407181f20552033d22304ba0b743c040639ec60b6434f8586808f005413e40458c02117a00ac01521ba4a2c00a806f00aa005402d806f00e2002c025804526a63182022c00b25863aca00cc2b10485005600a80b522b6005600c806f002a011439c809100ce12dc232818704c2002c21480bf016603e44518121063e089c4578047186608942ff836308da1cec4678c3108b21df489a80990b824212023c06f002a011439c809100ce12dc0058019017e119421480b3119603e48c68c2f099608f461b4019808a00549a981f100de1ce413080630016167400c80770bfe08ac14c8293070204f49618af902b100ae1c08b4b005500669a981f10032011a03bc015008a4d4c39c80b9002a1ce403b806700de02440c380f900de02448c684b7016644d4684846d2232026434a8457010206c40a4863f258609da03bc015008a4d4c0f8801900161674023806f002a011439c809100ce12dc9a9827b0171019e00a87390016341a02cc0650549013e25b827a8097002c0d7404580121ce400a402181f202cc25b913501321a5434f814903610056005859d002a14b4022804b07e200b4027805900ce00ec25b846501a2115413d8077045a01ac08783f3004101de1f98b1080cf31ec8ab83f3190101662ce800b005a3182027c00b008a012c2ce8015005a01bc0368c90809701bc048846500e212dc00a80450a5a002c214804b184602fc05988cb007603e452c918d186e132c617404b80de02442328605001616741f081ff0836014491183f1079e0fcc33884dd0185011600480150a5a002c02284650852012c0278161017e02cc07c88a3007604cc13c810f0635013e25b852d03fe013c01d84f501ce0dc413d831b00ca0a2c30180cc809f47cc25b82f7171a0a6c89a80650d3e0c6a025c00b00f606aa022c009002a01bc019806d06160c34077804f23e6081416f8201264a01dc02c828c807703e405984b708da44d404c8459056206c40d4815a802b00ec00a806700960114118806b01be01e411885ff00d6037c25b84730d22166203cd18d00160fcc6364045801602fc2328429018e01e425b808b008a335c0598086808b02fc27888cd14fe293c0c284190089022e06380b31906021e2b988cc80f3002c630404b87e2154c8f99199220e083c06f8079096e012c2398faf0d3e3df2025c07903e6012c0498f7e80f3002c7548ebb00164c449618ede80cf0054005806f006601b42148067017e332463f80b309e2024c99288cd1956315c56480c680cf154c8f99199220e083c06f80b31f464e440bc8098802b00ec0378071012212dc232800b00ce15d41f88087002a18545848b051aba11b423980b32232026403c81b1249e116422b8081055e0acc0d485190a2e055c30c81290591005625283f30029019e045806f012211942148071096e031c4618a7f0016019c30a918d1af629642658d8680cf230c06384290b723fdc20c8a848077002c01d816101ca06aa027c06f00da073201dc04f23e6019c03d809d00ca00ec18d409d896e039c152407ba3e6002c09f82e704f22e340d6831a80cf013c037803300da03bc992828d01260166032831a809f01bc0388091015a4b0c10684a507f20b2a023c3e10c0a41940239342805b0fc401640458b722a1201dc4b704f60bc2016c3e100cd002e00591ad0059003e020880e8017))) (q (q (ReplayFast.packedGroup 6 0xc4269832d083d00c636081191ea900ae00f909900890096007801f0002004c005806f07e60094015903b07e2018a015c00f0026007c000800b09a6489c126802b028630d2015c00f0026007c1f8922707e600a40648031001e004c00f84d3049a0fcc000800b01d200ac9368f7b0eba39aa015c00100163d643ae8e3e804b00940298ccc804b08ac2ff809b06de4abc0f8802b0525003e000800e803f012c00f80490026005c85e83a300490136000800b1fda0cfc73540258002002c012804d009f033c729404d800201b2025c01f0026451c024d28b0043000403a401f808a00841f883f300de002c000800300920004005801f21d63f7a00fc013003e43ac093404580020112024d04b22ae406a012c0650003020c1fa82f107ea0ffc945804b0092002c02b8025057a05a418e81cd050e115424f812f07de15bc2b88493092a03141ac850508661b4c34d813900010096009801d004a027c18d81c9058e1a7c23880f30549012e01280130212441c0f74049804a076c0094047803a0af201dc3f3006334cc8ab8d38804b0fd4010d28b00260024010801d05f2004c00e90eb0305008600480890027002c0098ebf07fe00841f880131d72004c8ab8eb2804306bc009c00b007600840098c99247e394a009c031004a00ec009804718320472023c031002647cc01280df004200ec08d804d008e0fcc01d8021004a037c018811b008e002c037814500b201c4033404780160a7c18d80b3024a0e5c0a9402580160084012803b008e441c05980bf00de0fcc02e40478016012a012c021007600941f9803b004201bc0a2800b00b2013c3d240258016009418c403b804201240098031004247cc175803b008e0fc41f9806f04b210a40058077101e07048ab8fac80ef002c7e391571fbd011e8f9800b05720b8c020c041063500ee9008031808e00860418013804200c41cb803b00260984059842904a60dec4234031802600c4036403b806200ec945807580163262036c00b1f0100ee01d83f3004200c4009806d240201d41cb8261001601bc0a280590f860dec0a5407580164c94735406d80760fcc018800b00da01c62558fac80db004c010806d002600c4010800b16a23552036c1cf16a9019e13087cb09a2153c365406580163e92031d1572011004e01d83f3002600c40058fa500e23eb202ec14500b21e2a009c0310026046c883804980161cda009c0130062002c02480631b110126018801300920e5401090eb00b9004e024803b00620084130800b022605f41cf8b6917e60fcc059839f0226119418f806f26ca0bb406c80d706220d341a7834b07920bfc009819f1162229445988b50c7a04a40f04063a5123a52024c0490062437400588fc80bb002c02780b31a0604940a94059824a04ac748404f81ea03846814049807600c4010800b00de02cc024839d02fa363407a811304c21e24707806701821eac18287a6809300c401080b3009203d4130806f0f26019c065880a8093044c3d7404181fe12dc0598040807700c40074039869a092a018c3f505d200ec01880210852441c06f815501661e5c99283ff220e00e40878e4c807309847bd83970072211a020c39702b500ee01883ff220e480406f8155264a3932010c02100760104024800b009a4a2c653404d801648049928e60809300ec02483f523a6060a024c3ff00760084020804907e248049928e5b22ae3952024c03b04f9010686e803b0082002c1ff8d4c808300ec86e8d490176038a01dc0210076012402083f3009a002c94582ba8083012401d8021001601bc026873924960ca405f814502c601048e98cda809b1ce4883924b2402037c00580b3221e026473582b11c7d012e992829e809300ec023d0dd008b011400583f3063101160058d7f00160c648ab83f11ac100ee1fa803a808313d48e9932500ea314a01dc02100620ba439c924b24020c6c9928093053500c686e83f50011008686e800b004200c47f28fd91a9a002c8e98ca7220e12dc92891351cc21a7c09d4031804200c417083f11f7e455c1ff8fd2806300ec86e80210062010425286248083494403c403ba1ba0084018802123a603e42148ca5030612dc92884a508da022c1f680628063351c252846a8043002c0108fa507ea0722010d0dd0076002c01880211f6a12dc0058553220e037c14e8f808043008417887390aa63dfc1f984a501263d5a010c4b707ea4944010804104f60c6c032913502ee06c4348828b0cd217c41954041856a0194027831a80430fd429684b700b20c6c8c480208063437400580411b12002c25b8045006235fa022c319096e44d4348869f0d2a35546c6860709960ed439686690361010686e83f5061e12dc89a86910d3e1a5418d82fd076a17c40d8866905a900ee01d8041017e1ce40228c7f264a315c04982ef195501162148b4280834a2c616403b8016474c0b5803b07fe12dc05f8429008202cc26d88ca8083002c8e983f50077336c39c8c85017e10a40598279264a03e46598c5d021e228a014c3f500fd0096944829e802b02cc227400f849e002e037800b001e005401982130049005623284290052167400a806f04b20fcc86d800b00520fc4007801501e100a6007804a804b002c00780151d5d003e037800f004a00ec02d808100ba00a201dc02500de01ea014c025001e) (ReplayFast.packedGroup 6 0xfcc2008048803b06e400982ab003e0072016c017001a019a014c047003e0af200dd09901fa006400d80970549009e01a80be8037001c00c831f01b6006418f811100361cd48ec401b80320c7c013811116ce156c150801a804f100400b401b802e2d249008191017e006418f8111239e1a1427083fd063e0f941999177062e44fc013865f00e5006600d801902e60c6a013c8df1152023c4a2401b800e00661fb8017810602140248017239a016c00d8019029e0fcc0848033004e3dec7ae80b2804f033c05740198036005c00c80db00920fcc03b80af228201b200cc01723e6017400d8017239a037c39c802700fe006402b4027804a005c8e680df23e61ce41188021016210a405f88af006e009a010c3f30091006e00b91f305de10c400d80a7264a025200dc01723e6492c2188077016210a499340178036005c713807702e6008200bc029002e006c03580df013e006404d4029802e425a010d1f90049007e02180488037005c8cc805c802f00ac02483f3002e01241f8805d00da4c8403a40178092005c11b8239220e006c1f0846915260da40b6809b003e027c1cc8060803708dc04d8239013e066403c4017846e012400b83f1005601dc00d83e1013601d40dd80788037012411b83f30136005c11b823906d2006c096802b220e00a404f8397004100a6247912d12fa28c402880dd07820c4c01c40218562207200fc81d0562027a00dc049002e016c00d85f707c211a426880408037119402d801e802f08dc04d802b0092017483783f100e90036024800b801600348fc80008017002c02e400d802e0034000801b00ae1ce4273809103da01fa00dc017000200348f6827901220bbc03f4017801a000485e801b002e064c04d8279013d005e006802b217a006c022400d80020034057802122ea005a010c0af0ada0e941f9806e802f0004005801701a6027200bc19301a602e2006c00d0002002c8f6809901a60292006d2d10002002c006809d01a602ca006c1ed00030004005805b00660094006809922da044499280a6801b016c01983f1130a01d2000c00123da00aa000c00d2496064c177807b264a0002006c02100b600cc39c832907e20fcc0268093264a02ca005d199041e01242ce856d00520084006800b0b0616fc2dc85870d3e3d8c04080a90059002e8cc820f220e002c08a85530ada160c2df80ab264a0242006c04907e600a401d84eb0042012488380df002e15b427684f5007a42f402b800d00b100f68c688e7014100ee2758029004201241f88017029e13d402692d1001a12dc276827b010100a68cc820f00920fc400b805b08ca43d4019803d005200ec1f9906309d6003427a804c801b0f840fc818b1c66003405182fb23c10136029935b009901168f6809a804f12940264015843600aa009d0dd03de004c18d80070a360022009c1ef002a03f402280270092010c0094045804e4a740044027a1360122009c01300110056003814f03de01240228043002a4804883801708f601a4013831f030e011421d804903420c54975807c802b012402180c3063e061c11d831f030e0052061c31f19ee084407140018002366a060c0011c0902f60008df0817700046db40b98002310205ac0011c0d02ce0008d94815f00046c840ab8002364a053c001187102960008d8e814300046ce409f8002375204ec0011885026e0008dbc8133000461e4095800230ea048c0011b51022e0008da08113000467040878002386a042c0011bc502060008df880ff00046d5407b800236c203cc0011bbd01de0008da680eb00046eb407180023802037c0011b6501b60008ddc80cf000470c406580023822031c0011c4501860008de480bb000461f4059800236d202bc0011b49014e0008dc2809f00046f0404d80023722022c04d00120114027831b042e0c84030404f809e46b4010404f80923ab4027933d0549013e9448049008603aa026c049008600740d7804d2402100401084a504c5013602482a50802098c0248043003a45040d74045808a0122025c04b01d20c0a025c0e101d20c02024c00104a10116021827c80831194020804501224c648cc910702364b8420d86e1223501162328032808300ec01085b7083600042e484d11bc900ee1fb802b8002374a003c001000d00960008dda804300046ed83f70391007e01e80328027085c13e400784a2001c007c40107fa010c0f782632642099a003c1c9000e00fc009800f0042306400f402180260adc00780bf003e02cc07c842911464c940878284803f0adc8f480e28027004c0d7800f003e3064004401f885212dc05f80b31196007c27186b70bea19644678021115e08e48fc8306804309c41378265117a22ac16288b8803f0fac45f4013a3d206ba007c27d008206ba003c1c9007e001c8d68e270011001e01f800f2132002484c831b00260b8410b800700c1004e272831a801f03f41fe801d03de099c837827c8017043c8834001a516009401091ad001e0fc4015910701be007c0098c191cce0004005804f009900ae01d800e804b00940158429001600047ec806f04b203ec407402b805600940108045083e004c00783f1008a0124269810d08fe4d3c327842b0842035c091805f240e1aca024c00f0026134c00f815d083d01160099147008900ae000800b1f4a00ac009801f001e)) (q (ReplayFast.packedGroup 5 0xa007c00b003500260058009001e00340bd8039006a007c26a800500224c5490a4011815a083401a8029086e0c641f18a5b14960104291400f801e002600685f70011003e002800b015a0094106400d801600fc12a8015082e06bc0078015005a004c0088037016e009c006879d046a09c43c7400d805a004c01b80b7004e00343ce826b0f2200ac0e18016801f00541db81af002a0edc18f801900260ea43738011005a1b042ba8465016e009c3d0879d0c261dec3ba873f0efe00840ae804b0f120d743c7826504de003a010c7250e321e7c3d182f50b4a003e3c6800f0f2100562ba8465007600540a7800b0026007c01786e7006602dc01387a10f3a00f4392871900621e7c3d1863d0d061a843bd87750e7e1dfc2b485a50f1a1e4417f8020807b053c0098027016e00b400d831b0f3212ac27482ca80670054005802d06360e5c01b402f802a053c005802d06360e5c0198036802b00bc0058014805f002c021848700360c6c01781af09aa00f2021c00b00360024262803b8d6a00ec7c1800b003600f201fc01f005d00860e180208063002c01f86b5003616642c984ff006100fe00f831b003600bc01eca1705f900ee00f800b005d00060058000806f004c0a78027224500d6009830280570b3c1668036804300d40104017806a005a012d129004900a600f8028804b0014889802b26420092015c01f0055003e007911680030004007803e8073003c0814037801e095a019c00f078d00c6007823a805b003c13e402b801e3f02012c00f1ec90086007820a802f080c007c00107ee003c0004015803e098a006c79d0f2609cc3c6400b87ee0002002c3fd0001000e00981ae8003000402483f50019000601280010016012400b8089005a0fc401c4001805a002c000846500060014042400b80020084005801500bd002e000802108ca0224005802d000a018a005c04900160fd40424015841e0054015808922e602ec2f5821500fe4b6402b402b802a086c0274015841e024405e9173002a0222010c02b002e02240108217000200cc0248031013d00ce00b803d0111008600b8032800311940248021006e00b404290dd0112005c000898507e20302010c021005b0fd402440218042005c02140218042012486e808907e200ec024920107e21194000802d018205040454043a1ba022201dc0b526b6021a01cc03900760152020c6330c3e10aa01ec213012100ee00b808900760fcc030844d00d900ee35a84d1032e46e201cc0b5002e02242ff8055004200e4038808d00c900ce02f8088801b00cc042800d002e013a01cc4d1195100de0f783f700b900ce8d68088803f) (q (ReplayFast.packedGroup 2 0x1c0008003000a003c00685f70a22002401381f48013003400485f7001f000c8a28023000a099a004c00f00120034005819d0071000e005800504ce000c014800d02f600b400f800f001210dc008820f042e0c6c36081190eb221dc42b83e30aba17d443a801d0eaa1ba443c4011801e017c00440038016) (ReplayFast.packedGroup 0 0x16)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30157 : (runProg 6 (evenMask 217) (s30157,get4 s30157 0) p30157).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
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
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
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
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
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
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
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
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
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
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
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
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5902 := (m.poolC false [20] [24, 58] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 20] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 20] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6407 := (m.poolC false [20, 29] [58] 0 0 (by decide))
  have Z6413 := (m.poolC false [20, 34] [24] 0 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6433 := (m.poolC false [20, 51] [24] 0 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6435 := (m.poolC false [20, 51] [58] 0 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6445 := (m.poolC false [20, 63] [24] 0 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 51] [58] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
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
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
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
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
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
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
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
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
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
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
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
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h21 h34 h36 h38 h44 h72 h74 h85 h98 h103 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u34 (R u10 (R u1 Z44 1) 10) 34)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u103 (R u101 Z1889 101) 103)
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u39 := (R u103 Z1958 103)
  have u42 := (R u44 (R u34 (R u10 Z2132 10) 34) 44)
  have u57 := Z2912
  have u121 := Z2913
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have u162 := (R (R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38) u42 42)
  have u194 := (R u162 Z3632 162)
  have u195 := (R u162 Z3633 162)
  have u197 := (R u162 Z3635 162)
  have u199 := (R u162 Z3637 162)
  have u201 := (R u162 Z3639 162)
  have u202 := (R u201 Z3756 201)
  have u180 := (R Z3799 u202 202)
  have u182 := (R Z3816 u202 202)
  have u200 := (R u199 Z3823 199)
  have u183 := (R Z3824 u202 202)
  have u198 := (R u197 Z3854 197)
  have u193 := (R u194 Z3866 194)
  have u196 := (R u195 Z3868 195)
  have u192 := (R Z3888 u196 196)
  have u129 := (R Z3317 u193 193)
  have u132 := (R Z3352 u196 196)
  have u134 := (R Z3375 u198 198)
  have u135 := (R Z3382 u193 193)
  have u138 := (R Z3417 u200 200)
  have u141 := (R Z3441 u193 193)
  have u144 := (R Z3470 u196 196)
  have u146 := (R Z3495 u202 202)
  have u152 := (R Z3546 u196 196)
  have u158 := (R Z3601 u198 198)
  have u163 := (R Z3642 u193 193)
  have u165 := (R Z3661 u193 193)
  have u168 := (R Z3690 u196 196)
  have u172 := (R Z3726 u196 196)
  have u174 := (R Z3745 u198 198)
  have u175 := (R Z3750 u193 193)
  have good : Claims4 f s30157 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4807 u8 8) u72 72),Z7775,(R u1 Z9 1)⟩,⟨Z1035,Z5636,Z1035,Z1035⟩,⟨(R u103 (R u101 Z1999 101) 103),Z6668,(R u103 (R u101 Z1999 101) 103),(R u103 (R u101 Z1999 101) 103)⟩,⟨Z2902,Z7140,Z2902,Z2902⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),(R (R Z4886 u8 8) u72 72),(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨Z1232,(R Z5798 u42 42),Z1232,Z1232⟩,⟨(R Z2378 u109 109),Z6801,(R Z2378 u109 109),(R Z2378 u109 109)⟩,⟨(R Z3103 u108 108),Z7376,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u10 Z688 10),Z5147,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u91 Z1426 91),Z6082,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2582,Z6928,Z2582,Z2582⟩,⟨Z3277,Z7483,Z3277,Z3277⟩⟩,⟨⟨(R u65 Z859 65),Z5412,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1584 91),(R (R Z6414 u21 21) u85 85),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R (R Z2774 u38 38) u182 182),Z7030,(R (R Z2774 u38 38) u182 182),(R (R Z2774 u38 38) u182 182)⟩,⟨Z3881,(R (R Z7586 u21 21) u85 85),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z4829 u8 8) u42 42) u72 72),Z7804,(R u1 Z89 1)⟩,⟨Z1114,Z5703,Z1114,Z1114⟩,⟨(R u121 Z2100 121),Z6716,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2933 121),Z7169,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4908,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5851,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2437,Z6824,Z2437,Z2437⟩,⟨Z3179,Z7402,Z3179,Z3179⟩⟩,⟨⟨(R Z723 u74 74),Z5188,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1501,Z6162,Z1501,Z1501⟩,⟨Z2627,Z6951,Z2627,Z2627⟩,⟨Z3306,Z7503,Z3306,Z3306⟩⟩,⟨⟨Z918,Z5462,Z918,Z918⟩,⟨Z1629,(R (R Z6441 u21 21) u85 85),Z1629,Z1629⟩,⟨Z2811,Z7065,Z2811,Z2811⟩,⟨(R (R Z4749 u8 8) u72 72),(R (R Z7619 u21 21) u85 85),(R (R Z4749 u8 8) u72 72),(R (R Z4749 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨Z176,(R (R Z4847 u8 8) u72 72),Z7839,Z176⟩,⟨(R Z1145 u85 85),Z5747,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R Z2221 u108 108),Z6736,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 Z2953 57),Z7319,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R Z5013 u36 36),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R Z1357 u74 74),Z5918,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u44 Z2453 44),Z6860,(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3204,(R (R Z7422 u21 21) u85 85),Z3204,Z3204⟩⟩,⟨⟨Z764,Z5340,Z764,Z764⟩,⟨Z1517,Z6316,Z1517,Z1517⟩,⟨Z2665,(R (R Z6970 u21 21) u85 85),Z2665,Z2665⟩,⟨Z3568,Z7540,Z3568,Z3568⟩⟩,⟨⟨(R u27 Z954 27),Z5505,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1653,Z6482,Z1653,Z1653⟩,⟨Z2864,Z7084,Z2864,Z2864⟩,⟨(R (R Z4770 u8 8) u72 72),Z7655,(R (R Z4770 u8 8) u72 72),(R (R Z4770 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u38 38) u134 134),(R (R (R Z4865 u8 8) u36 36) u72 72),(R (R (R Z272 u2 2) u38 38) u134 134),(R (R (R Z272 u2 2) u38 38) u134 134)⟩,⟨Z1201,(R Z5772 u36 36),Z1201,Z1201⟩,⟨(R u37 Z2291 37),(R (R Z6780 u21 21) u85 85),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7341,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u10 Z672 10),Z5083,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u91 Z1390 91),Z6016,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2486 u108 108),(R (R Z6888 u21 21) u85 85),(R Z2486 u108 108),(R Z2486 u108 108)⟩,⟨Z3260,Z7460,Z3260,Z3260⟩⟩,⟨⟨Z807,(R Z5377 u36 36),Z807,Z807⟩,⟨Z1544,Z6370,Z1544,Z1544⟩,⟨Z2694,Z7007,Z2694,Z2694⟩,⟨Z3792,Z7566,Z3792,Z3792⟩⟩,⟨⟨Z1014,Z5582,Z1014,Z1014⟩,⟨Z1863,Z6594,Z1863,Z1863⟩,⟨Z2886,(R (R Z7104 u21 21) u85 85),Z2886,Z2886⟩,⟨(R (R (R Z4789 u8 8) u36 36) u72 72),Z7682,(R (R (R Z4789 u8 8) u36 36) u72 72),(R (R (R Z4789 u8 8) u36 36) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4812 u8 8) u72 72),Z7785,(R u65 Z19 65)⟩,⟨Z1039,Z5642,Z1039,Z1039⟩,⟨(R (R (R (R Z2032 u36 36) u38 38) u39 39) u168 168),Z6688,(R (R (R (R Z2032 u36 36) u38 38) u39 39) u168 168),(R (R (R (R Z2032 u36 36) u38 38) u39 39) u168 168)⟩,⟨Z2906,Z7144,Z2906,Z2906⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4890 u8 8) u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1240,(R Z5805 u42 42),Z1240,Z1240⟩,⟨Z2388,(R (R Z6806 u21 21) u85 85),Z2388,Z2388⟩,⟨(R u57 Z3118 57),Z7386,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z699,(R Z5153 u36 36),Z699,Z699⟩,⟨(R u91 Z1430 91),Z6087,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2590 u98 98),Z6934,(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3281,Z7488,Z3281,Z3281⟩⟩,⟨⟨Z884,Z5425,Z884,Z884⟩,⟨(R u91 Z1591 91),(R (R Z6419 u21 21) u85 85),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R Z2779 u38 38) u182 182),Z7034,(R (R Z2779 u38 38) u182 182),(R (R Z2779 u38 38) u182 182)⟩,⟨(R (R Z4733 u8 8) u72 72),(R (R Z7600 u21 21) u85 85),(R (R Z4733 u8 8) u72 72),(R (R Z4733 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4834 u8 8) u72 72),Z7808,(R u65 Z116 65)⟩,⟨Z1133,(R Z5713 u36 36),Z1133,Z1133⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),Z6722,(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,⟨(R u121 Z2937 121),(R (R Z7294 u21 21) u85 85),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4942 u36 36),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5857,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 Z2441 44),Z6830,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3184,Z7407,Z3184,Z3184⟩⟩,⟨⟨Z732,(R Z5259 u42 42),Z732,Z732⟩,⟨Z1505,(R (R Z6242 u21 21) u85 85),Z1505,Z1505⟩,⟨Z2645,Z6956,Z2645,Z2645⟩,⟨Z3314,Z7509,Z3314,Z3314⟩⟩,⟨⟨Z924,(R Z5466 u36 36),Z924,Z924⟩,⟨Z1636,(R (R Z6446 u21 21) u85 85),Z1636,Z1636⟩,⟨(R (R Z2827 u39 39) u183 183),Z7070,(R (R Z2827 u39 39) u183 183),(R (R Z2827 u39 39) u183 183)⟩,⟨(R (R Z4753 u8 8) u72 72),(R (R Z7623 u21 21) u85 85),(R (R Z4753 u8 8) u72 72),(R (R Z4753 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z4852 u8 8) u72 72),Z7843,(R Z188 u72 72)⟩,⟨(R Z1170 u21 21),Z5751,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u44 Z2233 44),Z6744,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2975 121),(R (R Z7324 u21 21) u85 85),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z621,(R Z5021 u42 42),Z621,Z621⟩,⟨(R u27 Z1377 27),Z5969,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2465,Z6870,Z2465,Z2465⟩,⟨Z3208,Z7429,Z3208,Z3208⟩⟩,⟨⟨Z774,Z5350,Z774,Z774⟩,⟨(R Z1526 u158 158),Z6333,(R Z1526 u158 158),(R Z1526 u158 158)⟩,⟨Z2675,Z6977,Z2675,Z2675⟩,⟨Z3589,Z7544,Z3589,Z3589⟩⟩,⟨⟨(R u91 Z977 91),Z5540,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1657,Z6500,Z1657,Z1657⟩,⟨Z2868,Z7090,Z2868,Z2868⟩,⟨(R (R Z4776 u8 8) u72 72),Z7661,(R (R Z4776 u8 8) u72 72),(R (R Z4776 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z4870 u8 8) u42 42) u72 72),(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨Z1208,(R Z5776 u36 36),Z1208,Z1208⟩,⟨Z2345,Z6785,Z2345,Z2345⟩,⟨Z3052,Z7349,Z3052,Z3052⟩⟩,⟨⟨(R u10 Z676 10),Z5090,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u27 Z1395 27),Z6026,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R (R Z2537 u97 97) u117 117),Z6895,(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩,⟨Z3265,Z7465,Z3265,Z3265⟩⟩,⟨⟨Z815,(R Z5383 u42 42),Z815,Z815⟩,⟨Z1549,Z6388,Z1549,Z1549⟩,⟨Z2698,Z7012,Z2698,Z2698⟩,⟨Z3837,(R (R Z7572 u21 21) u85 85),Z3837,Z3837⟩⟩,⟨⟨Z1021,Z5591,Z1021,Z1021⟩,⟨(R (R Z1868 u98 98) u108 108),Z6607,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨Z2890,Z7110,Z2890,Z2890⟩,⟨(R (R Z4795 u8 8) u72 72),Z7701,(R (R Z4795 u8 8) u72 72),(R (R Z4795 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4819 u8 8) u72 72),Z7789,(R u65 Z26 65)⟩,⟨Z1106,Z5659,Z1106,Z1106⟩,⟨(R (R (R (R Z2036 u8 8) u36 36) u39 39) u168 168),Z6700,(R (R (R (R Z2036 u8 8) u36 36) u39 39) u168 168),(R (R (R (R Z2036 u8 8) u36 36) u39 39) u168 168)⟩,⟨Z2911,Z7158,Z2911,Z2911⟩⟩,⟨⟨(R (R u10 (R Z480 u2 2) 10) u138 138),(R (R Z4895 u8 8) u72 72),(R (R u10 (R Z480 u2 2) 10) u138 138),(R (R u10 (R Z480 u2 2) 10) u138 138)⟩,⟨Z1249,(R Z5814 u42 42),Z1249,Z1249⟩,⟨(R (R Z2403 u39 39) u175 175),(R (R Z6812 u21 21) u85 85),(R (R Z2403 u39 39) u175 175),(R (R Z2403 u39 39) u175 175)⟩,⟨Z3158,Z7390,Z3158,Z3158⟩⟩,⟨⟨Z706,(R Z5158 u42 42),Z706,Z706⟩,⟨Z1476,Z6096,Z1476,Z1476⟩,⟨Z2594,Z6940,Z2594,Z2594⟩,⟨(R Z3288 u192 192),(R (R Z7493 u21 21) u85 85),(R Z3288 u192 192),(R Z3288 u192 192)⟩⟩,⟨⟨Z901,Z5441,Z901,Z901⟩,⟨(R u91 Z1598 91),(R (R Z6430 u21 21) u85 85),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2797,(R (R Z7055 u21 21) u85 85),Z2797,Z2797⟩,⟨(R (R Z4737 u8 8) u72 72),(R (R Z7604 u21 21) u85 85),(R (R Z4737 u8 8) u72 72),(R (R Z4737 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4838 u8 8) u72 72),Z7814,(R u65 Z126 65)⟩,⟨Z1137,(R Z5723 u42 42),Z1137,Z1137⟩,⟨Z2170,Z6727,Z2170,Z2170⟩,⟨(R u121 Z2941 121),Z7304,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u10 Z576 10),Z4963,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u10 Z1324 10),Z5863,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨Z2445,Z6836,Z2445,Z2445⟩,⟨Z3195,(R (R Z7412 u21 21) u85 85),Z3195,Z3195⟩⟩,⟨⟨Z751,(R Z5282 u42 42),Z751,Z751⟩,⟨Z1509,Z6286,Z1509,Z1509⟩,⟨Z2649,(R (R Z6960 u21 21) u85 85),Z2649,Z2649⟩,⟨Z3341,Z7517,Z3341,Z3341⟩⟩,⟨⟨Z929,(R Z5470 u36 36),Z929,Z929⟩,⟨Z1643,Z6460,Z1643,Z1643⟩,⟨(R u103 Z2840 103),Z7076,(R u103 Z2840 103),(R u103 Z2840 103)⟩,⟨(R (R (R Z4758 u8 8) u36 36) u72 72),(R (R Z7628 u21 21) u85 85),(R (R (R Z4758 u8 8) u36 36) u72 72),(R (R (R Z4758 u8 8) u36 36) u72 72)⟩⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R Z4857 u8 8) u72 72),Z7851,(R Z192 u72 72)⟩,⟨Z1183,(R (R Z5756 u36 36) u42 42),Z1183,Z1183⟩,⟨(R (R u44 (R (R Z2247 u36 36) u42 42) 44) u172 172),Z6767,(R (R u44 (R (R Z2247 u36 36) u42 42) 44) u172 172),(R (R u44 (R (R Z2247 u36 36) u42 42) 44) u172 172)⟩,⟨(R u121 Z2979 121),(R (R Z7329 u21 21) u85 85),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z644 u141 141),(R Z5026 u42 42),(R Z644 u141 141),(R Z644 u141 141)⟩,⟨(R u91 Z1381 91),Z5982,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2475,Z6875,Z2475,Z2475⟩,⟨Z3219,Z7435,Z3219,Z3219⟩⟩,⟨⟨Z780,Z5361,Z780,Z780⟩,⟨Z1533,(R (R Z6349 u21 21) u85 85),Z1533,Z1533⟩,⟨Z2684,Z6986,Z2684,Z2684⟩,⟨Z3615,Z7554,Z3615,Z3615⟩⟩,⟨⟨Z985,(R Z5545 u36 36),Z985,Z985⟩,⟨(R (R (R (R Z1787 u33 33) u36 36) u39 39) u163 163),Z6572,(R (R (R (R Z1787 u33 33) u36 36) u39 39) u163 163),(R (R (R (R Z1787 u33 33) u36 36) u39 39) u163 163)⟩,⟨Z2872,Z7094,Z2872,Z2872⟩,⟨(R (R Z4781 u8 8) u72 72),Z7665,(R (R Z4781 u8 8) u72 72),(R (R Z4781 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨(R (R (R Z322 u8 8) u39 39) u135 135),(R (R Z4876 u8 8) u72 72),(R (R (R Z322 u8 8) u39 39) u135 135),(R (R (R Z322 u8 8) u39 39) u135 135)⟩,⟨Z1216,(R Z5783 u36 36),Z1216,Z1216⟩,⟨(R (R (R Z2354 u38 38) u42 42) u174 174),Z6790,(R (R (R Z2354 u38 38) u42 42) u174 174),(R (R (R Z2354 u38 38) u42 42) u174 174)⟩,⟨Z3074,Z7365,Z3074,Z3074⟩⟩,⟨⟨Z680,Z5111,Z680,Z680⟩,⟨(R u27 Z1401 27),(R (R Z6052 u21 21) u85 85),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u34 Z2557 34),Z6899,(R u34 Z2557 34),(R u34 Z2557 34)⟩,⟨Z3269,Z7475,Z3269,Z3269⟩⟩,⟨⟨(R Z824 u72 72),Z5401,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u27 Z1558 27),Z6398,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u37 Z2708 37),Z7022,(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3860,(R (R Z7576 u21 21) u85 85),Z3860,Z3860⟩⟩,⟨⟨Z1027,Z5604,Z1027,Z1027⟩,⟨(R u103 (R u101 Z1985 101) 103),Z6618,(R u103 (R u101 Z1985 101) 103),(R u103 (R u101 Z1985 101) 103)⟩,⟨Z2894,Z7115,Z2894,Z2894⟩,⟨(R (R Z4799 u8 8) u72 72),Z7720,(R (R Z4799 u8 8) u72 72),(R (R Z4799 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R (R Z4825 u8 8) u72 72),Z7793,(R u65 Z64 65)⟩,⟨Z1110,(R Z5670 u36 36),Z1110,Z1110⟩,⟨Z2054,Z6708,Z2054,Z2054⟩,⟨(R u57 Z2929 57),Z7164,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R (R u10 (R Z485 u2 2) 10) u42 42) u138 138),(R (R Z4901 u8 8) u72 72),(R (R (R u10 (R Z485 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z485 u2 2) 10) u42 42) u138 138)⟩,⟨(R Z1253 u72 72),Z5847,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u103 Z2425 103),(R (R Z6816 u21 21) u85 85),(R u103 Z2425 103),(R u103 Z2425 103)⟩,⟨Z3174,Z7397,Z3174,Z3174⟩⟩,⟨⟨Z713,(R Z5163 u42 42),Z713,Z713⟩,⟨Z1496,(R (R Z6120 u21 21) u85 85),Z1496,Z1496⟩,⟨Z2613,Z6944,Z2613,Z2613⟩,⟨Z3300,(R (R Z7498 u21 21) u85 85),Z3300,Z3300⟩⟩,⟨⟨(R (R Z909 u2 2) u146 146),(R Z5454 u36 36),(R (R Z909 u2 2) u146 146),(R (R Z909 u2 2) u146 146)⟩,⟨Z1621,(R (R Z6435 u21 21) u85 85),Z1621,Z1621⟩,⟨(R (R Z2803 u102 102) u117 117),Z7060,(R (R Z2803 u102 102) u117 117),(R (R Z2803 u102 102) u117 117)⟩,⟨(R (R Z4744 u8 8) u72 72),(R (R Z7609 u21 21) u85 85),(R (R Z4744 u8 8) u72 72),(R (R Z4744 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132),(R (R Z4843 u8 8) u72 72),Z7834,(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132)⟩,⟨Z1141,Z5735,Z1141,Z1141⟩,⟨Z2196,Z6732,Z2196,Z2196⟩,⟨(R u121 Z2945 121),Z7314,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z596,(R Z4970 u42 42),Z596,Z596⟩,⟨Z1351,Z5874,Z1351,Z1351⟩,⟨Z2449,Z6853,Z2449,Z2449⟩,⟨Z3200,(R (R Z7418 u21 21) u85 85),Z3200,Z3200⟩⟩,⟨⟨Z755,Z5321,Z755,Z755⟩,⟨Z1513,(R (R Z6298 u21 21) u85 85),Z1513,Z1513⟩,⟨Z2656,(R (R Z6966 u21 21) u85 85),Z2656,Z2656⟩,⟨Z3512,Z7533,Z3512,Z3512⟩⟩,⟨⟨Z933,Z5494,Z933,Z933⟩,⟨Z1649,Z6471,Z1649,Z1649⟩,⟨Z2860,Z7080,Z2860,Z2860⟩,⟨(R (R Z4765 u8 8) u72 72),(R (R Z7632 u21 21) u85 85),(R (R Z4765 u8 8) u72 72),(R (R Z4765 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R (R (R Z4861 u8 8) u36 36) u72 72),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R Z1197 u85 85),(R Z5761 u36 36),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u37 Z2284 37),Z6774,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7337,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R (R Z668 u69 69) u109 109),Z5053,(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨(R u91 Z1385 91),Z5998,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2482 u108 108),Z6879,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3245,Z7442,Z3245,Z3245⟩⟩,⟨⟨(R (R Z801 u8 8) u144 144),Z5370,(R (R Z801 u8 8) u144 144),(R (R Z801 u8 8) u144 144)⟩,⟨Z1538,Z6358,Z1538,Z1538⟩,⟨Z2688,Z7003,Z2688,Z2688⟩,⟨Z3724,Z7559,Z3724,Z3724⟩⟩,⟨⟨Z1005,Z5569,Z1005,Z1005⟩,⟨(R Z1815 u97 97),Z6584,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2876,(R (R Z7099 u21 21) u85 85),Z2876,Z2876⟩,⟨(R (R Z4785 u8 8) u72 72),Z7676,(R (R Z4785 u8 8) u72 72),(R (R Z4785 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨(R u103 Z345 103),(R (R Z4882 u8 8) u72 72),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R (R Z1227 u8 8) u152 152),(R Z5792 u42 42),(R (R Z1227 u8 8) u152 152),(R (R Z1227 u8 8) u152 152)⟩,⟨Z2371,Z6795,Z2371,Z2371⟩,⟨(R Z3099 u108 108),Z7372,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u10 Z684 10),Z5127,(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R u91 Z1422 91),Z6068,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2568,Z6923,Z2568,Z2568⟩,⟨Z3273,Z7479,Z3273,Z3273⟩⟩,⟨⟨(R Z828 u72 72),Z5407,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u27 Z1570 27),(R (R Z6405 u21 21) u85 85),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2764,Z7026,Z2764,Z2764⟩,⟨Z3875,(R (R Z7582 u21 21) u85 85),Z3875,Z3875⟩⟩,⟨⟨Z1031,(R Z5612 u36 36),Z1031,Z1031⟩,⟨(R u103 (R u101 Z1995 101) 103),Z6628,(R u103 (R u101 Z1995 101) 103),(R u103 (R u101 Z1995 101) 103)⟩,⟨Z2898,Z7124,Z2898,Z2898⟩,⟨(R (R (R Z4803 u8 8) u36 36) u72 72),Z7770,(R (R (R Z4803 u8 8) u36 36) u72 72),(R (R (R Z4803 u8 8) u36 36) u72 72)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4809 u8 8) u72 72),Z7782,(R u1 Z10 1)⟩,⟨Z1036,Z5637,Z1036,Z1036⟩,⟨(R u103 (R u101 Z2000 101) 103),Z6678,(R u103 (R u101 Z2000 101) 103),(R u103 (R u101 Z2000 101) 103)⟩,⟨Z2903,Z7141,Z2903,Z2903⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R (R Z4887 u8 8) u72 72),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1234,(R Z5799 u42 42),Z1234,Z1234⟩,⟨(R (R Z2379 u102 102) u109 109),Z6803,(R (R Z2379 u102 102) u109 109),(R (R Z2379 u102 102) u109 109)⟩,⟨(R u57 Z3106 57),Z7383,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u10 Z689 10),(R (R Z5148 u36 36) u42 42),(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u91 Z1427 91),Z6084,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2585,Z6930,Z2585,Z2585⟩,⟨Z3278,Z7484,Z3278,Z3278⟩⟩,⟨⟨(R u65 Z866 65),Z5415,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1585 91),(R (R Z6416 u21 21) u85 85),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R Z2776 u38 38) u182 182),Z7031,(R (R Z2776 u38 38) u182 182),(R (R Z2776 u38 38) u182 182)⟩,⟨Z3882,(R (R Z7587 u21 21) u85 85),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4831 u8 8) u72 72),Z7805,(R u1 Z92 1)⟩,⟨Z1115,(R (R Z5708 u36 36) u42 42),Z1115,Z1115⟩,⟨(R u121 Z2106 121),Z6717,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2934 121),Z7170,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u91 Z546 91),(R Z4912 u42 42),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5852,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2438,Z6825,Z2438,Z2438⟩,⟨Z3180,Z7403,Z3180,Z3180⟩⟩,⟨⟨Z724,Z5189,Z724,Z724⟩,⟨Z1502,Z6166,Z1502,Z1502⟩,⟨Z2641,Z6953,Z2641,Z2641⟩,⟨Z3308,Z7504,Z3308,Z3308⟩⟩,⟨⟨Z920,Z5463,Z920,Z920⟩,⟨Z1631,(R (R Z6442 u21 21) u85 85),Z1631,Z1631⟩,⟨Z2813,Z7066,Z2813,Z2813⟩,⟨(R (R Z4750 u8 8) u72 72),(R (R Z7620 u21 21) u85 85),(R (R Z4750 u8 8) u72 72),(R (R Z4750 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨Z181,(R (R Z4848 u8 8) u72 72),Z7840,Z181⟩,⟨Z1147,Z5748,Z1147,Z1147⟩,⟨Z2222,Z6737,Z2222,Z2222⟩,⟨(R u57 Z2955 57),(R (R Z7320 u21 21) u85 85),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R Z5014 u36 36),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R Z1358 u74 74),Z5930,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2455,Z6861,Z2455,Z2455⟩,⟨Z3205,Z7425,Z3205,Z3205⟩⟩,⟨⟨Z771,Z5341,Z771,Z771⟩,⟨Z1518,Z6317,Z1518,Z1518⟩,⟨(R (R Z2668 u36 36) u180 180),Z6973,(R (R Z2668 u36 36) u180 180),(R (R Z2668 u36 36) u180 180)⟩,⟨Z3570,Z7541,Z3570,Z3570⟩⟩,⟨⟨(R u91 Z967 91),Z5507,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1654,Z6486,Z1654,Z1654⟩,⟨Z2865,Z7086,Z2865,Z2865⟩,⟨(R (R Z4773 u8 8) u72 72),Z7656,(R (R Z4773 u8 8) u72 72),(R (R Z4773 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨Z290,(R (R (R Z4866 u8 8) u36 36) u72 72),Z290,Z290⟩,⟨Z1202,(R Z5773 u36 36),Z1202,Z1202⟩,⟨Z2299,Z6781,Z2299,Z2299⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7342,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z673,Z5084,Z673,Z673⟩,⟨(R u91 Z1391 91),Z6018,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2487 u108 108),Z6889,(R Z2487 u108 108),(R Z2487 u108 108)⟩,⟨Z3262,Z7462,Z3262,Z3262⟩⟩,⟨⟨Z809,(R Z5378 u36 36),Z809,Z809⟩,⟨Z1545,Z6378,Z1545,Z1545⟩,⟨Z2695,Z7008,Z2695,Z2695⟩,⟨Z3830,(R (R Z7567 u21 21) u85 85),Z3830,Z3830⟩⟩,⟨⟨Z1016,Z5583,Z1016,Z1016⟩,⟨(R (R Z1865 u98 98) u108 108),Z6600,(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨Z2887,(R (R Z7105 u21 21) u85 85),Z2887,Z2887⟩,⟨(R (R Z4792 u8 8) u72 72),Z7683,(R (R Z4792 u8 8) u72 72),(R (R Z4792 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4815 u8 8) u72 72),Z7786,(R u65 Z21 65)⟩,⟨Z1040,Z5648,Z1040,Z1040⟩,⟨(R (R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39) u168 168),Z6690,(R (R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39) u168 168),(R (R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39) u168 168)⟩,⟨Z2907,Z7146,Z2907,Z2907⟩⟩,⟨⟨(R Z455 u74 74),(R (R Z4891 u8 8) u72 72),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1242,(R Z5811 u42 42),Z1242,Z1242⟩,⟨Z2389,(R (R Z6807 u21 21) u85 85),Z2389,Z2389⟩,⟨(R u121 Z3132 121),Z7387,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z700,(R Z5154 u36 36),Z700,Z700⟩,⟨Z1446,Z6088,Z1446,Z1446⟩,⟨(R Z2591 u98 98),Z6935,(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3282,(R (R Z7489 u21 21) u85 85),Z3282,Z3282⟩⟩,⟨⟨Z894,Z5431,Z894,Z894⟩,⟨(R u91 Z1592 91),(R (R Z6420 u21 21) u85 85),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2790,Z7035,Z2790,Z2790⟩,⟨(R (R Z4734 u8 8) u72 72),(R (R Z7601 u21 21) u85 85),(R (R Z4734 u8 8) u72 72),(R (R Z4734 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4835 u8 8) u72 72),Z7809,(R u65 Z117 65)⟩,⟨Z1134,(R Z5714 u36 36),Z1134,Z1134⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),Z6723,(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,⟨(R u121 Z2938 121),Z7296,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u91 Z558 91),(R Z4943 u42 42),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5860,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 Z2442 44),Z6833,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3186,Z7408,Z3186,Z3186⟩⟩,⟨⟨Z733,Z5261,Z733,Z733⟩,⟨Z1506,(R (R Z6244 u21 21) u85 85),Z1506,Z1506⟩,⟨Z2646,Z6957,Z2646,Z2646⟩,⟨Z3315,Z7510,Z3315,Z3315⟩⟩,⟨⟨Z925,(R Z5467 u36 36),Z925,Z925⟩,⟨Z1640,(R (R Z6448 u21 21) u85 85),Z1640,Z1640⟩,⟨(R (R Z2829 u39 39) u183 183),Z7071,(R (R Z2829 u39 39) u183 183),(R (R Z2829 u39 39) u183 183)⟩,⟨(R (R Z4754 u8 8) u72 72),(R (R Z7624 u21 21) u85 85),(R (R Z4754 u8 8) u72 72),(R (R Z4754 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z4853 u8 8) u72 72),Z7846,(R Z189 u72 72)⟩,⟨Z1180,(R (R Z5753 u36 36) u42 42),Z1180,Z1180⟩,⟨(R u44 Z2242 44),Z6745,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2976 121),(R (R Z7326 u21 21) u85 85),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z622,(R Z5022 u42 42),Z622,Z622⟩,⟨(R u91 Z1378 91),Z5974,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2469,Z6871,Z2469,Z2469⟩,⟨Z3209,Z7430,Z3209,Z3209⟩⟩,⟨⟨Z775,Z5352,Z775,Z775⟩,⟨Z1527,Z6338,Z1527,Z1527⟩,⟨Z2677,Z6978,Z2677,Z2677⟩,⟨Z3591,Z7545,Z3591,Z3591⟩⟩,⟨⟨(R u91 Z979 91),Z5541,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1658,Z6518,Z1658,Z1658⟩,⟨Z2869,Z7091,Z2869,Z2869⟩,⟨(R (R Z4777 u8 8) u72 72),Z7662,(R (R Z4777 u8 8) u72 72),(R (R Z4777 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z4872 u8 8) u42 42) u72 72),(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨Z1210,(R Z5778 u36 36),Z1210,Z1210⟩,⟨(R (R (R Z2350 u38 38) u42 42) u174 174),Z6787,(R (R (R Z2350 u38 38) u42 42) u174 174),(R (R (R Z2350 u38 38) u42 42) u174 174)⟩,⟨(R u44 Z3066 44),Z7351,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R u10 Z677 10),Z5091,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u27 Z1396 27),Z6030,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2541,Z6896,Z2541,Z2541⟩,⟨Z3266,Z7466,Z3266,Z3266⟩⟩,⟨⟨Z816,(R Z5386 u42 42),Z816,Z816⟩,⟨Z1550,Z6390,Z1550,Z1550⟩,⟨Z2699,Z7013,Z2699,Z2699⟩,⟨Z3840,(R (R Z7573 u21 21) u85 85),Z3840,Z3840⟩⟩,⟨⟨Z1022,Z5594,Z1022,Z1022⟩,⟨(R (R Z1870 u98 98) u108 108),Z6610,(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨Z2891,Z7112,Z2891,Z2891⟩,⟨(R (R Z4796 u8 8) u72 72),Z7702,(R (R Z4796 u8 8) u72 72),(R (R Z4796 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4821 u8 8) u72 72),Z7790,(R u65 Z31 65)⟩,⟨Z1107,Z5661,Z1107,Z1107⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u168 168),Z6702,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u168 168),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u168 168)⟩,⟨(R u57 Z2915 57),Z7160,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R (R (R u10 (R Z481 u2 2) 10) u42 42) u138 138),(R (R Z4898 u8 8) u72 72),(R (R (R u10 (R Z481 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z481 u2 2) 10) u42 42) u138 138)⟩,⟨(R Z1250 u72 72),(R Z5816 u42 42),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R (R Z2404 u39 39) u175 175),(R (R Z6813 u21 21) u85 85),(R (R Z2404 u39 39) u175 175),(R (R Z2404 u39 39) u175 175)⟩,⟨Z3167,Z7391,Z3167,Z3167⟩⟩,⟨⟨Z707,(R Z5160 u42 42),Z707,Z707⟩,⟨Z1489,Z6098,Z1489,Z1489⟩,⟨Z2595,Z6941,Z2595,Z2595⟩,⟨Z3291,(R (R Z7495 u21 21) u85 85),Z3291,Z3291⟩⟩,⟨⟨(R (R Z906 u2 2) u146 146),Z5443,(R (R Z906 u2 2) u146 146),(R (R Z906 u2 2) u146 146)⟩,⟨Z1603,(R (R Z6432 u21 21) u85 85),Z1603,Z1603⟩,⟨(R (R Z2800 u102 102) u117 117),Z7056,(R (R Z2800 u102 102) u117 117),(R (R Z2800 u102 102) u117 117)⟩,⟨(R (R Z4740 u8 8) u72 72),(R (R Z7606 u21 21) u85 85),(R (R Z4740 u8 8) u72 72),(R (R Z4740 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨Z139,(R (R (R Z4839 u8 8) u36 36) u72 72),Z7815,Z139⟩,⟨Z1138,(R Z5724 u42 42),Z1138,Z1138⟩,⟨(R u44 Z2171 44),Z6728,(R u44 Z2171 44),(R u44 Z2171 44)⟩,⟨(R u121 Z2942 121),(R (R Z7307 u21 21) u85 85),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u44 (R u10 Z578 10) 44),Z4964,(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨(R u10 Z1327 10),Z5869,(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨(R u44 Z2446 44),Z6837,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3196,(R (R Z7414 u21 21) u85 85),Z3196,Z3196⟩⟩,⟨⟨Z752,Z5297,Z752,Z752⟩,⟨Z1510,Z6294,Z1510,Z1510⟩,⟨Z2651,(R (R Z6962 u21 21) u85 85),Z2651,Z2651⟩,⟨Z3508,Z7518,Z3508,Z3508⟩⟩,⟨⟨Z930,Z5490,Z930,Z930⟩,⟨Z1646,Z6462,Z1646,Z1646⟩,⟨(R u103 Z2849 103),Z7077,(R u103 Z2849 103),(R u103 Z2849 103)⟩,⟨(R (R (R Z4759 u8 8) u42 42) u72 72),(R (R Z7629 u21 21) u85 85),(R (R (R Z4759 u8 8) u42 42) u72 72),(R (R (R Z4759 u8 8) u42 42) u72 72)⟩⟩⟩,⟨⟨⟨(R Z193 u72 72),(R (R Z4858 u8 8) u72 72),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1184,(R (R Z5757 u36 36) u42 42),Z1184,Z1184⟩,⟨(R (R u44 (R (R Z2249 u36 36) u42 42) 44) u172 172),Z6768,(R (R u44 (R (R Z2249 u36 36) u42 42) 44) u172 172),(R (R u44 (R (R Z2249 u36 36) u42 42) 44) u172 172)⟩,⟨(R u121 Z2980 121),(R (R Z7330 u21 21) u85 85),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z645,(R Z5027 u42 42),Z645,Z645⟩,⟨(R u91 Z1382 91),Z5986,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2476,Z6876,Z2476,Z2476⟩,⟨Z3233,Z7438,Z3233,Z3233⟩⟩,⟨⟨(R (R Z798 u8 8) u144 144),(R Z5363 u36 36),(R (R Z798 u8 8) u144 144),(R (R Z798 u8 8) u144 144)⟩,⟨Z1535,(R (R Z6350 u21 21) u85 85),Z1535,Z1535⟩,⟨Z2685,Z6988,Z2685,Z2685⟩,⟨Z3616,Z7555,Z3616,Z3616⟩⟩,⟨⟨Z989,(R Z5546 u36 36),Z989,Z989⟩,⟨(R (R (R (R Z1788 u33 33) u36 36) u39 39) u163 163),Z6578,(R (R (R (R Z1788 u33 33) u36 36) u39 39) u163 163),(R (R (R (R Z1788 u33 33) u36 36) u39 39) u163 163)⟩,⟨Z2873,(R (R Z7095 u21 21) u85 85),Z2873,Z2873⟩,⟨(R (R Z4782 u8 8) u72 72),Z7673,(R (R Z4782 u8 8) u72 72),(R (R Z4782 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨(R (R (R Z323 u8 8) u39 39) u135 135),(R (R Z4879 u8 8) u72 72),(R (R (R Z323 u8 8) u39 39) u135 135),(R (R (R Z323 u8 8) u39 39) u135 135)⟩,⟨Z1219,(R Z5784 u36 36),Z1219,Z1219⟩,⟨(R (R (R Z2355 u38 38) u42 42) u174 174),Z6791,(R (R (R Z2355 u38 38) u42 42) u174 174),(R (R (R Z2355 u38 38) u42 42) u174 174)⟩,⟨Z3089,Z7366,Z3089,Z3089⟩⟩,⟨⟨Z681,Z5115,Z681,Z681⟩,⟨(R u27 Z1402 27),Z6054,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u34 Z2558 34),Z6900,(R u34 Z2558 34),(R u34 Z2558 34)⟩,⟨Z3270,Z7476,Z3270,Z3270⟩⟩,⟨⟨(R Z825 u72 72),Z5403,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u27 Z1560 27),(R (R Z6401 u21 21) u85 85),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u37 Z2714 37),Z7023,(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3861,(R (R Z7577 u21 21) u85 85),Z3861,Z3861⟩⟩,⟨⟨Z1028,Z5606,Z1028,Z1028⟩,⟨(R u103 (R u101 Z1986 101) 103),Z6620,(R u103 (R u101 Z1986 101) 103),(R u103 (R u101 Z1986 101) 103)⟩,⟨Z2895,Z7116,Z2895,Z2895⟩,⟨(R (R Z4800 u8 8) u72 72),Z7721,(R (R Z4800 u8 8) u72 72),(R (R Z4800 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),(R (R Z4826 u8 8) u72 72),Z7794,(R u65 Z67 65)⟩,⟨Z1111,(R Z5674 u42 42),Z1111,Z1111⟩,⟨(R (R Z2063 u72 72) u102 102),Z6710,(R (R Z2063 u72 72) u102 102),(R (R Z2063 u72 72) u102 102)⟩,⟨(R u121 Z2930 121),Z7165,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u27 Z518 27),(R (R Z4902 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1254,Z5848,Z1254,Z1254⟩,⟨(R Z2431 u109 109),(R (R Z6817 u21 21) u85 85),(R Z2431 u109 109),(R Z2431 u109 109)⟩,⟨Z3175,(R (R Z7398 u21 21) u85 85),Z3175,Z3175⟩⟩,⟨⟨Z717,Z5183,Z717,Z717⟩,⟨(R Z1498 u85 85),Z6134,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2616,(R (R Z6946 u21 21) u85 85),Z2616,Z2616⟩,⟨Z3302,(R (R Z7499 u21 21) u85 85),Z3302,Z3302⟩⟩,⟨⟨Z910,Z5457,Z910,Z910⟩,⟨Z1622,(R (R Z6436 u21 21) u85 85),Z1622,Z1622⟩,⟨(R (R Z2804 u102 102) u117 117),Z7062,(R (R Z2804 u102 102) u117 117),(R (R Z2804 u102 102) u117 117)⟩,⟨(R (R Z4745 u8 8) u72 72),(R (R Z7610 u21 21) u85 85),(R (R Z4745 u8 8) u72 72),(R (R Z4745 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132),(R (R Z4844 u8 8) u72 72),Z7835,(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132)⟩,⟨(R Z1142 u85 85),Z5736,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R Z2217 u108 108),Z6733,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z2946,Z7315,Z2946,Z2946⟩⟩,⟨⟨Z608,(R Z4982 u42 42),Z608,Z608⟩,⟨(R Z1354 u74 74),Z5890,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2450,Z6857,Z2450,Z2450⟩,⟨Z3201,(R (R Z7419 u21 21) u85 85),Z3201,Z3201⟩⟩,⟨⟨Z758,Z5322,Z758,Z758⟩,⟨Z1514,(R (R Z6300 u21 21) u85 85),Z1514,Z1514⟩,⟨Z2658,(R (R Z6967 u21 21) u85 85),Z2658,Z2658⟩,⟨Z3534,Z7534,Z3534,Z3534⟩⟩,⟨⟨Z934,Z5496,Z934,Z934⟩,⟨Z1650,Z6472,Z1650,Z1650⟩,⟨Z2861,Z7081,Z2861,Z2861⟩,⟨(R (R Z4766 u8 8) u72 72),Z7640,(R (R Z4766 u8 8) u72 72),(R (R Z4766 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨Z247,(R (R (R Z4862 u8 8) u36 36) u72 72),Z247,Z247⟩,⟨(R Z1198 u85 85),(R Z5763 u36 36),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u37 Z2285 37),Z6776,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7338,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R (R Z669 u69 69) u109 109),Z5072,(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨(R u91 Z1387 91),Z5999,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2483 u108 108),Z6881,(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨Z3246,Z7453,Z3246,Z3246⟩⟩,⟨⟨(R (R Z803 u8 8) u144 144),Z5372,(R (R Z803 u8 8) u144 144),(R (R Z803 u8 8) u144 144)⟩,⟨Z1539,Z6365,Z1539,Z1539⟩,⟨Z2689,Z7004,Z2689,Z2689⟩,⟨Z3739,Z7560,Z3739,Z3739⟩⟩,⟨⟨Z1008,Z5572,Z1008,Z1008⟩,⟨Z1850,Z6587,Z1850,Z1850⟩,⟨Z2877,(R (R Z7101 u21 21) u85 85),Z2877,Z2877⟩,⟨(R (R Z4786 u8 8) u72 72),Z7678,(R (R Z4786 u8 8) u72 72),(R (R Z4786 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨(R u103 Z346 103),(R (R Z4883 u8 8) u72 72),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1228,(R Z5793 u42 42),Z1228,Z1228⟩,⟨Z2374,Z6797,Z2374,Z2374⟩,⟨Z3100,Z7373,Z3100,Z3100⟩⟩,⟨⟨Z685,(R Z5128 u36 36),Z685,Z685⟩,⟨(R u91 Z1423 91),Z6070,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2571,Z6924,Z2571,Z2571⟩,⟨Z3274,Z7480,Z3274,Z3274⟩⟩,⟨⟨(R Z829 u72 72),Z5408,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u27 Z1571 27),(R (R Z6406 u21 21) u85 85),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2766,Z7027,Z2766,Z2766⟩,⟨Z3876,(R (R Z7583 u21 21) u85 85),Z3876,Z3876⟩⟩,⟨⟨Z1032,(R Z5615 u36 36),Z1032,Z1032⟩,⟨(R u103 (R u101 Z1996 101) 103),Z6654,(R u103 (R u101 Z1996 101) 103),(R u103 (R u101 Z1996 101) 103)⟩,⟨Z2899,Z7125,Z2899,Z2899⟩,⟨(R (R (R Z4804 u8 8) u42 42) u72 72),Z7771,(R (R (R Z4804 u8 8) u42 42) u72 72),(R (R (R Z4804 u8 8) u42 42) u72 72)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4810 u8 8) u72 72),Z7783,(R u1 Z15 1)⟩,⟨Z1037,Z5640,Z1037,Z1037⟩,⟨(R u103 Z2009 103),Z6682,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2904,Z7142,Z2904,Z2904⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z4888 u8 8) u72 72),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1236,(R Z5803 u42 42),Z1236,Z1236⟩,⟨(R (R Z2380 u102 102) u109 109),Z6804,(R (R Z2380 u102 102) u109 109),(R (R Z2380 u102 102) u109 109)⟩,⟨(R u57 Z3112 57),Z7384,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u10 Z690 10),(R Z5149 u36 36),(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u91 Z1428 91),Z6085,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2588 u98 98),Z6931,(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3279,Z7486,Z3279,Z3279⟩⟩,⟨⟨(R Z878 u85 85),Z5417,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u91 Z1586 91),(R (R Z6417 u21 21) u85 85),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R (R Z2777 u38 38) u182 182),Z7032,(R (R Z2777 u38 38) u182 182),(R (R Z2777 u38 38) u182 182)⟩,⟨Z3883,(R (R Z7597 u21 21) u85 85),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4832 u8 8) u72 72),Z7806,(R u1 Z101 1)⟩,⟨Z1121,(R Z5709 u36 36),Z1121,Z1121⟩,⟨(R (R Z2112 u97 97) u109 109),(R (R Z6718 u21 21) u85 85),(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,⟨(R u121 Z2935 121),Z7172,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4922,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5853,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2439,Z6826,Z2439,Z2439⟩,⟨Z3181,Z7405,Z3181,Z3181⟩⟩,⟨⟨Z726,Z5190,Z726,Z726⟩,⟨Z1503,Z6233,Z1503,Z1503⟩,⟨Z2642,Z6954,Z2642,Z2642⟩,⟨Z3309,Z7506,Z3309,Z3309⟩⟩,⟨⟨Z921,(R (R Z5464 u36 36) u42 42),Z921,Z921⟩,⟨Z1634,(R (R Z6444 u21 21) u85 85),Z1634,Z1634⟩,⟨Z2815,Z7068,Z2815,Z2815⟩,⟨(R (R Z4751 u8 8) u72 72),(R (R Z7621 u21 21) u85 85),(R (R Z4751 u8 8) u72 72),(R (R Z4751 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨Z182,(R (R (R Z4849 u8 8) u36 36) u72 72),Z7841,Z182⟩,⟨Z1148,Z5749,Z1148,Z1148⟩,⟨(R u44 Z2229 44),Z6740,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2973 121),(R (R Z7321 u21 21) u85 85),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z616 u108 108),(R Z5015 u36 36),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u27 Z1362 27),Z5954,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2463,Z6862,Z2463,Z2463⟩,⟨Z3206,Z7426,Z3206,Z3206⟩⟩,⟨⟨Z772,(R Z5342 u36 36),Z772,Z772⟩,⟨Z1519,Z6318,Z1519,Z1519⟩,⟨(R (R Z2670 u36 36) u180 180),Z6974,(R (R Z2670 u36 36) u180 180),(R (R Z2670 u36 36) u180 180)⟩,⟨Z3572,Z7542,Z3572,Z3572⟩⟩,⟨⟨(R u91 Z971 91),Z5536,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1655,Z6490,Z1655,Z1655⟩,⟨Z2866,Z7087,Z2866,Z2866⟩,⟨(R (R (R Z4774 u8 8) u36 36) u72 72),Z7657,(R (R (R Z4774 u8 8) u36 36) u72 72),(R (R (R Z4774 u8 8) u36 36) u72 72)⟩⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R (R Z4867 u8 8) u36 36) u72 72),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1205,(R Z5774 u36 36),Z1205,Z1205⟩,⟨Z2329,Z6782,Z2329,Z2329⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7344,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z674,Z5085,Z674,Z674⟩,⟨(R u91 Z1393 91),Z6020,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u121 Z2516 121),Z6892,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3263,Z7463,Z3263,Z3263⟩⟩,⟨⟨Z810,(R Z5379 u36 36),Z810,Z810⟩,⟨Z1547,Z6382,Z1547,Z1547⟩,⟨Z2696,Z7010,Z2696,Z2696⟩,⟨Z3833,(R (R Z7569 u21 21) u85 85),Z3833,Z3833⟩⟩,⟨⟨Z1018,Z5587,Z1018,Z1018⟩,⟨(R (R Z1866 u98 98) u108 108),Z6605,(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨Z2888,(R (R Z7106 u21 21) u85 85),Z2888,Z2888⟩,⟨(R (R Z4793 u8 8) u72 72),Z7685,(R (R Z4793 u8 8) u72 72),(R (R Z4793 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4816 u8 8) u36 36) u72 72),Z7787,(R u65 Z22 65)⟩,⟨Z1041,Z5649,Z1041,Z1041⟩,⟨(R (R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39) u168 168),Z6696,(R (R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39) u168 168),(R (R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39) u168 168)⟩,⟨Z2908,Z7148,Z2908,Z2908⟩⟩,⟨⟨(R u10 Z460 10),(R (R Z4892 u8 8) u72 72),(R u10 Z460 10),(R u10 Z460 10)⟩,⟨Z1245,(R Z5812 u42 42),Z1245,Z1245⟩,⟨Z2392,(R (R Z6809 u21 21) u85 85),Z2392,Z2392⟩,⟨(R u121 Z3138 121),Z7388,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z701,(R Z5155 u36 36),Z701,Z701⟩,⟨(R Z1469 u21 21),Z6090,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R Z2592 u98 98),Z6937,(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3283,(R (R Z7490 u21 21) u85 85),Z3283,Z3283⟩⟩,⟨⟨Z896,Z5432,Z896,Z896⟩,⟨(R u91 Z1596 91),(R (R Z6425 u21 21) u85 85),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2792,Z7036,Z2792,Z2792⟩,⟨(R (R Z4735 u8 8) u72 72),(R (R Z7602 u21 21) u85 85),(R (R Z4735 u8 8) u72 72),(R (R Z4735 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4836 u8 8) u72 72),Z7810,(R u65 Z118 65)⟩,⟨Z1135,(R Z5718 u42 42),Z1135,Z1135⟩,⟨(R (R Z2168 u74 74) u98 98),Z6725,(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,⟨(R u121 Z2939 121),Z7301,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z560,Z4946,Z560,Z560⟩,⟨Z1307,Z5861,Z1307,Z1307⟩,⟨Z2443,Z6834,Z2443,Z2443⟩,⟨Z3192,Z7409,Z3192,Z3192⟩⟩,⟨⟨Z738,(R (R Z5268 u36 36) u42 42),Z738,Z738⟩,⟨Z1507,Z6276,Z1507,Z1507⟩,⟨Z2647,Z6958,Z2647,Z2647⟩,⟨Z3316,Z7513,Z3316,Z3316⟩⟩,⟨⟨Z926,(R Z5468 u36 36),Z926,Z926⟩,⟨Z1641,Z6450,Z1641,Z1641⟩,⟨(R (R Z2830 u39 39) u183 183),Z7073,(R (R Z2830 u39 39) u183 183),(R (R Z2830 u39 39) u183 183)⟩,⟨(R (R Z4755 u8 8) u72 72),(R (R Z7625 u21 21) u85 85),(R (R Z4755 u8 8) u72 72),(R (R Z4755 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z4855 u8 8) u72 72),Z7847,(R Z190 u72 72)⟩,⟨Z1181,(R (R Z5754 u36 36) u42 42),Z1181,Z1181⟩,⟨(R (R u44 (R (R Z2244 u36 36) u42 42) 44) u172 172),Z6765,(R (R u44 (R (R Z2244 u36 36) u42 42) 44) u172 172),(R (R u44 (R (R Z2244 u36 36) u42 42) 44) u172 172)⟩,⟨(R u121 Z2977 121),(R (R Z7327 u21 21) u85 85),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z640 u141 141),(R Z5023 u42 42),(R Z640 u141 141),(R Z640 u141 141)⟩,⟨(R u91 Z1379 91),(R (R Z5977 u21 21) u85 85),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2470,Z6872,Z2470,Z2470⟩,⟨Z3210,Z7431,Z3210,Z3210⟩⟩,⟨⟨Z776,(R Z5354 u42 42),Z776,Z776⟩,⟨Z1528,Z6341,Z1528,Z1528⟩,⟨Z2678,Z6980,Z2678,Z2678⟩,⟨Z3596,Z7552,Z3596,Z3596⟩⟩,⟨⟨(R u91 Z980 91),(R (R Z5542 u36 36) u42 42),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1765,Z6526,Z1765,Z1765⟩,⟨Z2870,Z7092,Z2870,Z2870⟩,⟨(R (R Z4778 u8 8) u72 72),Z7663,(R (R Z4778 u8 8) u72 72),(R (R Z4778 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),(R (R (R Z4873 u8 8) u42 42) u72 72),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨Z1212,(R Z5779 u36 36),Z1212,Z1212⟩,⟨(R (R (R Z2351 u38 38) u42 42) u174 174),Z6788,(R (R (R Z2351 u38 38) u42 42) u174 174),(R (R (R Z2351 u38 38) u42 42) u174 174)⟩,⟨(R u44 Z3069 44),Z7362,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R u10 Z678 10),(R Z5105 u36 36),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u27 Z1398 27),Z6046,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u34 Z2553 34),Z6897,(R u34 Z2553 34),(R u34 Z2553 34)⟩,⟨Z3267,Z7467,Z3267,Z3267⟩⟩,⟨⟨Z819,(R Z5387 u42 42),Z819,Z819⟩,⟨Z1551,Z6394,Z1551,Z1551⟩,⟨(R u37 Z2703 37),Z7014,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3841,(R (R Z7574 u21 21) u85 85),Z3841,Z3841⟩⟩,⟨⟨Z1025,Z5596,Z1025,Z1025⟩,⟨(R u37 Z1885 37),Z6614,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2892,Z7113,Z2892,Z2892⟩,⟨(R (R Z4797 u8 8) u72 72),Z7703,(R (R Z4797 u8 8) u72 72),(R (R Z4797 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R (R Z4822 u8 8) u72 72),Z7791,(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1108,(R Z5667 u36 36),Z1108,Z1108⟩,⟨(R u103 Z2042 103),Z6704,(R u103 Z2042 103),(R u103 Z2042 103)⟩,⟨(R u57 Z2918 57),Z7161,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R (R u10 (R Z483 u2 2) 10) u42 42) u138 138),(R (R Z4899 u8 8) u72 72),(R (R (R u10 (R Z483 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z483 u2 2) 10) u42 42) u138 138)⟩,⟨(R Z1251 u72 72),Z5840,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R (R Z2406 u39 39) u175 175),(R (R Z6814 u21 21) u85 85),(R (R Z2406 u39 39) u175 175),(R (R Z2406 u39 39) u175 175)⟩,⟨Z3172,Z7395,Z3172,Z3172⟩⟩,⟨⟨Z711,(R Z5161 u42 42),Z711,Z711⟩,⟨(R Z1494 u85 85),(R (R Z6117 u21 21) u85 85),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2600,Z6942,Z2600,Z2600⟩,⟨Z3294,(R (R Z7496 u21 21) u85 85),Z3294,Z3294⟩⟩,⟨⟨(R (R Z907 u2 2) u146 146),(R Z5444 u36 36),(R (R Z907 u2 2) u146 146),(R (R Z907 u2 2) u146 146)⟩,⟨Z1606,(R (R Z6433 u21 21) u85 85),Z1606,Z1606⟩,⟨(R Z2801 u117 117),Z7057,(R Z2801 u117 117),(R Z2801 u117 117)⟩,⟨(R (R (R Z4741 u8 8) u36 36) u72 72),(R (R Z7607 u21 21) u85 85),(R (R (R Z4741 u8 8) u36 36) u72 72),(R (R (R Z4741 u8 8) u36 36) u72 72)⟩⟩⟩,⟨⟨⟨Z141,(R (R (R Z4840 u8 8) u42 42) u72 72),Z7816,Z141⟩,⟨Z1139,Z5732,Z1139,Z1139⟩,⟨(R u44 Z2172 44),Z6729,(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R u121 Z2943 121),Z7308,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u44 (R u10 Z580 10) 44),Z4965,(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨Z1329,Z5870,Z1329,Z1329⟩,⟨(R u44 Z2447 44),Z6850,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3198,(R (R Z7415 u21 21) u85 85),Z3198,Z3198⟩⟩,⟨⟨Z753,Z5309,Z753,Z753⟩,⟨Z1511,Z6296,Z1511,Z1511⟩,⟨Z2652,(R (R Z6963 u21 21) u85 85),Z2652,Z2652⟩,⟨Z3509,Z7519,Z3509,Z3509⟩⟩,⟨⟨Z931,Z5491,Z931,Z931⟩,⟨Z1647,Z6469,Z1647,Z1647⟩,⟨(R Z2854 u117 117),Z7078,(R Z2854 u117 117),(R Z2854 u117 117)⟩,⟨(R (R Z4761 u8 8) u72 72),(R (R Z7630 u21 21) u85 85),(R (R Z4761 u8 8) u72 72),(R (R Z4761 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R (R (R (R Z4859 u8 8) u36 36) u42 42) u72 72),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R Z1195 u85 85),(R (R Z5758 u36 36) u42 42),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u37 Z2278 37),Z6771,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2981 121),Z7334,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z665 u69 69),(R Z5028 u42 42),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1383 91),Z5994,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2477,Z6877,Z2477,Z2477⟩,⟨Z3234,Z7440,Z3234,Z3234⟩⟩,⟨⟨(R (R Z799 u8 8) u144 144),Z5366,(R (R Z799 u8 8) u144 144),(R (R Z799 u8 8) u144 144)⟩,⟨Z1536,(R (R Z6352 u21 21) u85 85),Z1536,Z1536⟩,⟨Z2686,Z6990,Z2686,Z2686⟩,⟨Z3619,Z7556,Z3619,Z3619⟩⟩,⟨⟨Z1001,(R Z5548 u36 36),Z1001,Z1001⟩,⟨Z1799,Z6580,Z1799,Z1799⟩,⟨Z2874,(R (R Z7096 u21 21) u85 85),Z2874,Z2874⟩,⟨(R (R Z4783 u8 8) u72 72),Z7674,(R (R Z4783 u8 8) u72 72),(R (R Z4783 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨(R (R (R Z324 u8 8) u39 39) u135 135),(R (R Z4880 u8 8) u72 72),(R (R (R Z324 u8 8) u39 39) u135 135),(R (R (R Z324 u8 8) u39 39) u135 135)⟩,⟨(R (R Z1224 u8 8) u152 152),(R Z5789 u42 42),(R (R Z1224 u8 8) u152 152),(R (R Z1224 u8 8) u152 152)⟩,⟨Z2367,(R (R Z6793 u21 21) u85 85),Z2367,Z2367⟩,⟨Z3093,Z7367,Z3093,Z3093⟩⟩,⟨⟨(R u10 Z682 10),Z5116,(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R u27 Z1403 27),Z6058,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u34 Z2560 34),(R (R Z6919 u21 21) u85 85),(R u34 Z2560 34),(R u34 Z2560 34)⟩,⟨Z3271,Z7477,Z3271,Z3271⟩⟩,⟨⟨Z826,Z5404,Z826,Z826⟩,⟨(R u27 Z1565 27),(R (R Z6402 u21 21) u85 85),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2753,Z7024,Z2753,Z2753⟩,⟨Z3873,(R (R Z7579 u21 21) u85 85),Z3873,Z3873⟩⟩,⟨⟨Z1029,Z5607,Z1029,Z1029⟩,⟨(R u103 (R u101 Z1987 101) 103),Z6622,(R u103 (R u101 Z1987 101) 103),(R u103 (R u101 Z1987 101) 103)⟩,⟨Z2896,Z7119,Z2896,Z2896⟩,⟨(R (R Z4801 u8 8) u72 72),Z7723,(R (R Z4801 u8 8) u72 72),(R (R Z4801 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u74 74) u98 98),(R (R Z4827 u8 8) u72 72),Z7796,(R (R Z87 u74 74) u98 98)⟩,⟨Z1112,(R Z5677 u42 42),Z1112,Z1112⟩,⟨(R u57 Z2076 57),Z6713,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u121 Z2931 121),Z7167,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u27 Z522 27),(R (R Z4903 u8 8) u72 72),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5849,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2435,Z6821,Z2435,Z2435⟩,⟨Z3176,Z7399,Z3176,Z3176⟩⟩,⟨⟨(R Z720 u74 74),Z5184,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R Z1499 u85 85),Z6158,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2621,Z6948,Z2621,Z2621⟩,⟨Z3303,(R (R Z7500 u21 21) u85 85),Z3303,Z3303⟩⟩,⟨⟨Z913,Z5458,Z913,Z913⟩,⟨Z1626,(R (R Z6438 u21 21) u85 85),Z1626,Z1626⟩,⟨Z2806,Z7063,Z2806,Z2806⟩,⟨(R (R Z4747 u8 8) u72 72),(R (R Z7611 u21 21) u85 85),(R (R Z4747 u8 8) u72 72),(R (R Z4747 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u2 2) u36 36) u132 132),(R (R Z4845 u8 8) u72 72),Z7836,(R (R (R Z165 u2 2) u36 36) u132 132)⟩,⟨(R Z1143 u85 85),Z5737,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R Z2219 u108 108),Z6734,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z2947 57),Z7317,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z612 u74 74),(R Z5003 u42 42),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1355,Z5894,Z1355,Z1355⟩,⟨Z2451,Z6858,Z2451,Z2451⟩,⟨Z3202,(R (R Z7420 u21 21) u85 85),Z3202,Z3202⟩⟩,⟨⟨Z759,Z5327,Z759,Z759⟩,⟨Z1515,Z6313,Z1515,Z1515⟩,⟨Z2660,(R (R Z6968 u21 21) u85 85),Z2660,Z2660⟩,⟨Z3543,Z7535,Z3543,Z3543⟩⟩,⟨⟨Z935,Z5498,Z935,Z935⟩,⟨Z1651,Z6476,Z1651,Z1651⟩,⟨Z2862,(R (R Z7082 u21 21) u85 85),Z2862,Z2862⟩,⟨(R (R Z4767 u8 8) u72 72),Z7652,(R (R Z4767 u8 8) u72 72),(R (R Z4767 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z269 u2 2) u8 8) u38 38) u134 134),(R (R (R Z4863 u8 8) u36 36) u72 72),(R (R (R (R Z269 u2 2) u8 8) u38 38) u134 134),(R (R (R (R Z269 u2 2) u8 8) u38 38) u134 134)⟩,⟨Z1199,(R Z5765 u36 36),Z1199,Z1199⟩,⟨(R u37 Z2287 37),Z6777,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7339,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R (R Z670 u69 69) u109 109),Z5074,(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨(R u91 Z1388 91),Z6010,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2484 u108 108),Z6882,(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3258,Z7457,Z3258,Z3258⟩⟩,⟨⟨Z804,(R (R Z5373 u36 36) u42 42),Z804,Z804⟩,⟨Z1540,Z6366,Z1540,Z1540⟩,⟨Z2690,Z7005,Z2690,Z2690⟩,⟨Z3763,Z7562,Z3763,Z3763⟩⟩,⟨⟨Z1011,Z5574,Z1011,Z1011⟩,⟨Z1851,Z6588,Z1851,Z1851⟩,⟨Z2878,(R (R Z7102 u21 21) u85 85),Z2878,Z2878⟩,⟨(R (R Z4787 u8 8) u72 72),Z7679,(R (R Z4787 u8 8) u72 72),(R (R Z4787 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),(R (R Z4884 u8 8) u72 72),(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨Z1229,(R Z5794 u42 42),Z1229,Z1229⟩,⟨(R (R Z2376 u102 102) u109 109),Z6798,(R (R Z2376 u102 102) u109 109),(R (R Z2376 u102 102) u109 109)⟩,⟨(R Z3101 u108 108),Z7374,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z686,(R Z5138 u36 36),Z686,Z686⟩,⟨(R u91 Z1424 91),Z6072,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2574,Z6926,Z2574,Z2574⟩,⟨Z3275,Z7481,Z3275,Z3275⟩⟩,⟨⟨(R u1 Z833 1),Z5409,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u27 Z1572 27),(R (R Z6407 u21 21) u85 85),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2768,Z7028,Z2768,Z2768⟩,⟨Z3879,(R (R Z7584 u21 21) u85 85),Z3879,Z3879⟩⟩,⟨⟨Z1033,(R Z5618 u42 42),Z1033,Z1033⟩,⟨(R u103 (R u101 Z1997 101) 103),Z6660,(R u103 (R u101 Z1997 101) 103),(R u103 (R u101 Z1997 101) 103)⟩,⟨Z2900,Z7126,Z2900,Z2900⟩,⟨(R (R Z4805 u8 8) u72 72),Z7772,(R (R Z4805 u8 8) u72 72),(R (R Z4805 u8 8) u72 72)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u33 33) u129 129),(R (R Z4811 u8 8) u72 72),Z7784,(R (R (R (R u1 Z18 1) u2 2) u33 33) u129 129)⟩,⟨Z1038,Z5641,Z1038,Z1038⟩,⟨Z2011,Z6686,Z2011,Z2011⟩,⟨Z2905,Z7143,Z2905,Z2905⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4889 u8 8) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1238,(R Z5804 u42 42),Z1238,Z1238⟩,⟨Z2382,Z6805,Z2382,Z2382⟩,⟨(R u57 Z3117 57),Z7385,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z691,(R Z5150 u36 36),Z691,Z691⟩,⟨(R u91 Z1429 91),Z6086,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2589,(R (R Z6933 u21 21) u85 85),Z2589,Z2589⟩,⟨Z3280,Z7487,Z3280,Z3280⟩⟩,⟨⟨Z883,(R Z5421 u36 36),Z883,Z883⟩,⟨(R u91 Z1590 91),(R (R Z6418 u21 21) u85 85),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R Z2778 u38 38) u182 182),Z7033,(R (R Z2778 u38 38) u182 182),(R (R Z2778 u38 38) u182 182)⟩,⟨Z3886,(R (R Z7599 u21 21) u85 85),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4833 u8 8) u72 72),Z7807,(R u65 Z115 65)⟩,⟨Z1132,(R Z5710 u36 36),Z1132,Z1132⟩,⟨(R (R Z2164 u98 98) u108 108),Z6720,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u121 Z2936 121),Z7293,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4938,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5854,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 Z2440 44),Z6827,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3182,Z7406,Z3182,Z3182⟩⟩,⟨⟨Z728,(R Z5199 u42 42),Z728,Z728⟩,⟨Z1504,Z6238,Z1504,Z1504⟩,⟨Z2644,Z6955,Z2644,Z2644⟩,⟨Z3312,Z7507,Z3312,Z3312⟩⟩,⟨⟨Z922,(R Z5465 u36 36),Z922,Z922⟩,⟨Z1635,(R (R Z6445 u21 21) u85 85),Z1635,Z1635⟩,⟨Z2824,(R (R Z7069 u21 21) u85 85),Z2824,Z2824⟩,⟨(R (R Z4752 u8 8) u72 72),(R (R Z7622 u21 21) u85 85),(R (R Z4752 u8 8) u72 72),(R (R Z4752 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨Z187,(R (R (R Z4850 u8 8) u42 42) u72 72),Z7842,Z187⟩,⟨Z1158,Z5750,Z1158,Z1158⟩,⟨(R u44 Z2230 44),Z6742,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2974 121),(R (R Z7323 u21 21) u85 85),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),(R Z5018 u36 36),(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R u27 Z1368 27),Z5958,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2464,Z6869,Z2464,Z2464⟩,⟨Z3207,Z7428,Z3207,Z3207⟩⟩,⟨⟨Z773,Z5346,Z773,Z773⟩,⟨Z1520,Z6325,Z1520,Z1520⟩,⟨(R (R Z2673 u36 36) u180 180),Z6976,(R (R Z2673 u36 36) u180 180),(R (R Z2673 u36 36) u180 180)⟩,⟨Z3579,Z7543,Z3579,Z3579⟩⟩,⟨⟨(R u91 Z973 91),Z5538,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1656,Z6498,Z1656,Z1656⟩,⟨Z2867,Z7089,Z2867,Z2867⟩,⟨(R (R (R Z4775 u8 8) u42 42) u72 72),Z7658,(R (R (R Z4775 u8 8) u42 42) u72 72),(R (R (R Z4775 u8 8) u42 42) u72 72)⟩⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z4869 u8 8) u42 42) u72 72),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨Z1206,(R Z5775 u36 36),Z1206,Z1206⟩,⟨Z2333,Z6784,Z2333,Z2333⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7347,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z675,Z5089,Z675,Z675⟩,⟨Z1394,Z6022,Z1394,Z1394⟩,⟨(R u121 Z2529 121),Z6893,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3264,Z7464,Z3264,Z3264⟩⟩,⟨⟨Z813,(R Z5382 u42 42),Z813,Z813⟩,⟨Z1548,Z6385,Z1548,Z1548⟩,⟨Z2697,Z7011,Z2697,Z2697⟩,⟨Z3835,(R (R Z7570 u21 21) u85 85),Z3835,Z3835⟩⟩,⟨⟨Z1019,(R Z5588 u36 36),Z1019,Z1019⟩,⟨(R Z1867 u98 98),Z6606,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨Z2889,Z7109,Z2889,Z2889⟩,⟨(R (R Z4794 u8 8) u72 72),Z7699,(R (R Z4794 u8 8) u72 72),(R (R Z4794 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4817 u8 8) u42 42) u72 72),Z7788,(R u65 Z25 65)⟩,⟨Z1095,Z5656,Z1095,Z1095⟩,⟨(R (R (R (R Z2035 u8 8) u38 38) u39 39) u168 168),Z6698,(R (R (R (R Z2035 u8 8) u38 38) u39 39) u168 168),(R (R (R (R Z2035 u8 8) u38 38) u39 39) u168 168)⟩,⟨Z2910,Z7149,Z2910,Z2910⟩⟩,⟨⟨(R u10 Z471 10),(R (R Z4894 u8 8) u72 72),(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R Z1248 u72 72),(R Z5813 u42 42),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2401,(R (R Z6810 u21 21) u85 85),Z2401,Z2401⟩,⟨(R u121 Z3144 121),Z7389,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z705,(R Z5156 u36 36),Z705,Z705⟩,⟨Z1470,Z6094,Z1470,Z1470⟩,⟨(R Z2593 u98 98),Z6938,(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3284,(R (R Z7492 u21 21) u85 85),Z3284,Z3284⟩⟩,⟨⟨Z898,(R Z5433 u36 36),Z898,Z898⟩,⟨(R u91 Z1597 91),(R (R Z6426 u21 21) u85 85),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2794,Z7054,Z2794,Z2794⟩,⟨(R (R Z4736 u8 8) u72 72),(R (R Z7603 u21 21) u85 85),(R (R Z4736 u8 8) u72 72),(R (R Z4736 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4837 u8 8) u72 72),Z7811,(R u65 Z125 65)⟩,⟨Z1136,(R Z5721 u42 42),Z1136,Z1136⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),Z6726,(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,⟨(R u121 Z2940 121),Z7303,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z565,(R Z4957 u42 42),Z565,Z565⟩,⟨(R u10 Z1321 10),Z5862,(R u10 Z1321 10),(R u10 Z1321 10)⟩,⟨Z2444,Z6835,Z2444,Z2444⟩,⟨Z3193,(R (R Z7411 u21 21) u85 85),Z3193,Z3193⟩⟩,⟨⟨Z739,(R Z5273 u36 36),Z739,Z739⟩,⟨Z1508,Z6284,Z1508,Z1508⟩,⟨Z2648,(R (R Z6959 u21 21) u85 85),Z2648,Z2648⟩,⟨Z3339,Z7516,Z3339,Z3339⟩⟩,⟨⟨Z927,(R Z5469 u36 36),Z927,Z927⟩,⟨Z1642,Z6458,Z1642,Z1642⟩,⟨(R u103 Z2838 103),Z7074,(R u103 Z2838 103),(R u103 Z2838 103)⟩,⟨(R (R Z4757 u8 8) u72 72),(R (R Z7627 u21 21) u85 85),(R (R Z4757 u8 8) u72 72),(R (R Z4757 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨Z191,(R (R Z4856 u8 8) u72 72),Z7849,Z191⟩,⟨Z1182,(R (R Z5755 u36 36) u42 42),Z1182,Z1182⟩,⟨(R (R u44 (R (R Z2245 u36 36) u42 42) 44) u172 172),(R (R Z6766 u21 21) u85 85),(R (R u44 (R (R Z2245 u36 36) u42 42) 44) u172 172),(R (R u44 (R (R Z2245 u36 36) u42 42) 44) u172 172)⟩,⟨(R u121 Z2978 121),(R (R Z7328 u21 21) u85 85),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z643 u141 141),(R Z5025 u42 42),(R Z643 u141 141),(R Z643 u141 141)⟩,⟨(R u91 Z1380 91),(R (R Z5978 u21 21) u85 85),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2471,Z6873,Z2471,Z2471⟩,⟨Z3211,Z7432,Z3211,Z3211⟩⟩,⟨⟨Z777,Z5357,Z777,Z777⟩,⟨Z1530,Z6346,Z1530,Z1530⟩,⟨Z2679,Z6983,Z2679,Z2679⟩,⟨Z3614,Z7553,Z3614,Z3614⟩⟩,⟨⟨(R u91 Z982 91),(R Z5544 u36 36),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R (R (R Z1786 u33 33) u36 36) u39 39) u163 163),Z6570,(R (R (R (R Z1786 u33 33) u36 36) u39 39) u163 163),(R (R (R (R Z1786 u33 33) u36 36) u39 39) u163 163)⟩,⟨Z2871,Z7093,Z2871,Z2871⟩,⟨(R (R Z4780 u8 8) u72 72),Z7664,(R (R Z4780 u8 8) u72 72),(R (R Z4780 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨Z300,(R (R (R Z4874 u8 8) u42 42) u72 72),Z300,Z300⟩,⟨Z1214,(R Z5780 u36 36),Z1214,Z1214⟩,⟨(R (R Z2353 u38 38) u174 174),Z6789,(R (R Z2353 u38 38) u174 174),(R (R Z2353 u38 38) u174 174)⟩,⟨(R u44 Z3072 44),Z7364,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨Z679,(R Z5106 u42 42),Z679,Z679⟩,⟨(R u27 Z1399 27),(R (R Z6050 u21 21) u85 85),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2554,Z6898,Z2554,Z2554⟩,⟨Z3268,Z7474,Z3268,Z3268⟩⟩,⟨⟨Z822,Z5397,Z822,Z822⟩,⟨Z1552,Z6396,Z1552,Z1552⟩,⟨(R u37 Z2706 37),Z7015,(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3859,(R (R Z7575 u21 21) u85 85),Z3859,Z3859⟩⟩,⟨⟨Z1026,Z5601,Z1026,Z1026⟩,⟨(R (R (R (R u37 (R Z1888 u33 33) 37) u38 38) u39 39) u165 165),Z6616,(R (R (R (R u37 (R Z1888 u33 33) 37) u38 38) u39 39) u165 165),(R (R (R (R u37 (R Z1888 u33 33) 37) u38 38) u39 39) u165 165)⟩,⟨Z2893,Z7114,Z2893,Z2893⟩,⟨(R (R Z4798 u8 8) u72 72),Z7719,(R (R Z4798 u8 8) u72 72),(R (R Z4798 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R (R Z4823 u8 8) u72 72),Z7792,(R u65 Z62 65)⟩,⟨Z1109,(R Z5668 u36 36),Z1109,Z1109⟩,⟨(R u103 Z2043 103),Z6706,(R u103 Z2043 103),(R u103 Z2043 103)⟩,⟨(R u57 Z2927 57),Z7163,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R (R (R u10 (R Z484 u2 2) 10) u42 42) u138 138),(R (R Z4900 u8 8) u72 72),(R (R (R u10 (R Z484 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z484 u2 2) 10) u42 42) u138 138)⟩,⟨(R Z1252 u72 72),Z5841,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u103 Z2416 103),(R (R Z6815 u21 21) u85 85),(R u103 Z2416 103),(R u103 Z2416 103)⟩,⟨Z3173,Z7396,Z3173,Z3173⟩⟩,⟨⟨Z712,(R Z5162 u42 42),Z712,Z712⟩,⟨(R Z1495 u85 85),(R (R Z6118 u21 21) u85 85),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2606,Z6943,Z2606,Z2606⟩,⟨Z3299,(R (R Z7497 u21 21) u85 85),Z3299,Z3299⟩⟩,⟨⟨(R (R Z908 u2 2) u146 146),Z5452,(R (R Z908 u2 2) u146 146),(R (R Z908 u2 2) u146 146)⟩,⟨Z1620,(R (R Z6434 u21 21) u85 85),Z1620,Z1620⟩,⟨(R (R Z2802 u102 102) u117 117),Z7059,(R (R Z2802 u102 102) u117 117),(R (R Z2802 u102 102) u117 117)⟩,⟨(R (R (R Z4742 u8 8) u42 42) u72 72),(R (R Z7608 u21 21) u85 85),(R (R (R Z4742 u8 8) u42 42) u72 72),(R (R (R Z4742 u8 8) u42 42) u72 72)⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u8 8) u132 132),(R (R Z4842 u8 8) u72 72),Z7833,(R (R (R Z162 u2 2) u8 8) u132 132)⟩,⟨Z1140,Z5734,Z1140,Z1140⟩,⟨(R u44 Z2175 44),Z6730,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z2944 121),Z7312,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u44 Z583 44),Z4968,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1344,Z5871,Z1344,Z1344⟩,⟨(R u44 Z2448 44),Z6851,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3199,(R (R Z7417 u21 21) u85 85),Z3199,Z3199⟩⟩,⟨⟨Z754,(R Z5317 u36 36),Z754,Z754⟩,⟨Z1512,(R (R Z6297 u21 21) u85 85),Z1512,Z1512⟩,⟨Z2654,(R (R Z6965 u21 21) u85 85),Z2654,Z2654⟩,⟨Z3510,Z7531,Z3510,Z3510⟩⟩,⟨⟨Z932,Z5493,Z932,Z932⟩,⟨Z1648,Z6470,Z1648,Z1648⟩,⟨Z2859,Z7079,Z2859,Z2859⟩,⟨(R (R Z4764 u8 8) u72 72),(R (R Z7631 u21 21) u85 85),(R (R Z4764 u8 8) u72 72),(R (R Z4764 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R (R (R Z4860 u8 8) u36 36) u72 72),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R Z1196 u85 85),(R (R Z5760 u36 36) u42 42),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u37 Z2281 37),Z6773,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2982 121),Z7335,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R (R Z666 u69 69) u109 109),Z5043,(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨(R u91 Z1384 91),Z5997,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2481,Z6878,Z2481,Z2481⟩,⟨Z3236,Z7441,Z3236,Z3236⟩⟩,⟨⟨(R Z800 u144 144),Z5367,(R Z800 u144 144),(R Z800 u144 144)⟩,⟨Z1537,Z6354,Z1537,Z1537⟩,⟨Z2687,Z7001,Z2687,Z2687⟩,⟨Z3620,Z7558,Z3620,Z3620⟩⟩,⟨⟨Z1002,(R Z5552 u42 42),Z1002,Z1002⟩,⟨(R u103 Z1808 103),Z6582,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2875,(R (R Z7098 u21 21) u85 85),Z2875,Z2875⟩,⟨(R (R Z4784 u8 8) u72 72),Z7675,(R (R Z4784 u8 8) u72 72),(R (R Z4784 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨(R (R Z326 u39 39) u135 135),(R (R Z4881 u8 8) u72 72),(R (R Z326 u39 39) u135 135),(R (R Z326 u39 39) u135 135)⟩,⟨(R (R Z1225 u8 8) u152 152),(R Z5790 u42 42),(R (R Z1225 u8 8) u152 152),(R (R Z1225 u8 8) u152 152)⟩,⟨Z2368,Z6794,Z2368,Z2368⟩,⟨Z3096,Z7371,Z3096,Z3096⟩⟩,⟨⟨(R u10 Z683 10),(R Z5117 u36 36),(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R u91 Z1421 91),Z6066,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2563,Z6921,Z2563,Z2563⟩,⟨Z3272,Z7478,Z3272,Z3272⟩⟩,⟨⟨(R Z827 u72 72),Z5405,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u27 Z1566 27),(R (R Z6404 u21 21) u85 85),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2762,Z7025,Z2762,Z2762⟩,⟨Z3874,(R (R Z7580 u21 21) u85 85),Z3874,Z3874⟩⟩,⟨⟨Z1030,(R (R Z5608 u36 36) u42 42),Z1030,Z1030⟩,⟨(R u103 (R u101 Z1988 101) 103),Z6626,(R u103 (R u101 Z1988 101) 103),(R u103 (R u101 Z1988 101) 103)⟩,⟨Z2897,Z7122,Z2897,Z2897⟩,⟨(R (R Z4802 u8 8) u72 72),Z7730,(R (R Z4802 u8 8) u72 72),(R (R Z4802 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨Z88,(R (R (R Z4828 u8 8) u36 36) u72 72),Z7803,Z88⟩,⟨Z1113,Z5691,Z1113,Z1113⟩,⟨(R u121 Z2093 121),Z6715,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2932 121),Z7168,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4907,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5850,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 Z2436 44),Z6823,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3178,Z7400,Z3178,Z3178⟩⟩,⟨⟨(R Z722 u74 74),Z5187,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1500,Z6160,Z1500,Z1500⟩,⟨Z2623,Z6950,Z2623,Z2623⟩,⟨Z3305,Z7501,Z3305,Z3305⟩⟩,⟨⟨Z914,Z5460,Z914,Z914⟩,⟨Z1628,(R (R Z6440 u21 21) u85 85),Z1628,Z1628⟩,⟨Z2807,Z7064,Z2807,Z2807⟩,⟨(R (R Z4748 u8 8) u72 72),(R (R Z7618 u21 21) u85 85),(R (R Z4748 u8 8) u72 72),(R (R Z4748 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132),(R (R Z4846 u8 8) u72 72),Z7837,(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132)⟩,⟨(R Z1144 u85 85),Z5741,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R Z2220 u108 108),(R (R Z6735 u21 21) u85 85),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 Z2950 57),Z7318,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R (R Z5012 u36 36) u42 42),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R Z1356 u74 74),(R (R Z5902 u21 21) u85 85),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u44 Z2452 44),Z6859,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3203,(R (R Z7421 u21 21) u85 85),Z3203,Z3203⟩⟩,⟨⟨Z761,Z5334,Z761,Z761⟩,⟨Z1516,Z6314,Z1516,Z1516⟩,⟨Z2662,(R (R Z6969 u21 21) u85 85),Z2662,Z2662⟩,⟨Z3564,Z7538,Z3564,Z3564⟩⟩,⟨⟨(R u27 Z941 27),Z5503,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1652,Z6478,Z1652,Z1652⟩,⟨Z2863,Z7083,Z2863,Z2863⟩,⟨(R (R Z4769 u8 8) u72 72),Z7654,(R (R Z4769 u8 8) u72 72),(R (R Z4769 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z270 u2 2) u8 8) u38 38) u134 134),(R (R (R Z4864 u8 8) u36 36) u72 72),(R (R (R (R Z270 u2 2) u8 8) u38 38) u134 134),(R (R (R (R Z270 u2 2) u8 8) u38 38) u134 134)⟩,⟨(R Z1200 u85 85),(R Z5771 u36 36),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u37 Z2290 37),Z6779,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7340,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z671,(R Z5078 u36 36),Z671,Z671⟩,⟨(R u91 Z1389 91),Z6014,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2485,Z6883,Z2485,Z2485⟩,⟨Z3259,Z7458,Z3259,Z3259⟩⟩,⟨⟨Z806,(R Z5376 u36 36),Z806,Z806⟩,⟨Z1541,Z6368,Z1541,Z1541⟩,⟨Z2693,Z7006,Z2693,Z2693⟩,⟨Z3776,Z7563,Z3776,Z3776⟩⟩,⟨⟨Z1013,Z5576,Z1013,Z1013⟩,⟨Z1854,Z6590,Z1854,Z1854⟩,⟨Z2879,(R (R Z7103 u21 21) u85 85),Z2879,Z2879⟩,⟨(R (R Z4788 u8 8) u72 72),Z7680,(R (R Z4788 u8 8) u72 72),(R (R Z4788 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨Z406,(R (R Z4885 u8 8) u72 72),Z406,Z406⟩,⟨Z1231,(R Z5796 u42 42),Z1231,Z1231⟩,⟨(R (R Z2377 u102 102) u109 109),Z6800,(R (R Z2377 u102 102) u109 109),(R (R Z2377 u102 102) u109 109)⟩,⟨(R Z3102 u108 108),Z7375,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z687,Z5144,Z687,Z687⟩,⟨(R u91 Z1425 91),Z6078,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2580,Z6927,Z2580,Z2580⟩,⟨Z3276,Z7482,Z3276,Z3276⟩⟩,⟨⟨(R u1 Z840 1),Z5410,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u91 Z1580 91),(R (R Z6413 u21 21) u85 85),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2771,Z7029,Z2771,Z2771⟩,⟨Z3880,(R (R Z7585 u21 21) u85 85),Z3880,Z3880⟩⟩,⟨⟨Z1034,Z5632,Z1034,Z1034⟩,⟨(R u103 (R u101 Z1998 101) 103),Z6664,(R u103 (R u101 Z1998 101) 103),(R u103 (R u101 Z1998 101) 103)⟩,⟨Z2901,Z7139,Z2901,Z2901⟩,⟨(R (R Z4806 u8 8) u72 72),Z7773,(R (R Z4806 u8 8) u72 72),(R (R Z4806 u8 8) u72 72)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30157 ok30157)
