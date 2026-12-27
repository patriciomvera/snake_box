import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s40160 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326221) (lf 8781370831999322030092) (lf 57349)) (node (lf 53328528777241) (lf 963857191004717086) (lf 122057602613296) (lf 53328528777241)) (node (lf 68723839311901) (lf 1008922874427998292) (lf 68723839311901) (lf 68723839311901)) (node (lf 123709958095008) (lf 98415418064904) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 756683911430455428) (lf 3408193) (lf 6493992582353198022670) (lf 756683911430455428)) (node (lf 6912548903) (lf 1144021519279570988) (lf 130849266253884) (lf 6912548903)) (node (lf 1026932878448541828) (lf 9150341751067296202780) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7315742819) (lf 135800692539428) (lf 7315742819) (lf 7315742819))) (node (node (lf 14295474329) (lf 3342703) (lf 10335338522) (lf 14295474329)) (node (lf 131403519221927) (lf 1035935129564659776) (lf 131403519221927) (lf 131403519221927)) (node (lf 1744981) (lf 8412553054010376405022) (lf 1744981) (lf 1744981)) (node (lf 2056437) (lf 135805524607056) (lf 2056437) (lf 2056437))) (node (node (lf 51129237069837) (lf 139651064135806) (lf 882793493264105504) (lf 51129237069837)) (node (lf 466967) (lf 1117019164512288870) (lf 466967) (lf 466967)) (node (lf 68725987057749) (lf 9372080991117006307372) (lf 68725987057749) (lf 68725987057749)) (node (lf 16846119099) (lf 130851011411976) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1597573) (lf 3326235) (lf 129751768203276) (lf 1597573)) (node (lf 123705863954577) (lf 878296496611885096) (lf 130855037943876) (lf 123705863954577)) (node (lf 4228341791) (lf 6346382606463792283672) (lf 4228341791) (lf 4228341791)) (node (lf 13134604257418382426148) (lf 882782500765073420) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 86321394720901) (lf 3178833) (lf 130851414065166) (lf 86321394720901)) (node (lf 10920724719606218129416) (lf 1135002772938129454) (lf 990899678751719492) (lf 10920724719606218129416)) (node (lf 12175328519692063621130) (lf 7822257242551085383708) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 139104396091621) (lf 14764703795) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10268893319) (lf 3416479) (lf 882790194058133530) (lf 10268893319)) (node (lf 35737416605737) (lf 1035944475614822484) (lf 35737416605737) (lf 35737416605737)) (node (lf 2007253) (lf 1144046257351671838) (lf 2007253) (lf 2007253)) (node (lf 8121131093) (lf 8117197971152999383048) (lf 8121131093) (lf 8121131093))) (node (node (lf 121506840682637) (lf 954870333587488792) (lf 107763145932836) (lf 121506840682637)) (node (lf 2023575) (lf 1144052856904466556) (lf 2023575) (lf 2023575)) (node (lf 9298167940976811344028) (lf 9297996781644673400884) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 139105000128748) (lf 8707745983091911983112) (lf 139105000128748) (lf 139105000128748)))) (node (node (node (lf 2483134469) (lf 3457321) (lf 8781532961585907662860) (lf 2483134469)) (node (lf 8265006124671490523280) (lf 1026927928699289640) (lf 14764998748) (lf 8265006124671490523280)) (node (lf 1581121) (lf 7896044216647034552344) (lf 1581121) (lf 1581121)) (node (lf 134706081079493) (lf 882803942785318926) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 6420178585566483398790) (lf 3178845) (lf 8781532962685419290638) (lf 6420178585566483398790)) (node (lf 1417261) (lf 1116991672963498036) (lf 1071978764487606342) (lf 1417261)) (node (lf 14832738501) (lf 8486511165991677591580) (lf 14832738501) (lf 14832738501)) (node (lf 13503516619794991923246) (lf 107760126033980) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1253527) (lf 86871083409438) (lf 1071941381092147226) (lf 1253527)) (node (lf 132503030833321) (lf 1117010364661170262) (lf 132503030833321) (lf 132503030833321)) (node (lf 14430150809) (lf 8486529186987256873000) (lf 14430150809) (lf 14430150809)) (node (lf 16443547829) (lf 7231817306008113594376) (lf 16443547829) (lf 16443547829))) (node (node (lf 86441664369572614550798358) (lf 756690508633669660) (lf 990882084149493796) (lf 86441664369572614550798358)) (node (lf 16711622837) (lf 1026907586123563038) (lf 16711622837) (lf 16711622837)) (node (lf 123710025195735) (lf 8412724220483030745172) (lf 123710025195735) (lf 123710025195735)) (node (lf 1148555360443547838) (lf 8781650052977196253192) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 1543626759) (lf 3522869) (lf 990868892426141708) (lf 1543626759)) (node (lf 88255274378863047984037892) (lf 878307491996762156) (lf 1062946276331012144) (lf 88255274378863047984037892)) (node (lf 106115624272032) (lf 6641539521041959993372) (lf 106115624272032) (lf 106115624272032)) (node (lf 15504023721) (lf 12013797408) (lf 15504023721) (lf 15504023721))) (node (node (lf 720655664502898824) (lf 3539301) (lf 720660606801412122) (lf 720655664502898824)) (node (lf 129754184655012) (lf 131954483085370) (lf 129754184655012) (lf 129754184655012)) (node (lf 6375989263) (lf 8486258965512056012830) (lf 6375989263) (lf 6375989263)) (node (lf 9372026984762365821102) (lf 12013142086) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 32437673631771) (lf 117657408987222) (lf 10737991712) (lf 32437673631771)) (node (lf 417827) (lf 1135030264486920288) (lf 417827) (lf 417827)) (node (lf 6241869851) (lf 8265006130714777223212) (lf 6241869851) (lf 6241869851)) (node (lf 16712114361) (lf 6493992579054663139336) (lf 16712114361) (lf 16712114361))) (node (node (lf 122606218043535) (lf 1116978478823964700) (lf 990882084149657636) (lf 122606218043535)) (node (lf 1126004372998078618) (lf 837765197866680366) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 53332690051153) (lf 1144046262049292388) (lf 53332690051153) (lf 53332690051153)) (node (lf 14167680482238421270592) (lf 6493947545257412608012) (lf 14167680482238421270592) (lf 14167680482238421270592))))) (node (node (node (node (lf 548869) (lf 3260687) (lf 7231862344203410636812) (lf 548869)) (node (lf 10625756950164884652056) (lf 1026907585788018718) (lf 13153894460) (lf 10625756950164884652056)) (node (lf 68723570745373) (lf 1026943870007279712) (lf 68723570745373) (lf 68723570745373)) (node (lf 15504023779) (lf 999897532694511624) (lf 15504023779) (lf 15504023779))) (node (node (lf 1138699) (lf 3195205) (lf 8117306060842591354894) (lf 1138699)) (node (lf 11745419427) (lf 954870335063883822) (lf 999906875724578884) (lf 11745419427)) (node (lf 6912794631) (lf 8264916049926136627228) (lf 6912794631) (lf 6912794631)) (node (lf 16846266603) (lf 135800692932644) (lf 16846266603) (lf 16846266603))) (node (node (lf 810733705035399300) (lf 3424627) (lf 10335813658) (lf 810733705035399300)) (node (lf 131403384938639) (lf 1116999922857476160) (lf 131403384938639) (lf 131403384938639)) (node (lf 1531287650685304900) (lf 9297996769550045495326) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 2056439) (lf 16576938064) (lf 2056439) (lf 2056439))) (node (node (lf 51131384602653) (lf 756688309610414104) (lf 87966299504672) (lf 51131384602653)) (node (lf 1564857) (lf 1144040762276560998) (lf 1564857) (lf 1564857)) (node (lf 12839492374438441861204) (lf 1080969475362652206) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 68727731888189) (lf 792708306576998408) (lf 68727731888189) (lf 68727731888189)))) (node (node (node (lf 1597575) (lf 3490079) (lf 792710504929165324) (lf 1597575)) (node (lf 123705863938201) (lf 878300894658461736) (lf 14898937926) (lf 123705863938201)) (node (lf 8523341855) (lf 9150287705672744402968) (lf 8523341855) (lf 8523341855)) (node (lf 15906676963) (lf 135799081844748) (lf 15906676963) (lf 15906676963))) (node (node (lf 112711552966797) (lf 3342673) (lf 792711605111881742) (lf 112711552966797)) (node (lf 11879653543) (lf 864790093830291508) (lf 1062957272789778500) (lf 11879653543)) (node (lf 1925325) (lf 9297996768450533867548) (lf 1925325) (lf 1925325)) (node (lf 139104127590573) (lf 15839158380) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14429708439) (lf 3408255) (lf 8707745992987516633114) (lf 14429708439)) (node (lf 1369129474381414440) (lf 1117009268907638868) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1761367) (lf 8264925063722461151272) (lf 1761367) (lf 1761367)) (node (lf 8389566517) (lf 5682236760618164142088) (lf 8389566517) (lf 8389566517))) (node (node (lf 18144022454295) (lf 1026927927625547800) (lf 122056797306916) (lf 18144022454295)) (node (lf 3825639465) (lf 783712106733486108) (lf 3825639465) (lf 3825639465)) (node (lf 1826911) (lf 8486511182484352008250) (lf 1826911) (lf 1826911)) (node (lf 139104597410012) (lf 990866690986786824) (lf 139104597410012) (lf 139104597410012)))) (node (node (node (lf 1122437) (lf 3408175) (lf 999876089399001100) (lf 1122437)) (node (lf 15235063971) (lf 131954482937896) (lf 15838740588) (lf 15235063971)) (node (lf 35738221944865) (lf 9150422813661565763608) (lf 35738221944865) (lf 35738221944865)) (node (lf 9003074083391570215076) (lf 990890333842407438) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 7600842271574514024582) (lf 3342685) (lf 999877188910628878) (lf 7600842271574514024582)) (node (lf 33538393350157) (lf 1144013270727770164) (lf 999920069864292432) (lf 33538393350157)) (node (lf 14832738445) (lf 8486529180390187106332) (lf 14832738445) (lf 14832738445)) (node (lf 132507192090799) (lf 135804450734140) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10805780617) (lf 94567664803884) (lf 990876589007536154) (lf 10805780617)) (node (lf 106114751733905) (lf 1144031962425442390) (lf 106114751733905) (lf 106114751733905)) (node (lf 16711950549) (lf 1135039058768003112) (lf 16711950549) (lf 16711950549)) (node (lf 1040503) (lf 8191047997842755108872) (lf 1040503) (lf 1040503))) (node (node (lf 105014166282395) (lf 864776899690758172) (lf 882795692287361060) (lf 105014166282395)) (node (lf 12416524441) (lf 837761899331797032) (lf 12416524441) (lf 12416524441)) (node (lf 140202833862863) (lf 9298167937122211463254) (lf 140202833862863) (lf 140202833862863)) (node (lf 70927023841377) (lf 1071931486695702536) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 10134560903) (lf 3473719) (lf 84671925010446) (lf 10134560903)) (node (lf 99517413531813) (lf 1008900883859898412) (lf 1062946276331094064) (lf 99517413531813)) (node (lf 565315) (lf 8412426952121298173980) (lf 565315) (lf 565315)) (node (lf 16712081637) (lf 98417028759584) (lf 16712081637) (lf 16712081637))) (node (node (lf 792721505079361672) (lf 3506535) (lf 6493992588950267789338) (lf 792721505079361672)) (node (lf 1062946280693858444) (lf 1135014320964337722) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16040714383) (lf 7084324430306089467934) (lf 16040714383) (lf 16040714383)) (node (lf 132507192107185) (lf 120954265763910) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 102815008792731) (lf 123158389719136) (lf 129753110380576) (lf 102815008792731)) (node (lf 1466531) (lf 1035953271707844708) (lf 1466531) (lf 1466531)) (node (lf 14832853203) (lf 9371810775139363586092) (lf 14832853203) (lf 14832853203)) (node (lf 8523849851) (lf 8117306057544056471560) (lf 8523849851) (lf 8523849851))) (node (node (lf 8191210140627843104918) (lf 1144000076588236828) (lf 90168544067620) (lf 8191210140627843104918)) (node (lf 35738222026781) (lf 864790094165835828) (lf 35738222026781) (lf 35738222026781)) (node (lf 53332689952801) (lf 1144052859924365436) (lf 53332689952801) (lf 53332689952801)) (node (lf 3416479) (lf 693631313797922828) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 548871) (lf 3408153) (lf 8781388846397831544844) (lf 548871)) (node (lf 88521357631641) (lf 131954482855966) (lf 15838576700) (lf 88521357631641)) (node (lf 95509714816837451367415836) (lf 1144039659342381156) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 8634112179769926238370) (lf 806222408020246540) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1155211) (lf 3227975) (lf 96766553096206) (lf 1155211)) (node (lf 15503515783) (lf 1026916381881040942) (lf 990899676335702084) (lf 15503515783)) (node (lf 5436399625) (lf 9297933718055750565916) (lf 5436399625) (lf 5436399625)) (node (lf 68726792478765) (lf 16577495108) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 954862087519223940) (lf 3424633) (lf 8117360110635189665818) (lf 954862087519223940)) (node (lf 1071953480082833550) (lf 1144021520621748288) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1745107) (lf 1080987066475216926) (lf 1745107) (lf 1745107)) (node (lf 2056371) (lf 5239505895649074839560) (lf 2056371) (lf 2056371))) (node (node (lf 10805813403) (lf 783709907374686232) (lf 1071944679627030560) (lf 10805813403)) (node (lf 1564851) (lf 138554572824700) (lf 1564851) (lf 1564851)) (node (lf 12839492374438441811996) (lf 9150620984139798331438) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 70926889361469) (lf 882780298319200264) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 1335443) (lf 3277089) (lf 76970512056332) (lf 1335443)) (node (lf 106113677861009) (lf 878307491728326696) (lf 14764703824) (lf 106113677861009)) (node (lf 17114341567) (lf 8486258962213521129496) (lf 17114341567) (lf 17114341567)) (node (lf 130307497681061) (lf 990890333708189708) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 7527046286980976582794) (lf 3473749) (lf 882783596854083598) (lf 7527046286980976582794)) (node (lf 101716168319113) (lf 963869285632622644) (lf 129749620490310) (lf 101716168319113)) (node (lf 1925327) (lf 8412670146501176623132) (lf 1925327) (lf 1925327)) (node (lf 8855504637150434525356) (lf 1466496) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10330428900450345598984) (lf 3211649) (lf 990876586591436826) (lf 10330428900450345598984)) (node (lf 132503030849709) (lf 1144030866671910996) (lf 132503030849709) (lf 132503030849709)) (node (lf 12618104419007622332438) (lf 1080962877890134056) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16980582645) (lf 639585919246123016) (lf 16980582645) (lf 16980582645))) (node (node (lf 52229017165847) (lf 1116976279800709144) (lf 7231916400593078714404) (lf 52229017165847)) (node (lf 4362543129) (lf 1116978479159509020) (lf 4362543129) (lf 4362543129)) (node (lf 53332690001951) (lf 9150620990736868098106) (lf 53332690001951) (lf 53332690001951)) (node (lf 70927023595583) (lf 74775381196808) (lf 70927023595583) (lf 70927023595583)))) (node (node (node (lf 11074117765) (lf 3211569) (lf 990868890010124300) (lf 11074117765)) (node (lf 55528088969251) (lf 1135014319756378152) (lf 882802289357127728) (lf 55528088969251)) (node (lf 70922862469153) (lf 8486529178191163850776) (lf 70922862469153) (lf 70922862469153)) (node (lf 13208400242012121219110) (lf 12013748250) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 88520417992841) (lf 3318163) (lf 999877188910710798) (lf 88520417992841)) (node (lf 59927477723173) (lf 954870335869190202) (lf 1062971565098647632) (lf 59927477723173)) (node (lf 5436465223) (lf 9298194926834138529820) (lf 5436465223) (lf 5436465223)) (node (lf 140203907735759) (lf 135802840023108) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1253513) (lf 98965711314996) (lf 7231862355198526914592) (lf 1253513)) (node (lf 8855301943827497320616) (lf 1035951068926492768) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 136354475983060) (lf 7084360466799689891884) (lf 136354475983060) (lf 136354475983060)) (node (lf 2089207) (lf 7231844327605877866504) (lf 2089207) (lf 2089207))) (node (node (lf 105014166282383) (lf 963856091493089308) (lf 8781532974780047196196) (lf 105014166282383)) (node (lf 1531963) (lf 954857688666898476) (lf 1531963) (lf 1531963)) (node (lf 140202699579551) (lf 1080990369439334496) (lf 140202699579551) (lf 140202699579551)) (node (lf 70927023611969) (lf 7231763265011608305676) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 747680011046158471) (lf 3391803) (lf 693632412638461966) (lf 747680011046158471)) (node (lf 6641602578041397330052) (lf 1035935128222482476) (lf 8781641067768174051376) (lf 6641602578041397330052)) (node (lf 1728707) (lf 9297870667660967264284) (lf 1728707) (lf 1728707)) (node (lf 136355549855972) (lf 792723702357032996) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 1237139) (lf 3244397) (lf 738675006653104154) (lf 1237139)) (node (lf 61026184060943) (lf 954870336271843392) (lf 61026184060943) (lf 61026184060943)) (node (lf 5839167571) (lf 9371720695450234617886) (lf 5839167571) (lf 5839167571)) (node (lf 1007733) (lf 135805524607046) (lf 1007733) (lf 1007733))) (node (node (lf 8043618172539944263818) (lf 126456924602470) (lf 792721500716531744) (lf 8043618172539944263818)) (node (lf 11363716799950966136882) (lf 1117018065000661092) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 16846151899) (lf 9150593961442522431532) (lf 16846151899) (lf 16846151899)) (node (lf 17114833147) (lf 96766150443016) (lf 17114833147) (lf 17114833147))) (node (node (lf 1318945) (lf 774706006654812190) (lf 8781650068370359042084) (lf 1318945)) (node (lf 68723570860085) (lf 1008908580776837178) (lf 68723570860085) (lf 68723570860085)) (node (lf 70925010313249) (lf 720650710592782344) (lf 70925010313249) (lf 70925010313249)) (node (lf 3547567) (lf 693631317019148300) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1106053) (lf 3522841) (lf 9395814412) (lf 1106053)) (node (lf 88521357598865) (lf 1135014319085289502) (lf 13153992772) (lf 88521357598865)) (node (lf 4362592303) (lf 139654084034686) (lf 4362592303) (lf 4362592303)) (node (lf 64328745918533) (lf 16577036300) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 1206980094170578948) (lf 3162443) (lf 9530114062) (lf 1206980094170578948)) (node (lf 26940786647049) (lf 131953073414190) (lf 107760730112068) (lf 26940786647049)) (node (lf 180325276221448) (lf 7896017197248293535772) (lf 180325276221448) (lf 180325276221448)) (node (lf 1639378441399517228) (lf 655411) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 5838675991) (lf 3539321) (lf 84667093450778) (lf 5838675991)) (node (lf 1450033) (lf 1008922877850550356) (lf 1450033) (lf 1450033)) (node (lf 16443482325) (lf 9150611968144450551838) (lf 16443482325) (lf 16443482325)) (node (lf 9224480056518695862450) (lf 630578718649188360) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14832345243) (lf 878304192119652376) (lf 999887086797176864) (lf 14832345243)) (node (lf 1564823) (lf 1135043458626453624) (lf 1564823) (lf 1564823)) (node (lf 139103322218653) (lf 8412553066105004310580) (lf 139103322218653) (lf 139103322218653)) (node (lf 114852565098911132447113276) (lf 882780298453483528) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1089541) (lf 3309861) (lf 882782498147827724) (lf 1089541)) (node (lf 7084274890716363292816) (lf 963877533915988008) (lf 1048656) (lf 7084274890716363292816)) (node (lf 12819226783) (lf 7896017195049270280216) (lf 12819226783) (lf 12819226783)) (node (lf 15906676901) (lf 98415686975500) (lf 15906676901) (lf 15906676901))) (node (node (lf 9961593105863866925062) (lf 3424599) (lf 882783597659455502) (lf 9961593105863866925062)) (node (lf 12416589993) (lf 1026927929504596020) (lf 1062970465587003462) (lf 12416589993)) (node (lf 1925339) (lf 1080981568782778396) (lf 1925339) (lf 1925339)) (node (lf 1957999) (lf 135801497763888) (lf 1957999) (lf 1957999))) (node (node (lf 10330428900450345598984) (lf 83572548526104) (lf 84670985846810) (lf 10330428900450345598984)) (node (lf 132504104607919) (lf 1026938375871692886) (lf 132504104607919) (lf 132504104607919)) (node (lf 14967038103) (lf 8486511172588747358248) (lf 14967038103) (lf 14967038103)) (node (lf 16980549861) (lf 8781289765007005958152) (lf 16980549861) (lf 16980549861))) (node (node (lf 17044242358287) (lf 1143997877564981272) (lf 8707655926492527198244) (lf 17044242358287)) (node (lf 8120639513) (lf 810734804009386014) (lf 8120639513) (lf 8120639513)) (node (lf 105785658228184424664186958) (lf 9298167925027583557696) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 140204578824383) (lf 8191345235418162102280) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 13221798021) (lf 3375413) (lf 76974404534284) (lf 13221798021)) (node (lf 55528088969221) (lf 878297596391964716) (lf 8781532981377116962864) (lf 55528088969221)) (node (lf 106115691323553) (lf 9298194924635115274264) (lf 106115691323553) (lf 106115691323553)) (node (lf 16040911015) (lf 98416626024474) (lf 16040911015) (lf 16040911015))) (node (node (lf 97316510998665) (lf 3514795) (lf 990869991937769486) (lf 97316510998665)) (node (lf 130304007577765) (lf 1026922978950807610) (lf 130850474541136) (lf 130304007577765)) (node (lf 6375989319) (lf 9298275991627431346204) (lf 6375989319) (lf 6375989319)) (node (lf 131407143362735) (lf 1062957276212330564) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 12416458905) (lf 105562781081664) (lf 738678308409212960) (lf 12416458905)) (node (lf 8855301943827363070096) (lf 131956429316192) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 136354475983000) (lf 7084387488397454164012) (lf 136354475983000) (lf 136354475983000)) (node (lf 1693423836756623476) (lf 8707583853505326350344) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 122606218076311) (lf 1026927927893983260) (lf 999889283538534436) (lf 122606218076311)) (node (lf 11585104751532957909018) (lf 131952939237420) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 9371954918371161129118) (lf 1135039062526099552) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 70926620958785) (lf 8190993956846249820172) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 84122371432583) (lf 3277117) (lf 720654011073822734) (lf 84122371432583)) (node (lf 8412526040113556504708) (lf 1116999921515298860) (lf 1062957271447273532) (lf 8412526040113556504708)) (node (lf 11953940565910645915652) (lf 6862945485923151052828) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 136355549855912) (lf 98417297113124) (lf 136355549855912) (lf 136355549855912))) (node (node (lf 14161207443) (lf 3162479) (lf 738675009874329626) (lf 14161207443)) (node (lf 11142328850567662002214) (lf 1008913531800387648) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 14698586323) (lf 8412526032412612132894) (lf 14698586323) (lf 14698586323)) (node (lf 811091) (lf 135804450734160) (lf 811091) (lf 811091))) (node (node (lf 18143888236557) (lf 136352529252472) (lf 882793492458733600) (lf 18143888236557)) (node (lf 16443154597) (lf 1144039662764933220) (lf 16443154597) (lf 16443154597)) (node (lf 9224371956933029675162) (lf 1135039059036438572) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17114816747) (lf 9127460872) (lf 17114816747) (lf 17114816747))) (node (node (lf 35736342749209) (lf 864777999202385950) (lf 107763951239216) (lf 35736342749209)) (node (lf 35738221977645) (lf 131954281414720) (lf 35738221977645) (lf 35738221977645)) (node (lf 15101321437) (lf 16577003528) (lf 15101321437) (lf 15101321437)) (node (lf 3195149) (lf 7231844329804901122060) (lf 3195149) (lf 3195149)))))) (node (node (node (node (node (lf 90117) (lf 3162383) (lf 90169349013516) (lf 90117)) (node (lf 53330676293661) (lf 963877533244899358) (lf 129754184122416) (lf 53330676293661)) (node (lf 33538661785629) (lf 131955623592020) (lf 33538661785629) (lf 33538661785629)) (node (lf 1859683) (lf 98415418146824) (lf 1859683) (lf 1859683))) (node (node (lf 756688309476966532) (lf 3440961) (lf 7231862345302922264590) (lf 756688309476966532)) (node (lf 6912598055) (lf 810743599766863918) (lf 1071977664975962172) (lf 6912598055)) (node (lf 1026937276495052932) (lf 9297915703657241051164) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8255283307) (lf 990890335318802468) (lf 8255283307) (lf 8255283307))) (node (node (lf 12147957893) (lf 3482023) (lf 10335420442) (lf 12147957893)) (node (lf 105015240155279) (lf 131954281373760) (lf 105015240155279) (lf 105015240155279)) (node (lf 12544308438262509879364) (lf 8486340030305348829214) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2007267) (lf 130849266335795) (lf 2007267) (lf 2007267))) (node (node (lf 51131384569883) (lf 702645114081869848) (lf 8117450185926272122912) (lf 51131384569883)) (node (lf 319511) (lf 1135033559263707238) (lf 319511) (lf 319511)) (node (lf 53332555767837) (lf 8486313017503677579310) (lf 53332555767837) (lf 53332555767837)) (node (lf 9372081034554964132026) (lf 9127854088) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 1138823) (lf 3490077) (lf 130851279847436) (lf 1138823)) (node (lf 123708011454623) (lf 783718703467708456) (lf 13154385988) (lf 123708011454623)) (node (lf 8523341883) (lf 6862891440528599253016) (lf 8523341883) (lf 8523341883)) (node (lf 13134568224772871192612) (lf 1112496869495832588) (lf 13134568224772871192612) (lf 13134568224772871192612))) (node (node (lf 95117487743109) (lf 3211601) (lf 9530507278) (lf 95117487743109)) (node (lf 92919941079177) (lf 1135014320159031342) (lf 8781650085962545086532) (lf 92919941079177)) (node (lf 1695949) (lf 8412553052910864777244) (lf 1695949) (lf 1695949)) (node (lf 132507057823917) (lf 14765416540) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10671546515) (lf 3539325) (lf 882790194729222170) (lf 10671546515)) (node (lf 11215908654132681343016) (lf 131955623551060) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 134705007206597) (lf 9298275992726942973982) (lf 134705007206597) (lf 134705007206597)) (node (lf 8121131061) (lf 8707493781512778776584) (lf 8121131061) (lf 8121131061))) (node (node (lf 14832345229) (lf 1008889888743620632) (lf 11006427172) (lf 14832345229)) (node (lf 9076653869361316282518) (lf 774702708455473176) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 9298167940976811278492) (lf 1080969475765305396) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 139105000128732) (lf 8781532959386884407304) (lf 139105000128732) (lf 139105000128732)))) (node (node (node (lf 4630618117) (lf 3506473) (lf 882782501369053196) (lf 4630618117)) (node (lf 1335331) (lf 1035920282600914984) (lf 130856782774366) (lf 1335331)) (node (lf 70922862583841) (lf 8264979098121896673304) (lf 70922862583841) (lf 70922862583841)) (node (lf 134706081079461) (lf 98415820718094) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 7600770206283894702214) (lf 3195229) (lf 882783600880680974) (lf 7600770206283894702214)) (node (lf 33538393350181) (lf 1116999922052169780) (lf 122054381387846) (lf 33538393350181)) (node (lf 15906480325) (lf 1080987066340999196) (lf 15906480325) (lf 15906480325)) (node (lf 13503584176538449985582) (lf 135802839924796) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 88520954929289) (lf 107212988088350) (lf 84670985928730) (lf 88520954929289)) (node (lf 106114751766673) (lf 1117010368419266646) (lf 106114751766673) (lf 106114751766673)) (node (lf 16711950551) (lf 9298185926231953539112) (lf 16711950551) (lf 16711950551)) (node (lf 16443416757) (lf 693629114103578632) (lf 16443416757) (lf 16443416757))) (node (node (lf 86441664369572614550765582) (lf 878294296783290396) (lf 999889283538452516) (lf 86441664369572614550765582)) (node (lf 12953526441) (lf 131951999713310) (lf 12953526441) (lf 12953526441)) (node (lf 140202833862875) (lf 1080987070099095636) (lf 140202833862875) (lf 140202833862875)) (node (lf 1148553160883421374) (lf 999873892657643528) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 2617368583) (lf 3359031) (lf 8781650055176219508748) (lf 2617368583)) (node (lf 88255274414894044026257412) (lf 954857688331354156) (lf 1071953475719970864) (lf 88255274414894044026257412)) (node (lf 106115624206496) (lf 6862900449926877265948) (lf 106115624206496) (lf 106115624206496)) (node (lf 16712081639) (lf 98417028595744) (lf 16712081639) (lf 16712081639))) (node (node (lf 792713258540826760) (lf 3359079) (lf 7231844337501482516506) (lf 792713258540826760)) (node (lf 1062946280693858444) (lf 1116994971498381370) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 7449731087) (lf 1080956280149180446) (lf 7449731087) (lf 7449731087)) (node (lf 9372026984762097385646) (lf 16576544838) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 32437539397651) (lf 117660831580246) (lf 10738073632) (lf 32437539397651)) (node (lf 417811) (lf 1144037459983581280) (lf 417811) (lf 417811)) (node (lf 6376087635) (lf 1080969475228434476) (lf 6376087635) (lf 6376087635)) (node (lf 16712114361) (lf 738665109706276872) (lf 16712114361) (lf 16712114361))) (node (node (lf 122608365592719) (lf 1116999920441557020) (lf 999889283538616356) (lf 122608365592719)) (node (lf 137451504287898) (lf 864786795630952494) (lf 137451504287898) (lf 137451504287898)) (node (lf 70925010329693) (lf 9298276032309361573990) (lf 70925010329693) (lf 70925010329693)) (node (lf 14167680481138641207360) (lf 693631312455745548) (lf 14167680481138641207360) (lf 14167680481138641207360))))) (node (node (node (node (lf 90119) (lf 3293455) (lf 738667309400621068) (lf 90119)) (node (lf 10625756967207516225564) (lf 1026927928028200990) (lf 573500) (lf 10625756967207516225564)) (node (lf 95507501207548606221221916) (lf 131956428898400) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 15369789603) (lf 1062947927477813256) (lf 15369789603) (lf 15369789603))) (node (node (lf 106507) (lf 3227973) (lf 8191093037137563779086) (lf 106507)) (node (lf 15503515811) (lf 963865987097739310) (lf 1062957271447289924) (lf 15503515811)) (node (lf 98531217821735768159698950) (lf 8412490002516081475612) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040943843) (lf 12013928496) (lf 16040943843) (lf 16040943843))) (node (node (lf 954848893111255172) (lf 3252619) (lf 7231916395095520575514) (lf 954848893111255172)) (node (lf 131404458745999) (lf 1135012668542779456) (lf 131404458745999) (lf 131404458745999)) (node (lf 1531287651155091524) (lf 1080969474288910366) (lf 1531287651155091524) (lf 1531287651155091524)) (node (lf 2023651) (lf 999920075568562268) (lf 2023651) (lf 2023651))) (node (node (lf 51131384569869) (lf 878294296514854936) (lf 990879885126402080) (lf 51131384569869)) (node (lf 1515687) (lf 136355549110392) (lf 1515687) (lf 1515687)) (node (lf 12839366271999406669852) (lf 1080987067548958766) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 70926889558125) (lf 8117360100739585015816) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 1204363) (lf 3522847) (lf 792710505600253964) (lf 1204363)) (node (lf 106113677893777) (lf 837761898996252712) (lf 15838576710) (lf 106113677893777)) (node (lf 12953575611) (lf 6641584554839210524696) (lf 12953575611) (lf 12953575611)) (node (lf 15369789637) (lf 98415686582284) (lf 15369789637) (lf 15369789637))) (node (node (lf 6346382602072256233604) (lf 3277139) (lf 8117360104038119899150) (lf 6346382602072256233604)) (node (lf 11342766217) (lf 878307492533633076) (lf 1071964472044535876) (lf 11342766217)) (node (lf 1679499) (lf 1080969474154692636) (lf 1679499) (lf 1679499)) (node (lf 139104127393965) (lf 16577822828) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 14429642887) (lf 3441023) (lf 8781532969282489057306) (lf 14429642887)) (node (lf 97318524526761) (lf 1135023663659057236) (lf 97318524526761) (lf 97318524526761)) (node (lf 52232641372183) (lf 6862999535715749363752) (lf 52232641372183) (lf 52232641372183)) (node (lf 7852564565) (lf 78074452492296) (lf 7852564565) (lf 7852564565))) (node (node (lf 18144022454287) (lf 1035911486507892760) (lf 129753378816036) (lf 18144022454287)) (node (lf 3825639449) (lf 954848892573876252) (lf 3825639449) (lf 3825639449)) (node (lf 69825498701915) (lf 1080987068354265146) (lf 69825498701915) (lf 69825498701915)) (node (lf 2089087) (lf 999873890375745544) (lf 2089087) (lf 2089087)))) (node (node (node (lf 11074084997) (lf 3440943) (lf 1062926485121712140) (lf 11074084997)) (node (lf 1017911383462019235) (lf 1116985075893731368) (lf 15972958318) (lf 1017911383462019235)) (node (lf 70922862567473) (lf 9297996766251510611992) (lf 70922862567473) (lf 70922862567473)) (node (lf 1892455) (lf 1062947927880466446) (lf 1892455) (lf 1892455))) (node (node (lf 79724190736521) (lf 3162463) (lf 1062927584633339918) (lf 79724190736521)) (node (lf 59927477755949) (lf 1144021519816441908) (lf 1062970465587003472) (lf 59927477755949)) (node (lf 15906480269) (lf 1080989265364287516) (lf 15906480269) (lf 15906480269)) (node (lf 140203907735783) (lf 107764152582212) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 12416458905) (lf 107213927612460) (lf 999883788262293530) (lf 12416458905)) (node (lf 132504104607913) (lf 1144031966183538774) (lf 132504104607913) (lf 132504104607913)) (node (lf 15101239449) (lf 1144046258022760488) (lf 15101239449) (lf 15101239449)) (node (lf 974951) (lf 6051252706886319079432) (lf 974951) (lf 974951))) (node (node (lf 122606352326811) (lf 878307490923020316) (lf 8117450188125295378468) (lf 122606352326811)) (node (lf 16711622825) (lf 131952670801960) (lf 16711622825) (lf 16711622825)) (node (lf 123710025097375) (lf 9150621006130030886998) (lf 123710025097375) (lf 123710025097375)) (node (lf 70927023841345) (lf 6051171644292049518604) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 11208302727) (lf 3506487) (lf 6493947546356924235790) (lf 11208302727)) (node (lf 125905692598437) (lf 1008913530458210348) (lf 1071953475720052784) (lf 125905692598437)) (node (lf 581699) (lf 8486213928416270598172) (lf 581699) (lf 581699)) (node (lf 16175112361) (lf 135800424103968) (lf 16175112361) (lf 16175112361))) (node (node (lf 1204243) (lf 3539303) (lf 738675005310926874) (lf 1204243)) (node (lf 1433647) (lf 1144016569262653498) (lf 1433647) (lf 1433647)) (node (lf 130856783569038) (lf 7895981169550786134046) (lf 130856783569038) (lf 130856783569038)) (node (lf 16175194289) (lf 135804450734150) (lf 16175194289) (lf 16175194289))) (node (node (lf 120407194837147) (lf 125353990381668) (lf 130852622024736) (lf 120407194837147)) (node (lf 1466515) (lf 131956697292900) (lf 1466515) (lf 1466515)) (node (lf 16846135515) (lf 8265105209906579554348) (lf 16846135515) (lf 16846135515)) (node (lf 8389615707) (lf 8707601867903835865096) (lf 8389615707) (lf 8389615707))) (node (node (lf 8191210140627843104910) (lf 1144021518205829148) (lf 8191345250811324891172) (lf 8191210140627843104910)) (node (lf 68723839311931) (lf 1008905282241953844) (lf 68723839311931) (lf 68723839311931)) (node (lf 70925010329633) (lf 806221308240166920) (lf 70925010329633) (lf 70925010329633)) (node (lf 3449251) (lf 8117261023746805940236) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 286739) (lf 3424537) (lf 96766418878476) (lf 286739)) (node (lf 88521357631633) (lf 1116979578335592478) (lf 15972810812) (lf 88521357631633)) (node (lf 95509714830349899516968988) (lf 131956831551590) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1876069) (lf 806229005090111500) (lf 1876069) (lf 1876069))) (node (node (lf 1171595) (lf 3457353) (lf 9529950222) (lf 1171595)) (node (lf 8486285992611741450374) (lf 1026927929101942830) (lf 999906875724660804) (lf 8486285992611741450374)) (node (lf 5436383241) (lf 6862972507520915324956) (lf 5436383241) (lf 5436383241)) (node (lf 68726792429613) (lf 573491) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 954862087519273092) (lf 3449251) (lf 8191147086930162090010) (lf 954862087519273092)) (node (lf 1071961176731410574) (lf 963886877818667092) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 121510330785989) (lf 9150593953745941037086) (lf 121510330785989) (lf 121510330785989)) (node (lf 1859795) (lf 6051162634893771505672) (lf 1859795) (lf 1859795))) (node (node (lf 88521223397517) (lf 878297595049787416) (lf 87969520812064) (lf 88521223397517)) (node (lf 1466535) (lf 139654083993726) (lf 1466535) (lf 1466535)) (node (lf 139103322218715) (lf 9298194936729743179822) (lf 139103322218715) (lf 139103322218715)) (node (lf 68727329366109) (lf 74771488800776) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1597587) (lf 3326241) (lf 990868890009960460) (lf 1597587)) (node (lf 123705863905425) (lf 954855489308098600) (lf 14898937936) (lf 123705863905425)) (node (lf 12819325103) (lf 1080958478769815576) (lf 12819325103) (lf 12819325103)) (node (lf 125909316706469) (lf 999876089398845452) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 7527046286980775231620) (lf 3490133) (lf 78070023684110) (lf 7527046286980775231620)) (node (lf 12416524453) (lf 1008905281906409524) (lf 130849266335814) (lf 12416524453)) (node (lf 1695883) (lf 1080980469271134236) (lf 1695883) (lf 1695883)) (node (lf 9298240007368015970476) (lf 1048695) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1261025489527685128) (lf 3277185) (lf 999883785980395546) (lf 1261025489527685128)) (node (lf 106114751783081) (lf 1008923973604081750) (lf 106114751783081) (lf 106114751783081)) (node (lf 12618104422856248573974) (lf 9150395800859894513704) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712114405) (lf 8117206978352254140424) (lf 16712114405) (lf 16712114405))) (node (node (lf 34636831121423) (lf 1116999920173121560) (lf 792723699068698660) (lf 34636831121423)) (node (lf 8120705081) (lf 1134992877669023772) (lf 8120705081) (lf 8120705081)) (node (lf 69825498701855) (lf 9298194943326812946490) (lf 69825498701855) (lf 69825498701855)) (node (lf 115457138711704186634616894) (lf 990866690986868744) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 13221601413) (lf 3260721) (lf 999876089399083020) (lf 13221601413)) (node (lf 29140078370853) (lf 1144006673658003496) (lf 8117450194722365145136) (lf 29140078370853)) (node (lf 96716463925156082222497824) (lf 9150611964845915668504) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 13208400238163494748198) (lf 98416625942554) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 97316511015049) (lf 3342687) (lf 78073916162062) (lf 97316511015049)) (node (lf 59926403915789) (lf 963877535123947578) (lf 1071978764487606352) (lf 59926403915789)) (node (lf 6376005711) (lf 1117024659453181980) (lf 6376005711) (lf 6376005711)) (node (lf 140203907735727) (lf 990899682174271556) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1515673) (lf 107214464483380) (lf 738678304516898848) (lf 1515673)) (node (lf 8855234388183685070992) (lf 1035951072684589152) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 123159665344664) (lf 8264952087519248678956) (lf 123159665344664) (lf 123159665344664)) (node (lf 2023655) (lf 720650711867850760) (lf 2023655) (lf 2023655))) (node (node (lf 122606352326799) (lf 1008892087766876188) (lf 882795695508586532) (lf 122606352326799)) (node (lf 11584834534455804051482) (lf 1008900884195442732) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 9371954918371161194702) (lf 9150621011627589025888) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 70926889590881) (lf 639588117598289932) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 1122313) (lf 3440955) (lf 87970459942926) (lf 1122313)) (node (lf 8412526040113757855906) (lf 131952939196460) (lf 8781650074967428808752) (lf 8412526040113757855906)) (node (lf 1859779) (lf 9371657643955939688476) (lf 1859779) (lf 1859779)) (node (lf 1117024664420122792) (lf 98417297031204) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 1269907) (lf 3260781) (lf 8117306067439661121562) (lf 1269907)) (node (lf 61026049777679) (lf 963875882702389312) (lf 61026049777679) (lf 61026049777679)) (node (lf 6107586579) (lf 1080959578684112926) (lf 6107586579) (lf 6107586579)) (node (lf 958563) (lf 130853897093190) (lf 958563) (lf 958563))) (node (node (lf 8043618171440365453450) (lf 16107307147) (lf 8117360113933724549152) (lf 8043618171440365453450)) (node (lf 11363716797751741530148) (lf 1135032459752079460) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 14967070875) (lf 9298167914032467279916) (lf 14967070875) (lf 14967070875)) (node (lf 16980599019) (lf 9127297032) (lf 16980599019) (lf 16980599019))) (node (node (lf 18144022470681) (lf 878296495940796446) (lf 999889285820432420) (lf 18144022470681)) (node (lf 33539064438813) (lf 131953878761530) (lf 33539064438813) (lf 33539064438813)) (node (lf 70925010214945) (lf 806232303356608520) (lf 70925010214945) (lf 70925010214945)) (node (lf 3383707) (lf 87970325725196) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1138821) (lf 3162395) (lf 9395896332) (lf 1138821)) (node (lf 106113677910169) (lf 1144001176099864606) (lf 120959433146436) (lf 106113677910169)) (node (lf 4362592287) (lf 1135043455203901560) (lf 4362592287) (lf 4362592287)) (node (lf 64328745918501) (lf 98415686418444) (lf 64328745918501) (lf 64328745918501))) (node (node (lf 1206988890263601156) (lf 3195211) (lf 120955809267726) (lf 1206988890263601156)) (node (lf 10920724719606218145828) (lf 131954482987054) (lf 8191345268403510935620) (lf 10920724719606218145828)) (node (lf 745551) (lf 8486313007608072929308) (lf 745551) (lf 745551)) (node (lf 13429788191944845590572) (lf 1466448) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 5838725143) (lf 3187075) (lf 990876586591354906) (lf 5838725143)) (node (lf 26941189365801) (lf 1026937272601968724) (lf 26941189365801) (lf 26941189365801)) (node (lf 1810645) (lf 9150620975343705309214) (lf 1810645) (lf 1810645)) (node (lf 2007157) (lf 7231754255613330292744) (lf 2007157) (lf 2007157))) (node (node (lf 121506572230797) (lf 864774700667502616) (lf 8781713116566119088160) (lf 121506572230797)) (node (lf 2023615) (lf 1144050654123114616) (lf 2023615) (lf 2023615)) (node (lf 139103053717661) (lf 8486340042399976734772) (lf 139103053717661) (lf 139103053717661)) (node (lf 139105067180253) (lf 882780299124572168) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 872488965) (lf 3375401) (lf 8117450174931155845132) (lf 872488965)) (node (lf 8264866511433774596240) (lf 1008898684836642856) (lf 122060555403356) (lf 8264866511433774596240)) (node (lf 17114325167) (lf 8412526029114077249560) (lf 17114325167) (lf 17114325167)) (node (lf 16443547845) (lf 806229005224329230) (lf 16443547845) (lf 16443547845))) (node (node (lf 9961593105864873598986) (lf 3473751) (lf 8117450176030667472910) (lf 9961593105864873598986)) (node (lf 11879653513) (lf 1035926879670681652) (lf 1071977664975962182) (lf 11879653513)) (node (lf 1794187) (lf 9298122869240100470812) (lf 1794187) (lf 1794187)) (node (lf 69826438324271) (lf 135801497845808) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1261038684137005064) (lf 107212585435160) (lf 990876586591518746) (lf 1261038684137005064)) (node (lf 132503030849681) (lf 1035945571368353878) (lf 132503030849681) (lf 132503030849681)) (node (lf 1108007568553951382) (lf 1080987067146305576) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980549845) (lf 5903651732698609958920) (lf 16980549845) (lf 16980549845))) (node (node (lf 52228882915343) (lf 1144021517937393688) (lf 8781442902787499622436) (lf 52228882915343)) (node (lf 12953526453) (lf 837756401773658142) (lf 12953526453) (lf 12953526453)) (node (lf 105784551419033653416149022) (lf 1117024661869101120) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 140203773386943) (lf 8707854069482969071624) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1105927) (lf 3391797) (lf 8191345237617185357836) (lf 1105927)) (node (lf 55528894341157) (lf 878300894926897196) (lf 96762392526896) (lf 55528894341157)) (node (lf 106115288670369) (lf 1144046256949018648) (lf 106115288670369) (lf 106115288670369)) (node (lf 1108016365720846502) (lf 135800021450778) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 97317584773261) (lf 3375461) (lf 8781650056275731136526) (lf 97317584773261)) (node (lf 130304007577741) (lf 1026927929907249210) (lf 8781650099156684619868) (lf 130304007577741)) (node (lf 7449731143) (lf 9372080982320913285148) (lf 7449731143) (lf 7449731143)) (node (lf 9372026984762366017742) (lf 1112518863486812228) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 12416393353) (lf 107215269789760) (lf 96767761055776) (lf 12416393353)) (node (lf 1466419) (lf 1117015862219309152) (lf 1466419) (lf 1466419)) (node (lf 136354475966616) (lf 8264979109117012951084) (lf 136354475966616) (lf 136354475966616)) (node (lf 13872528070710259515448) (lf 8781370829800298774536) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 105014032031887) (lf 1035913685531148316) (lf 1062939679261245476) (lf 105014032031887)) (node (lf 138001528610971) (lf 1116987275252531244) (lf 138001528610971) (lf 138001528610971)) (node (lf 9371954918370892693662) (lf 1144046261780856928) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 14167680482238421467232) (lf 8781289767206029213708) (lf 14167680482238421467232) (lf 14167680482238421467232)))) (node (node (node (lf 92919001391241) (lf 3309885) (lf 8117288046444081840142) (lf 92919001391241)) (node (lf 8412526040113757855876) (lf 1135001673426501676) (lf 1071964470836232252) (lf 8412526040113757855876)) (node (lf 125908377247941) (lf 8264898035527627112476) (lf 125908377247941) (lf 125908377247941)) (node (lf 136355549839528) (lf 90165322604580) (lf 136355549839528) (lf 136355549839528))) (node (node (lf 14161240211) (lf 3211631) (lf 96767358402586) (lf 14161240211)) (node (lf 91277957943850287122137102) (lf 1026926277485690944) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14430134419) (lf 8486313008707584557086) (lf 14430134419) (lf 14430134419)) (node (lf 679987) (lf 122057803939920) (lf 679987) (lf 679987))) (node (node (lf 33537319477275) (lf 138548129915004) (lf 990879885126238240) (lf 33537319477275)) (node (lf 1098979476296319140) (lf 131956831510630) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1810525) (lf 1144046258291195948) (lf 1810525) (lf 1810525)) (node (lf 17114816731) (lf 120955406614536) (lf 17114816731) (lf 17114816731))) (node (node (lf 53328528793625) (lf 878307491057238046) (lf 11811733552) (lf 53328528793625)) (node (lf 35738221977629) (lf 1116998270368809024) (lf 35738221977629) (lf 35738221977629)) (node (lf 123710025212065) (lf 806241099449761800) (lf 123710025212065) (lf 123710025212065)) (node (lf 3244301) (lf 720652910891106316) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 155653) (lf 3211535) (lf 6493992581253686394892) (lf 155653)) (node (lf 53330676293657) (lf 1008893187278503966) (lf 130853695766576) (lf 53330676293657)) (node (lf 68723570810925) (lf 1008923973939626070) (lf 68723570810925) (lf 68723570810925)) (node (lf 6913040483) (lf 990890333439754248) (lf 6913040483) (lf 6913040483))) (node (node (lf 756688309946753158) (lf 3522881) (lf 738668408912248846) (lf 756688309946753158)) (node (lf 11745435815) (lf 864786795295408174) (lf 107757508804676) (lf 11745435815)) (node (lf 8412670172895966150788) (lf 6420241642551826022428) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040960235) (lf 1112518861339328548) (lf 16040960235) (lf 16040960235))) (node (node (lf 14295670937) (lf 3359091) (lf 120956614574106) (lf 14295670937)) (node (lf 131404458762415) (lf 131954483134528) (lf 131404458762415) (lf 131404458762415)) (node (lf 1531274456545771588) (lf 1080966175753977886) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 2007251) (lf 130849870561360) (lf 2007251) (lf 2007251))) (node (node (lf 33537319477261) (lf 878287699444989976) (lf 8191237162221244547104) (lf 33537319477261)) (node (lf 93696104730989123072213014) (lf 1135033563021803622) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 68725987057693) (lf 8412553062806469427246) (lf 68725987057693) (lf 68725987057693)) (node (lf 2072701) (lf 7231916385199915925512) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1204359) (lf 3359007) (lf 9396289548) (lf 1204359)) (node (lf 88521223381137) (lf 878297596123529256) (lf 655430) (lf 88521223381137)) (node (lf 4228243487) (lf 8412417942723020161048) (lf 4228243487) (lf 4228243487)) (node (lf 13134604253569890156580) (lf 76970511982604) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 95118293082253) (lf 3260753) (lf 7231916388498450808846) (lf 95118293082253)) (node (lf 11342766245) (lf 1144021519413788718) (lf 999906878006476868) (lf 11342766245)) (node (lf 1679555) (lf 1080966175619760156) (lf 1679555) (lf 1679555)) (node (lf 139104396091565) (lf 16577691740) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 14429642899) (lf 3359103) (lf 8117450182627737239578) (lf 14429642899)) (node (lf 1369121227842879528) (lf 131955624009812) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 14832804037) (lf 6641611585233067819048) (lf 14832804037) (lf 14832804037)) (node (lf 8389566565) (lf 8781280757807751200776) (lf 8389566565) (lf 8389566565))) (node (node (lf 990879889489084556) (lf 1008913529116033048) (lf 11006509092) (lf 990879889489084556)) (node (lf 1515577) (lf 756690508969213980) (lf 1515577) (lf 1515577)) (node (lf 9298154428528259072156) (lf 9150620987438333214772) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 139105000063196) (lf 882780302345797640) (lf 139105000063196) (lf 139105000063196)))) (node (node (node (lf 4630814725) (lf 3522857) (lf 76971183226892) (lf 4630814725)) (node (lf 2617548835) (lf 1035935127954047016) (lf 14899216478) (lf 2617548835)) (node (lf 35738222010417) (lf 8412553050711841521688) (lf 35738222010417) (lf 35738222010417)) (node (lf 130307497435301) (lf 135799216062478) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 7600842263877932630150) (lf 3277149) (lf 78070694854670) (lf 7600842263877932630150)) (node (lf 26941055082509) (lf 1135006071473012788) (lf 1071986461069115462) (lf 26941055082509)) (node (lf 13758931085) (lf 9298167905236374257692) (lf 13758931085) (lf 13758931085)) (node (lf 13503584176538181550126) (lf 12013060156) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 10805780631) (lf 92368641548328) (lf 8191345245313766752282) (lf 10805780631)) (node (lf 132504104607917) (lf 1135024763170685014) (lf 132504104607917) (lf 132504104607917)) (node (lf 15101255833) (lf 9150620980841263448104) (lf 15101255833) (lf 15101255833)) (node (lf 9298276040562678857908) (lf 693629114774667272) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 88521357615255) (lf 878300893853155356) (lf 1071946878650122276) (lf 88521357615255)) (node (lf 12953526425) (lf 1134993977180651550) (lf 12953526425) (lf 12953526425)) (node (lf 140202833862871) (lf 9298185950421209350228) (lf 140202833862871) (lf 140202833862871)) (node (lf 9408965512754617893054) (lf 8781713103371979554824) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 4764852231) (lf 3408183) (lf 8781713105571002810380) (lf 4764852231)) (node (lf 88255274414894044227608580) (lf 954870334929666092) (lf 990888681219424304) (lf 88255274414894044227608580)) (node (lf 869299194036617376) (lf 7895918118056491204636) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 16175128745) (lf 98417028677664) (lf 16175128745) (lf 16175128745))) (node (node (lf 792721505079378060) (lf 3408231) (lf 720660608143589402) (lf 792721505079378060)) (node (lf 129754184654988) (lf 1116999922454822970) (lf 129754184654988) (lf 129754184654988)) (node (lf 16040845519) (lf 9150341752166807830558) (lf 16040845519) (lf 16040845519)) (node (lf 9372022478413690945710) (lf 120952453644339) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 85232590831888008332066826) (lf 123154967126112) (lf 120957017227296) (lf 85232590831888008332066826)) (node (lf 1482931) (lf 1144037463741677664) (lf 1482931) (lf 1482931)) (node (lf 6376087579) (lf 9150449846254446313516) (lf 6376087579) (lf 6376087579)) (node (lf 2039993) (lf 7231862342004387381256) (lf 2039993) (lf 2039993))) (node (node (lf 7010483411371519295630) (lf 1134992877333479452) (lf 1062939679261327396) (lf 7010483411371519295630)) (node (lf 35738222026805) (lf 1008901983707070510) (lf 35738222026805) (lf 35738222026805)) (node (lf 53332690051105) (lf 1135043461646352504) (lf 53332690051105) (lf 53332690051105)) (node (lf 3162371) (lf 7231817308207136849932) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 155655) (lf 3326223) (lf 738667310071709708) (lf 155655)) (node (lf 10625756967207516225560) (lf 1035914785042776094) (lf 655420) (lf 10625756967207516225560)) (node (lf 95509714830349899919687724) (lf 1135030261064368224) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 15504007331) (lf 1071955126732570632) (lf 15504007331) (lf 15504007331))) (node (node (lf 122891) (lf 3342661) (lf 8707601871202370748430) (lf 122891)) (node (lf 11745419399) (lf 1008901983371526190) (lf 1071964470836248644) (lf 11745419399)) (node (lf 5436399685) (lf 1080958479038251036) (lf 5436399685) (lf 5436399685)) (node (lf 16846282987) (lf 1466428) (lf 16846282987) (lf 16846282987))) (node (node (lf 954862087519273106) (lf 3375481) (lf 792718201510559770) (lf 954862087519273106)) (node (lf 855780697969049742) (lf 1135014321366990912) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14832804051) (lf 8412724190796216795166) (lf 14832804051) (lf 14832804051)) (node (lf 2056419) (lf 1071977669606621276) (lf 2056419) (lf 2056419))) (node (node (lf 10478164998020239958042) (lf 774702708119928856) (lf 999887084515360800) (lf 10478164998020239958042)) (node (lf 1515671) (lf 136355549569144) (lf 1515671) (lf 1515671)) (node (lf 12839492374438441861148) (lf 9298167915131978907694) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 70926889492573) (lf 8707655911099364409352) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 1335435) (lf 3178785) (lf 8781442889593360089100) (lf 1335435)) (node (lf 123705863938193) (lf 878304193193394216) (lf 15972810822) (lf 123705863938193)) (node (lf 12953575599) (lf 6862945483724127797272) (lf 12953575599) (lf 12953575599)) (node (lf 15369789605) (lf 135799081926668) (lf 15369789605) (lf 15369789605))) (node (node (lf 7526974222789667537028) (lf 3375445) (lf 8191147080333092323342) (lf 7526974222789667537028)) (node (lf 97318121808009) (lf 954862086377865268) (lf 120952453726278) (lf 97318121808009)) (node (lf 1695939) (lf 9298023790048298139676) (lf 1695939) (lf 1695939)) (node (lf 9298240007368016167116) (lf 15973376110) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 7895918115861830975622) (lf 3473791) (lf 882790197950447642) (lf 7895918115861830975622)) (node (lf 106114751783085) (lf 1135023667417153620) (lf 106114751783085) (lf 106114751783085)) (node (lf 12618104422856248672326) (lf 7084360464600666636328) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 7852564533) (lf 6493893499862860808200) (lf 7852564533) (lf 7852564533))) (node (node (lf 52229017165851) (lf 131951597019160) (lf 130852890460196) (lf 52229017165851)) (node (lf 8120639541) (lf 1026906486611935260) (lf 8120639541) (lf 8120639541)) (node (lf 53332690034719) (lf 8486529196882861523002) (lf 53332690034719) (lf 53332690034719)) (node (lf 70927023726687) (lf 1062924286098456584) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 13221568645) (lf 3457327) (lf 1071933684510670860) (lf 13221568645)) (node (lf 1351717) (lf 1116999921246863400) (lf 882802288551755824) (lf 1351717)) (node (lf 70922862567457) (lf 8412724187497681911832) (lf 70922862567457) (lf 70922862567457)) (node (lf 61029808136231) (lf 98415821193230) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 88520417992845) (lf 3211615) (lf 1071934784022298638) (lf 88520417992845)) (node (lf 59926672416781) (lf 864793392365174842) (lf 1071977664975962192) (lf 59926672416781)) (node (lf 1062970472097415308) (lf 9298185919634883772444) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 132507192058063) (lf 135802839941188) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1319065) (lf 95667176431662) (lf 90170691190816) (lf 1319065)) (node (lf 132503030800529) (lf 1026943869671735392) (lf 132503030800529) (lf 132503030800529)) (node (lf 16711852185) (lf 7084333445201925619756) (lf 16711852185) (lf 16711852185)) (node (lf 974935) (lf 87970057289736) (lf 974935) (lf 974935))) (node (node (lf 88521357582479) (lf 954848892238331932) (lf 8191237164420267802660) (lf 88521357582479)) (node (lf 16711622809) (lf 783720902826508332) (lf 16711622809) (lf 16711622809)) (node (lf 140202833862815) (lf 1135039061855010902) (lf 140202833862815) (lf 140202833862815)) (node (lf 70927023808609) (lf 78074720927756) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 10134610055) (lf 3522871) (lf 693632411967373326) (lf 10134610055)) (node (lf 125906229469349) (lf 1026915282369413164) (lf 8191345257408394657840) (lf 125906229469349)) (node (lf 680003) (lf 1080950782456741916) (lf 680003) (lf 680003)) (node (lf 16711983273) (lf 1112518861070893088) (lf 16711983273) (lf 16711983273))) (node (node (lf 1812127763) (lf 3178861) (lf 7231862351899992031258) (lf 1812127763)) (node (lf 26941189316623) (lf 1144021520219095098) (lf 26941189316623) (lf 26941189316623)) (node (lf 184724396580942) (lf 8264916051025648255006) (lf 184724396580942) (lf 184724396580942)) (node (lf 16175177905) (lf 122057803939910) (lf 16175177905) (lf 16175177905))) (node (node (lf 6862900449933387776138) (lf 125357412974692) (lf 10738466848) (lf 6862900449933387776138)) (node (lf 1482805) (lf 131956697751652) (lf 1482805) (lf 1482805)) (node (lf 14832853147) (lf 9371909854331165917228) (lf 14832853147) (lf 14832853147)) (node (lf 8389615675) (lf 8781388844198808289288) (lf 8389615675) (lf 8389615675))) (node (node (lf 8191210140627843072142) (lf 756691608145297438) (lf 8707854084876131860516) (lf 8191210140627843072142)) (node (lf 33539064504365) (lf 864793392700719162) (lf 33539064504365) (lf 33539064504365)) (node (lf 70925010313297) (lf 806222407751811080) (lf 70925010313297) (lf 70925010313297)) (node (lf 3482023) (lf 8191048000041778364428) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 548883) (lf 3473689) (lf 9395732492) (lf 548883)) (node (lf 106113677910173) (lf 1116999920575774750) (lf 1048636) (lf 106113677910173)) (node (lf 1564735) (lf 136355549151352) (lf 1564735) (lf 1564735)) (node (lf 59930162520133) (lf 806234502648332300) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 1269899) (lf 3490121) (lf 107761669537806) (lf 1269899)) (node (lf 1384489) (lf 1035923581135798318) (lf 1062957271447371844) (lf 1384489)) (node (lf 180325276237892) (lf 7084333436405832597532) (lf 180325276237892) (lf 180325276237892)) (node (lf 1639378441399517284) (lf 1466438) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 1237015) (lf 3473785) (lf 8781442897289941483546) (lf 1237015)) (node (lf 8781505959783715618958) (lf 963886881576763476) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14832804051) (lf 9298167906335885885470) (lf 14832804051) (lf 14832804051)) (node (lf 1859763) (lf 76974940848136) (lf 1859763) (lf 1859763))) (node (node (lf 121506840682651) (lf 810731505138958360) (lf 8191345248612301635616) (lf 121506840682651)) (node (lf 1466519) (lf 139654084452478) (lf 1466519) (lf 1466519)) (node (lf 139103322218709) (lf 1135039059170656302) (lf 139103322218709) (lf 139103322218709)) (node (lf 68726792364093) (lf 990866690986704904) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1597603) (lf 3195173) (lf 1071933684510588940) (lf 1597603)) (node (lf 123708011454617) (lf 954870334661230632) (lf 15838576720) (lf 123708011454617)) (node (lf 12819325087) (lf 6862972505321892069400) (lf 12819325087) (lf 12819325087)) (node (lf 16443613413) (lf 999897532962947084) (lf 16443613413) (lf 16443613413))) (node (node (lf 1171471) (lf 3539285) (lf 1071934784022216718) (lf 1171471)) (node (lf 11342749833) (lf 1008913530995081268) (lf 8590590022) (lf 11342749833)) (node (lf 1794243) (lf 9298113862040845713436) (lf 1794243) (lf 1794243)) (node (lf 9298226494919463764140) (lf 882803945067020336) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1261038684137005078) (lf 3309953) (lf 1062934181703106586) (lf 1261038684137005078)) (node (lf 132503030849705) (lf 1008923977362178134) (lf 132503030849705) (lf 132503030849705)) (node (lf 14967038163) (lf 8486340035802906968104) (lf 14967038163) (lf 14967038163)) (node (lf 16712114389) (lf 8190993954647226564616) (lf 16712114389) (lf 16712114389))) (node (node (lf 52229017165839) (lf 1134990678310223896) (lf 792723699739787300) (lf 52229017165839)) (node (lf 3825541145) (lf 774706006990356510) (lf 3825541145) (lf 3825541145)) (node (lf 69825364451359) (lf 1135039059975962682) (lf 69825364451359) (lf 69825364451359)) (node (lf 115457101795695841518534718) (lf 999873890375827464) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1351813) (lf 3309873) (lf 1062926485121794060) (lf 1351813)) (node (lf 55528357437477) (lf 1144021519011135528) (lf 8191237171017337569328) (lf 55528357437477)) (node (lf 96718788228421268288241712) (lf 9298185917435860516888) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 13208400242012120989734) (lf 84670381785114) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 97317584773263) (lf 3375457) (lf 8191345238716696985614) (lf 97317584773263)) (node (lf 59927477723149) (lf 1008908580441292858) (lf 122054381387856) (lf 59927477723149)) (node (lf 7449747535) (lf 1135039057962696732) (lf 7449747535) (lf 7449747535)) (node (lf 140203773485287) (lf 999906881429028932) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 101715631349897) (lf 102264246198330) (lf 738678305187987488) (lf 101715631349897)) (node (lf 8855301943827497320592) (lf 131956428857440) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1117015867253227672) (lf 1080962878158569516) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 2023639) (lf 720650712538939400) (lf 2023639) (lf 2023639))) (node (node (lf 122608365609119) (lf 1008913529384468508) (lf 90165322760228) (lf 122608365609119)) (node (lf 11585104751533025091634) (lf 1026915282704957484) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 8265145767599913156766) (lf 9298194964217533874272) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 70926889590849) (lf 639588118269378572) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 2751668233) (lf 3473723) (lf 6493974567954688507918) (lf 2751668233)) (node (lf 8412490009117514285188) (lf 131954482970668) (lf 107756837699644) (lf 8412490009117514285188)) (node (lf 1613893) (lf 6346436651858344083484) (lf 1613893) (lf 1613893)) (node (lf 131956832239784) (lf 882803944261713956) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 1728659) (lf 3309933) (lf 8707601877799440515098) (lf 1728659)) (node (lf 61027123585039) (lf 963877535526600768) (lf 61027123585039) (lf 61027123585039)) (node (lf 102157552558725185994768402) (lf 6862999530218191224862) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 958547) (lf 12013535302) (lf 958547) (lf 958547))) (node (node (lf 8043618172539877081226) (lf 16107724944) (lf 8707655924293503942688) (lf 8043618172539877081226)) (node (lf 12416622757) (lf 1135032463510175844) (lf 12416622757) (lf 12416622757)) (node (lf 14698569883) (lf 9371954890327439704108) (lf 14698569883) (lf 14698569883)) (node (lf 16980599003) (lf 107761266884616) (lf 16980599003) (lf 16980599003))) (node (node (lf 35736342749213) (lf 783713205909569566) (lf 1062939680603734052) (lf 35736342749213)) (node (lf 68723570860077) (lf 1116994971833925690) (lf 68723570860077) (lf 68723570860077)) (node (lf 12987084341976450695200) (lf 806234502379896840) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3227913) (lf 6493974566855176880140) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1204357) (lf 3195163) (lf 120955675049996) (lf 1204357)) (node (lf 123705863954585) (lf 1144021518340046878) (lf 122058944790596) (lf 123705863954585)) (node (lf 8523358271) (lf 1144050654458658936) (lf 8523358271) (lf 8523358271)) (node (lf 59930162274341) (lf 882782497342382092) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 1206988891270258698) (lf 3293515) (lf 122055320911886) (lf 1206988891270258698)) (node (lf 10920724715757726105608) (lf 1116988374428614702) (lf 8707854102468317904964) (lf 10920724715757726105608)) (node (lf 876623) (lf 1080962877084827676) (lf 876623) (lf 876623)) (node (lf 1639378441399468076) (lf 974928) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 10268893331) (lf 3219847) (lf 999883785980313626) (lf 10268893331)) (node (lf 35737416622125) (lf 1026937276360065108) (lf 35737416622125) (lf 35737416622125)) (node (lf 16443416773) (lf 9298194927933650157598) (lf 16443416773) (lf 16443416773)) (node (lf 8389599349) (lf 630578719320277000) (lf 8389599349) (lf 8389599349))) (node (node (lf 10805813389) (lf 878307490654584856) (lf 96768029491236) (lf 10805813389)) (node (lf 1368215) (lf 1144050657881211000) (lf 1368215) (lf 1368215)) (node (lf 9298167940976811344076) (lf 1080966177230372916) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 139104664527069) (lf 8117450172732132589576) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 2483101701) (lf 3408169) (lf 8191237151226128269324) (lf 2483101701)) (node (lf 8265006124671624773784) (lf 1008913530189774888) (lf 129757136912476) (lf 8265006124671624773784)) (node (lf 17114325151) (lf 8486313005409049673752) (lf 17114325151) (lf 17114325151)) (node (lf 16443547813) (lf 806232303759261710) (lf 16443547813) (lf 16443547813))) (node (node (lf 96217938927759) (lf 3490135) (lf 8191237152325639897102) (lf 96217938927759)) (node (lf 12416524425) (lf 131953476067380) (lf 120954869743686) (lf 12416524425)) (node (lf 1925259) (lf 9371909845535072895004) (lf 1925259) (lf 1925259)) (node (lf 69826438291503) (lf 107756703416371) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10805780631) (lf 85771571781660) (lf 999883785980477466) (lf 10805780631)) (node (lf 106114751766697) (lf 131955757768790) (lf 106114751766697) (lf 106114751766697)) (node (lf 15101255893) (lf 9150593959243499175976) (lf 15101255893) (lf 15101255893)) (node (lf 16980549813) (lf 6051225685288554807304) (lf 16980549813) (lf 16980549813))) (node (node (lf 52228882882575) (lf 711654512359882780) (lf 882795691481989156) (lf 52228882882575)) (node (lf 12416622761) (lf 864777999537930270) (lf 12416622761) (lf 12416622761)) (node (lf 105785658228184424664121374) (lf 1135039060378615872) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 1148555360443678942) (lf 8781641045777941495816) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 1006706695) (lf 3473717) (lf 8707854071681992327180) (lf 1006706695)) (node (lf 88253503491431971867082756) (lf 878304193461829676) (lf 990888681219342384) (lf 88253503491431971867082756)) (node (lf 869299194036617376) (lf 6198817663272125448220) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 16175128805) (lf 990890334647713818) (lf 16175128805) (lf 16175128805))) (node (node (lf 97317584773257) (lf 3391845) (lf 1062927585975828494) (lf 97317584773257)) (node (lf 130303739076749) (lf 1035935129162006586) (lf 999920072146010204) (lf 130303739076749)) (node (lf 5302181903) (lf 6641584558137745408030) (lf 5302181903) (lf 5302181903)) (node (lf 9372026984762366017710) (lf 1112519962998456388) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1269787) (lf 116557897359444) (lf 10737909792) (lf 1269787)) (node (lf 434227) (lf 1117015865977405536) (lf 434227) (lf 434227)) (node (lf 1794139) (lf 1080966176693501996) (lf 1794139) (lf 1794139)) (node (lf 1693419988264583224) (lf 720650715760164872) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 122606218076303) (lf 131951865454620) (lf 1071946878650204196) (lf 122606218076303)) (node (lf 104466155454618) (lf 1135001673762045996) (lf 104466155454618) (lf 104466155454618)) (node (lf 9371950412022486253726) (lf 9150621013826612281444) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 14167680482238421467200) (lf 5903651734897633214476) (lf 14167680482238421467200) (lf 14167680482238421467200)))) (node (node (node (lf 6198790635083801870468) (lf 3350935) (lf 8707583856803861233678) (lf 6198790635083801870468)) (node (lf 1368103) (lf 1135014320024813612) (lf 107760730013756) (lf 1368103)) (node (lf 1026937276964839618) (lf 8412471988117571960860) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1925227) (lf 98417297195044) (lf 1925227) (lf 1925227))) (node (node (lf 12147957907) (lf 3285391) (lf 10335256602) (lf 12147957907)) (node (lf 11142328850567594819598) (lf 1026927930309902400) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14698569875) (lf 9150395795362336374814) (lf 14698569875) (lf 14698569875)) (node (lf 111830139851395718072385586) (lf 135804584968272) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 51129505521691) (lf 138551552508028) (lf 999887084515196960) (lf 51129505521691)) (node (lf 466995) (lf 131956831969382) (lf 466995) (lf 466995)) (node (lf 68725987057755) (lf 9298276000423524368428) (lf 68725987057755) (lf 68725987057755)) (node (lf 17114816699) (lf 122054918258696) (lf 17114816699) (lf 17114816699))) (node (node (lf 53330676293663) (lf 954849991749959710) (lf 11811815472) (lf 53330676293663)) (node (lf 68723839311925) (lf 1135012668878323776) (lf 68723839311925) (lf 68723839311925)) (node (lf 15101321377) (lf 882803942382665736) (lf 15101321377) (lf 15101321377)) (node (lf 3260685) (lf 720652911562194956) (lf 3260685) (lf 3260685)))))) (node (node (node (node (node (lf 286725) (lf 3244303) (lf 738667308729532428) (lf 286725)) (node (lf 10625612834976808796184) (lf 1008913529518686238) (lf 11812208688) (lf 10625612834976808796184)) (node (lf 68723570810909) (lf 131955757809750) (lf 68723570810909) (lf 68723570810909)) (node (lf 7181492323) (lf 1112510063367127048) (lf 7181492323) (lf 7181492323))) (node (node (lf 756688309946753156) (lf 3547567) (lf 738668409583337486) (lf 756688309946753156)) (node (lf 15503532199) (lf 878307492130979886) (lf 990899676335620164) (lf 15503532199)) (node (lf 6912925767) (lf 7822194192156302082076) (lf 6912925767) (lf 6912925767)) (node (lf 15906726115) (lf 98417297588260) (lf 15906726115) (lf 15906726115))) (node (node (lf 14295670941) (lf 3391859) (lf 122056126218266) (lf 14295670941)) (node (lf 131403519221903) (lf 1116998270033264704) (lf 131403519221903) (lf 131403519221903)) (node (lf 1531287651155091538) (lf 9150422816960100646942) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 2007219) (lf 135805658841168) (lf 2007219) (lf 2007219))) (node (node (lf 51129505521677) (lf 711652313336627224) (lf 8781532972581023940640) (lf 51129505521677)) (node (lf 1515699) (lf 1144040758518464614) (lf 1515699) (lf 1515699)) (node (lf 68725718556701) (lf 9150422825756193669166) (lf 68725718556701) (lf 68725718556701)) (node (lf 70926889607277) (lf 792708305905909768) (lf 70926889607277) (lf 70926889607277)))) (node (node (node (lf 1335431) (lf 3440927) (lf 7231916387398939181068) (lf 1335431)) (node (lf 106113677893785) (lf 810740301231980584) (lf 14764703814) (lf 106113677893785)) (node (lf 8523341871) (lf 8486204919017992585240) (lf 8523341871) (lf 8523341871)) (node (lf 13134604257418382180388) (lf 98415686500364) (lf 13134604257418382180388) (lf 13134604257418382180388))) (node (node (lf 112711552868493) (lf 3293521) (lf 792711604440793102) (lf 112711552868493)) (node (lf 97318121824393) (lf 878304193998700596) (lf 8781713136357328388164) (lf 97318121824393)) (node (lf 1794253) (lf 9150422815860589019164) (lf 1794253) (lf 1794253)) (node (lf 132507057627309) (lf 14899634270) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10671546503) (lf 3383707) (lf 8191237158922709663770) (lf 10671546503)) (node (lf 1369129474381430828) (lf 1117009265149542484) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 16443482325) (lf 6862972514117985091624) (lf 16443482325) (lf 16443482325)) (node (lf 8389566549) (lf 630578723212591112) (lf 8389566549) (lf 8389566549))) (node (node (lf 1302559) (lf 1026904287253135384) (lf 120957285662756) (lf 1302559)) (node (lf 4362543157) (lf 774704907478728732) (lf 4362543157) (lf 4362543157)) (node (lf 9298167940976408625308) (lf 1080969476167958586) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 1139548161054703836) (lf 74772159971336) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 9463472261) (lf 3359023) (lf 990868890010042380) (lf 9463472261)) (node (lf 11208532131) (lf 131952670761000) (lf 130857722298476) (lf 11208532131)) (node (lf 35738222010401) (lf 8486340027006813945880) (lf 35738222010401) (lf 35738222010401)) (node (lf 134705543946405) (lf 135799216144398) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 7600842271574581174410) (lf 3293533) (lf 990869989521670158) (lf 7600842271574581174410)) (node (lf 59926672416805) (lf 1135014320561684532) (lf 130850474541126) (lf 59926672416805)) (node (lf 15906611405) (lf 9371954881531346681884) (lf 15906611405) (lf 15906611405)) (node (lf 140203907735787) (lf 120958292295740) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10268893321) (lf 107213659177000) (lf 8781641055673546145818) (lf 10268893321)) (node (lf 132503030833297) (lf 1135024766928781398) (lf 132503030833297) (lf 132503030833297)) (node (lf 16711868569) (lf 1117024660258488360) (lf 16711868569) (lf 16711868569)) (node (lf 991351) (lf 8117261021547782684680) (lf 991351) (lf 991351))) (node (node (lf 88521357615247) (lf 878304192388087836) (lf 882795691616272420) (lf 88521357615247)) (node (lf 16711688377) (lf 774711504548495400) (lf 16711688377) (lf 16711688377)) (node (lf 123710025162911) (lf 1080987070233313366) (lf 123710025162911) (lf 123710025162911)) (node (lf 70927023841401) (lf 1062924287440945160) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 9597689991) (lf 3424567) (lf 6051225688587089690638) (lf 9597689991)) (node (lf 99517413499043) (lf 963864887586111532) (lf 999895880608383024) (lf 99517413499043)) (node (lf 106115221553312) (lf 8264852999531353325596) (lf 106115221553312) (lf 106115221553312)) (node (lf 16711999657) (lf 135800424022048) (lf 16711999657) (lf 16711999657))) (node (node (lf 792721505079378056) (lf 3457383) (lf 8117288053041151606810) (lf 792721505079378056)) (node (lf 129753983254668) (lf 1135009370007896122) (lf 129753983254668) (lf 129753983254668)) (node (lf 14966972559) (lf 6420241643651337650206) (lf 14966972559) (lf 14966972559)) (node (lf 16175194349) (lf 120958292295750) (lf 16175194349) (lf 16175194349))) (node (node (lf 85232590957989897477251082) (lf 123154966773827) (lf 122056528871456) (lf 85232590957989897477251082)) (node (lf 1532083) (lf 1035953267949748324) (lf 1532083) (lf 1532083)) (node (lf 14967087323) (lf 9298023798844391161900) (lf 14967087323) (lf 14967087323)) (node (lf 2056315) (lf 738665110377365512) (lf 2056315) (lf 2056315))) (node (node (lf 8191075032088930599054) (lf 1135014318951071772) (lf 1071946878650286116) (lf 8191075032088930599054)) (node (lf 35738222026797) (lf 131953073455150) (lf 35738222026797) (lf 35738222026797)) (node (lf 70925010329681) (lf 1144050660901109880) (lf 70925010329681) (lf 70925010329681)) (node (lf 3195139) (lf 693631313126834188) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 286727) (lf 3375385) (lf 8117306059743079727116) (lf 286727)) (node (lf 10625756967207516209176) (lf 131951999672350) (lf 14898937916) (lf 10625756967207516209176)) (node (lf 95509714830349899919622172) (lf 1144037460319125600) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 15772442787) (lf 1112519958971924488) (lf 15772442787) (lf 15772442787))) (node (node (lf 221195) (lf 3162439) (lf 738668412804562958) (lf 221195)) (node (lf 15503581351) (lf 1008913530592428078) (lf 107760730030148) (lf 15503581351)) (node (lf 4765294601) (lf 9150359765465805717532) (lf 4765294601) (lf 4765294601)) (node (lf 1941613) (lf 13154803780) (lf 1941613) (lf 1941613))) (node (node (lf 954862087250788484) (lf 3408249) (lf 792718202181648410) (lf 954862087250788484)) (node (lf 1071961176731410598) (lf 1144019867797536832) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14295916741) (lf 8486511167091189219358) (lf 14295916741) (lf 14295916741)) (node (lf 2056403) (lf 120958292590684) (lf 2056403) (lf 2056403))) (node (node (lf 10478164998020239958028) (lf 878296495538143256) (lf 1062937480238071840) (lf 10478164998020239958028)) (node (lf 2023609) (lf 138554572365948) (lf 2023609) (lf 2023609)) (node (lf 12839492372788973043740) (lf 8486529190285791756334) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 70926889492541) (lf 8781442887394336833544) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 1597579) (lf 3211553) (lf 882782497342455820) (lf 1597579)) (node (lf 123708011454621) (lf 864783496760524840) (lf 1048646) (lf 123708011454621)) (node (lf 12953575583) (lf 8264898033328603856920) (lf 12953575583) (lf 12953575583)) (node (lf 130307497681093) (lf 990868890009886732) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 7527046280383705464964) (lf 3391829) (lf 8781442890692871716878) (lf 7527046280383705464964)) (node (lf 11879653541) (lf 954870335466537012) (lf 122052099571782) (lf 11879653541)) (node (lf 1794255) (lf 9371810766343270563868) (lf 1794255) (lf 1794255)) (node (lf 9298240007368016167084) (lf 1048627) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1253401) (lf 3506559) (lf 84667764621338) (lf 1253401)) (node (lf 97318524526737) (lf 1144030862913814612) (lf 97318524526737) (lf 97318524526737)) (node (lf 12618104422856248672278) (lf 8486313014205142695976) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 7852433461) (lf 639585917903945736) (lf 7852433461) (lf 7852433461))) (node (node (lf 18144022421519) (lf 131954482806808) (lf 11006902308) (lf 18144022421519)) (node (lf 4362543145) (lf 131951865495580) (lf 4362543145) (lf 4362543145)) (node (lf 69825498701911) (lf 9150611983537613340730) (lf 69825498701911) (lf 69825498701911)) (node (lf 70927023726655) (lf 1071931485487415304) (lf 70927023726655) (lf 70927023726655)))) (node (node (node (lf 1155205) (lf 3178801) (lf 76974404452364) (lf 1155205)) (node (lf 29139809902627) (lf 1134999474403246120) (lf 882802288686039088) (lf 29139809902627)) (node (lf 70922862534689) (lf 1080987066072563736) (lf 70922862534689) (lf 70922862534689)) (node (lf 13208400242012121219142) (lf 806234503587856410) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 97316511015053) (lf 3277151) (lf 78073916080142) (lf 97316511015053)) (node (lf 33538124849165) (lf 878307492936286266) (lf 120954869743696) (lf 33538124849165)) (node (lf 1695823) (lf 9150620974244193681436) (lf 1695823) (lf 1695823)) (node (lf 132507192058031) (lf 107764152664132) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12416393353) (lf 107214061830190) (lf 6493992592248802672672) (lf 12416393353)) (node (lf 132504104607889) (lf 1026943873429831776) (lf 132504104607889) (lf 132504104607889)) (node (lf 16711950489) (lf 6862999537914772619308) (lf 16711950489) (lf 16711950489)) (node (lf 2040055) (lf 6493974564656153624584) (lf 2040055) (lf 2040055))) (node (node (lf 122606352326807) (lf 954870333855924252) (lf 8707745998485074772004) (lf 122606352326807)) (node (lf 9150449853405299277976) (lf 864785696119324716) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 140202699612375) (lf 9298185957018279116896) (lf 140202699612375) (lf 140202699612375)) (node (lf 70927023808577) (lf 6493893502061884063756) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 11208351879) (lf 3359035) (lf 7231817309306648477710) (lf 11208351879)) (node (lf 125906229502117) (lf 1026927928967725100) (lf 8707854091473201627184) (lf 125906229502117)) (node (lf 1614019) (lf 9150296715071022415900) (lf 1614019) (lf 1614019)) (node (lf 16712081577) (lf 12013830180) (lf 16712081577) (lf 16712081577))) (node (node (lf 5570256915) (lf 3195245) (lf 738675005982015514) (lf 5570256915)) (node (lf 34637904994319) (lf 954868683447631936) (lf 34637904994319) (lf 34637904994319)) (node (lf 1728595) (lf 1080958479172468766) (lf 1728595) (lf 1728595)) (node (lf 132507124990128) (lf 129754385449030) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 8043492070650799079562) (lf 126453502009446) (lf 7231916398394055458848) (lf 8043492070650799079562)) (node (lf 93091568025198314593337380) (lf 1117018061242564708) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14967070931) (lf 1080987067414741036) (lf 14967070931) (lf 14967070931)) (node (lf 8523833435) (lf 738665114269679624) (lf 8523833435) (lf 8523833435))) (node (node (lf 8191210140077751713934) (lf 878294296917508126) (lf 8707863092075386617892) (lf 8191210140077751713934)) (node (lf 33539064504349) (lf 954865385248292922) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332555735073) (lf 806229004821676040) (lf 53332555735073) (lf 53332555735073)) (node (lf 3514795) (lf 8781343810401557757964) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490073) (lf 107761535320076) (lf 77978150488493595035746308)) (node (lf 123705863954589) (lf 1134993976845107230) (lf 13153910852) (lf 123705863954589)) (node (lf 4362592315) (lf 138554572406908) (lf 4362592315) (lf 4362592315)) (node (lf 59930162520101) (lf 12013633548) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 1155085) (lf 3539273) (lf 9530032142) (lf 1155085)) (node (lf 31339370061861) (lf 1035935128356700206) (lf 1071964470836330564) (lf 31339370061861)) (node (lf 180325276237832) (lf 8486285986010308657180) (lf 180325276237832) (lf 180325276237832)) (node (lf 1639370194860933164) (lf 2023494) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 2080579607) (lf 3506553) (lf 882790193923850266) (lf 2080579607)) (node (lf 1071961176664227982) (lf 1008922874092453972) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14832804037) (lf 8486529181489698734110) (lf 14832804037) (lf 14832804037)) (node (lf 1728691) (lf 6493884492663606050824) (lf 1728691) (lf 1728691))) (node (node (lf 10537361549) (lf 837753102903230488) (lf 990879887542419488) (lf 10537361549)) (node (lf 1564839) (lf 1135043454868357240) (lf 1564839) (lf 1564839)) (node (lf 123709890928797) (lf 1144046258425413678) (lf 123709890928797) (lf 123709890928797)) (node (lf 114852675792889672658288700) (lf 1071931485487333384) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 7158066364012550996100) (lf 3227941) (lf 882782497476739084) (lf 7158066364012550996100)) (node (lf 123708011454609) (lf 963862688562855976) (lf 15972810832) (lf 123708011454609)) (node (lf 17114325179) (lf 6862999526919656341528) (lf 17114325179) (lf 17114325179)) (node (lf 15906676933) (lf 1062947927746248716) (lf 15906676933) (lf 15906676933))) (node (node (lf 9961593097067773902854) (lf 3359063) (lf 882783596988366862) (lf 9961593097067773902854)) (node (lf 101716705222793) (lf 1026919680415924276) (lf 999920069864292422) (lf 101716705222793)) (node (lf 1925315) (lf 8265105201110486532124) (lf 1925315) (lf 1925315)) (node (lf 9298240007367613317292) (lf 1112496871911751728) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1261038683667218440) (lf 125353654517827) (lf 1071941381092065306) (lf 1261038683667218440)) (node (lf 106114751783057) (lf 1026938372113596502) (lf 106114751783057) (lf 106114751783057)) (node (lf 14430134423) (lf 9150422822457658785832) (lf 14430134423) (lf 14430134423)) (node (lf 16712114357) (lf 8707502788712033533960) (lf 16712114357) (lf 16712114357))) (node (node (lf 52231030448159) (lf 1135014318682636312) (lf 8117360116132747804708) (lf 52231030448159)) (node (lf 8120639529) (lf 783713206245113886) (lf 8120639529) (lf 8120639529)) (node (lf 69825364418591) (lf 1080987068756918336) (lf 69825364418591) (lf 69825364418591)) (node (lf 140204578824415) (lf 1062924286098538504) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 1613957) (lf 3326257) (lf 1071933684510752780) (lf 1613957)) (node (lf 55528894308389) (lf 783720902490964012) (lf 8707746005082144538672) (lf 55528894308389)) (node (lf 96718788228421268288241696) (lf 9150620972045170425880) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040911075) (lf 882803943590625306) (lf 16040911075) (lf 16040911075))) (node (node (lf 88520417976457) (lf 3440993) (lf 8707854072781503954958) (lf 88520417976457)) (node (lf 97318390243469) (lf 1008913531397734458) (lf 1071986461069115472) (lf 97318390243469)) (node (lf 5436465167) (lf 1144046257217454108) (lf 5436465167) (lf 5436465167)) (node (lf 140203773452463) (lf 1112511166905303108) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10805780617) (lf 107214867136570) (lf 8117306070738196004896) (lf 10805780617)) (node (lf 8855301943827497287824) (lf 131956428505155) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 136353804877976) (lf 9297969755648862617644) (lf 136353804877976) (lf 136353804877976)) (node (lf 2039929) (lf 8117288043145546956808) (lf 2039929) (lf 2039929))) (node (node (lf 87421577519247) (lf 1026906486276390940) (lf 990882084149575716) (lf 87421577519247)) (node (lf 94905178124558541550665754) (lf 1035922481959714860) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9371954918371161194654) (lf 1117024664016584800) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 70926889394241) (lf 8117206980551277395980) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 9740061028098481635332) (lf 3506491) (lf 7231844330904412749838) (lf 9740061028098481635332)) (node (lf 8412526037914533249156) (lf 1116987274916986924) (lf 990899676335603772) (lf 8412526037914533249156)) (node (lf 6778691653) (lf 6641584557038233780252) (lf 6778691653) (lf 6778691653)) (node (lf 136354878750888) (lf 1112496871106445348) (lf 136354878750888) (lf 136354878750888))) (node (node (lf 10403111059) (lf 3342701) (lf 8781388854094412939290) (lf 10403111059)) (node (lf 11142112670088899641358) (lf 1008911878976176192) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 14430150867) (lf 8264952079822667284510) (lf 14430150867) (lf 14430150867)) (node (lf 1007715) (lf 16576938054) (lf 1007715) (lf 1007715))) (node (node (lf 1286173) (lf 136349106659448) (lf 8781442900588476366880) (lf 1286173)) (node (lf 134702591025317) (lf 1144039659006836836) (lf 134702591025317) (lf 134702591025317)) (node (lf 16846119067) (lf 1117024660526923820) (lf 16846119067) (lf 16846119067)) (node (lf 16980598971) (lf 9127378952) (lf 16980598971) (lf 16980598971))) (node (node (lf 53328528793629) (lf 810734803673841694) (lf 11811651632) (lf 53328528793629)) (node (lf 68723570860061) (lf 1008911879311720512) (lf 68723570860061) (lf 68723570860061)) (node (lf 12987084341976450596896) (lf 12013600776) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3178765) (lf 720652910220017676) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1335429) (lf 3277083) (lf 122055186694156) (lf 1335429)) (node (lf 106113677910161) (lf 774711504212951080) (lf 129755526299716) (lf 106113677910161)) (node (lf 4228341807) (lf 1144052853481914492) (lf 4228341807) (lf 4228341807)) (node (lf 13134604257418382426180) (lf 882803942651101196) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 9887652997285959254020) (lf 3342667) (lf 129751902421006) (lf 9887652997285959254020)) (node (lf 10920724719606218145800) (lf 1116999921649516590) (lf 8781641078763290329156) (lf 10920724719606218145800)) (node (lf 876635) (lf 9297969746852769595420) (lf 876635) (lf 876635)) (node (lf 139104396091627) (lf 2023504) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10671562903) (lf 3375485) (lf 1071941381091983386) (lf 10671562903)) (node (lf 35737416622121) (lf 1035944471856726100) (lf 35737416622121) (lf 35737416622121)) (node (lf 1745093) (lf 1135039058096914462) (lf 1745093) (lf 1745093)) (node (lf 8121131109) (lf 630578719991365640) (lf 8121131109) (lf 8121131109))) (node (node (lf 14832378013) (lf 954846693215076376) (lf 11006345252) (lf 14832378013)) (node (lf 2023591) (lf 1144052853146370172) (lf 2023591) (lf 2023591)) (node (lf 8265136760400524181660) (lf 9150422829054728552500) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 1139548161054703836) (lf 8191237149027105013768) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 4630585349) (lf 3424553) (lf 8707745985290935238668) (lf 4630585349)) (node (lf 8265006124671624741008) (lf 1026913083346157608) (lf 130856648556636) (lf 8265006124671624741008)) (node (lf 9371810785588751483038) (lf 9150395792063801491480) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15369543845) (lf 12013649934) (lf 15369543845) (lf 15369543845))) (node (node (lf 113810124972175) (lf 3539287) (lf 8707745986390446866446) (lf 113810124972175)) (node (lf 6789194545579406164104) (lf 131954483036212) (lf 1062971565098647622) (lf 6789194545579406164104)) (node (lf 8634058124478226382986) (lf 8412724189696705167388) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 13503584176538450182222) (lf 107764152565820) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 10268893321) (lf 107212853870620) (lf 1062934181703188506) (lf 10268893321)) (node (lf 97318390276241) (lf 131955758227542) (lf 97318390276241) (lf 97318390276241)) (node (lf 16711868629) (lf 9298167911833444024360) (lf 16711868629) (lf 16711868629)) (node (lf 16443547861) (lf 84671522357256) (lf 16443547861) (lf 16443547861))) (node (node (lf 52231030431759) (lf 878288799225069596) (lf 90164651589668) (lf 52231030431759)) (node (lf 12416622745) (lf 1008893187614048286) (lf 12416622745) (lf 12416622745)) (node (lf 105785658228184424395685918) (lf 1144046259633373248) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 1148555360443678910) (lf 990866693402886152) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 4764803079) (lf 3506485) (lf 8781641047976964751372) (lf 4764803079)) (node (lf 88255274414894044227608610) (lf 864785695783780396) (lf 999895880608301104) (lf 88255274414894044227608610)) (node (lf 106115624272048) (lf 6420178592157042720796) (lf 106115624272048) (lf 106115624272048)) (node (lf 16711999717) (lf 1062947928685772826) (lf 16711999717) (lf 16711999717))) (node (node (lf 6493974569610265067656) (lf 3457381) (lf 87971265249306) (lf 6493974569610265067656)) (node (lf 96768634421388) (lf 131953878720570) (lf 8781713149551467921500) (lf 96768634421388)) (node (lf 7449862223) (lf 6862945487022662680606) (lf 7449862223) (lf 7449862223)) (node (lf 8855513644349823500462) (lf 107764153057348) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 17044376608787) (lf 116561319952468) (lf 107762877497376) (lf 17044376608787)) (node (lf 483379) (lf 1135030260728823904) (lf 483379) (lf 483379)) (node (lf 6376104027) (lf 9297996777246626889772) (lf 6376104027) (lf 6376104027)) (node (lf 2040053) (lf 90169080578056) (lf 2040053) (lf 2040053))) (node (node (lf 122608365592731) (lf 131954482839580) (lf 90168543985700) (lf 122608365592731)) (node (lf 137451705688242) (lf 1144008873016803372) (lf 137451705688242) (lf 137451705688242)) (node (lf 1843297) (lf 1117024664285020260) (lf 1843297) (lf 1843297)) (node (lf 116061638510497148659564608) (lf 84671790792716) (lf 116061638510497148659564608) (lf 116061638510497148659564608)))) (node (node (node (lf 684626317392527492) (lf 3375425) (lf 90169483231246) (lf 684626317392527492)) (node (lf 3154452519) (lf 1144008872681259052) (lf 120952453644348) (lf 3154452519)) (node (lf 954875284410613892) (lf 8486258964412544385052) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7449976939) (lf 90167940087844) (lf 7449976939) (lf 7449976939))) (node (node (lf 12147990681) (lf 3309935) (lf 107762474844186) (lf 12147990681)) (node (lf 97318524477583) (lf 1035933476740448320) (lf 97318524477583) (lf 97318524477583)) (node (lf 8043744303020015894674) (lf 9297969747952281223198) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023669) (lf 129754385449040) (lf 2023669) (lf 2023669))) (node (node (lf 33537051025421) (lf 139647641542782) (lf 882793492593016864) (lf 33537051025421)) (node (lf 466983) (lf 1117019160754192486) (lf 466983) (lf 466983)) (node (lf 51133398294557) (lf 9372062976718496792620) (lf 51133398294557) (lf 51133398294557)) (node (lf 16846250171) (lf 129751499767816) (lf 16846250171) (lf 16846250171))) (node (node (lf 35736342732825) (lf 954870333990141982) (lf 120958090969136) (lf 35736342732825)) (node (lf 35738221912093) (lf 1144019868133081152) (lf 35738221912093) (lf 35738221912093)) (node (lf 15101304993) (lf 74771488727048) (lf 15101304993) (lf 15101304993)) (node (lf 3293453) (lf 8117288045344570212364) (lf 3293453) (lf 3293453)))))))
set_option maxRecDepth 524288 in
private def p40160 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xebc14f883b107a210c3f987e90fde22dc47188af112a125c58f8b6716362cdc5a6874b09e2121c2f3852c963f2ccc58f8b3b16a21cac23b84f10bda140a599c74b0c0a4b8432986bd090e2ccc5a487d7168a4e463b887a0a71f2bfc57d8af316f62bba9bac0230956006c0178481069e4dd29bec27f0cc600bc33484ab0036120403a937d0a8e1534039938f12c225744b78b7b12d54e3e0498091029a03829c6cafb04aa297a9bec4ab003600bc2408319005a269c4d5937d0c0a1d2c1a3834f04ea26344cd8255075e0a6c41d87f311c6194c9c5c491091e47229c4c36506f54e0e52393832712153403a89aca7130244049807312e6038425d84b3095600bc00d8b2308fe01d44d685470a9e08641128b3d16aa283c2ea89dd0b3e16c42c19387a592124c94d5385901e04d29c1ca4704fe0c64011801b270a153c9c1538586324e142a3854d27022d5425d84b30956024c0488f790bda179c4b980e1043208942ea859f1f714e16523827f0046006c9c1c9ad01060ed414f88410fda20544b98093012203849b7c1f102754d9e9b3936e892f125c24c8b13090e2d9c23b8b1e96272cdc23b8b12a703008c00d937f82a2020a9bdd19d24060b4c809537985aa47da9bbc76d07ab0d7c1ea536781260244011801b26ce198c4bb80e326e2020a9b3d37701260244011801b26f64de4255802f0046006c03e897712de19a4240896b1eee121c4b0853f26ce25729bdc4ab005e008c00d937112ee19a42a3854d09024dd29bbc4ab01260244017801b00e6038c4bb89450cd2198c240896b12de01d449c85470a9a25844ae8b7b890e11dc90b43138126024418986b916f64dbc37386cf0da64ddc03980e3128a4dec9bec07512714dee049809100e6038c4b7897f097612cc255802f003625dc33485470a9a153c24085d312d625844ae89650b5e121c23b9288a6ef4ddc9bd937112ed4dee04980910046006c4bb93798106038a9bbc0930122008c00d866926ee020c071894512d625bc3a580910126038c14092e111c61fcc41d9379076a24e29bcc0930122038c14e824d04aa0b8c4a45377804612ac00d802f0902151c2a6937126eb02044b5896f12c2257423b9373890e3e629b8c09301224dc4071536f81260244011801b26de020c040937182ae03929b7c09301224db6071897296f70c4c25d84b30126024418286eb148e2e2c3a78b7b00e601d44d689730a8e153c19b8b55160603843e887d704322e4c5c785d50ee21f029b1c25505352dee3a786eb148e0c1418c86b9097a12cc9b1865f0db62dec3a5828112e60cdc58183af053e20ec42087f30fda238c40a8655090e2cf42a1854716aa26b43eb8205171e04e43b881170f82174450753638dd6008c00d86750dae2e4c9b180830102153c19b8b5526d71f44581536397264dac5aa87d126c54dae5b584ab003600bc240854916464d9e23b8f74862712ec25984ab012600bc011801b06220c4c3a9828f062e10b421d843926d6291c5c58b031726283c32f936709022dac5aa854f0a92150c04189ad16462cf42ee807508ee16dc7cf536b8676198c4bb536396060cdc4b9431381260c4418c831326c6291c5c58b7b05021d3c3a58973066e2c0c1d7936716aa153c2a48543135a2c8c59e80750232121c278829f0a6220ec9b4c927116d4d9e3eb87d1171e2e4c21d93658ee21efa9b1c33b0cd225da189c3190cea19dc19d8331067225bc00d802d04ea008c040831312894d7e048936126be3d7a9b0cf1f1e36123478e535f85a63dfa189c2810e9612ac00d802f090225ac4ac8949075e095414d883b062618143f9896111c6121c32943138a7e151c4ae893908ee01d47b2431186220e5c189535d8bfe05340cf8240a6b7091c14953598ada05ba9abc1c9038a05cc1b383df0e120e8a3d4c7a90e021e929aac3670eee0f8a696c3b3075a34b29a9c36707b94d4639d87a688cf0e14989887e88c7119c1c48462a69f36ec6f287cb1bcd4d36292859ea697068402980aca69310c43e05347833a4d0a9a2c1012687024402780aca683024416e84cb00a202ba99fc8f11117242c445533d872e117a299c74d0a654cee264804f034602b2979c05325e50bee17d838510964ce64898866a66f024402984c5015d4cd65cd8b5b0fa22c1a999c2d7015d24b6496884d9206213297dc36b02464bea08ec11f023a175425d8036a663024c062532f80820b1404d932d864a4cae3fc891d10a14ca61dd8460a64f1ff4462c8fd11894c9634284bea6470524084483991a220e2990c56f0e314c7e17880b8a63b15cc25f530380824c0c04d531b8f2a1a6a04dc08b013502e604680b8a6330aec0405317878a1192447c91b111d4c561c288592627249c4315311885a0c5a987c06501714c3615a8080a5fb10f43b892fca6171fdc401c91b10054c260a183a29037246c40d5307903a2474402530591ea23443ff530384c21fec41bc90b106d4c0620b835f07ce0f5297fc4f10a5d4bf63a885cd0f814bee3a9828707450f4e1af83e707a54be621b92f78efa0f8297ac4e901914bce2628480a5e31d4436b92ef851e196a976c6050c414bae19f80a505d14ba61d3835d04b60fe41b752e785720aa41d14dcb8e961d346e552e5882e10646c352e3874e0f9422a52e18c0a19423acc7470eb130fe1d383b1187d) (ReplayFast.packedGroup 6 0x297c5818b0f0d4a1dc43d2460386262b149f8860316c72c3c3ec8b628c070c4c56293cd13461dc43018a3b15ee18849e18ab29223244c488462187f24f4a301c313279a0b0404a87d9160628bc3018aa927a60fb49aa8acc8c070edc3b887510e8e12ec25983650e7a1e7c34786a1271a2bec38f875d121e1fa446e86210c06181438c8aff0d961efc3de843d0a6a1752562c9a3158a0c4a5afd3f916c61f1c5af53f98fa61f345cf53eb81260ce49f753dd96aa1f4c5c749d393a61f344f44ac5a7ba1f4c3e68ac5149e4ffc5294ac585824f743e987cd27f24fb45628ae715d610c49f54ac585824f743e987cd27f200b400d9401280a10c49f589e507e6501c22f83bb04e22b141299402a80f0d3c4bd5403812a0244a0153eb8ea21ea43b893eaa80b0b0404a8091005a006c4f48b9f07e61ea4350827516ee0954a01d1c121d606048035401812a02440d2822b12fe024404a81a5045625ec9ffc02b00361dc43d1873b0e7a043a9fcc4bd09562e4c5c787a90ee21ac439c87a2a7bb4f749fc93ed15aa02544e983f316aa50049ff83bb08be10bc502816121f94ffe015801b02114f76a01846293470c4c3ab84bb095600ac00d851b0b3e16742aa819f021e1cf49ee89a308c60eec230843127fe500e5aa9401869e25929ffc7cd17264fa61a7897e93470b04016801b27e2268c3ec8b03145e266c58787710fd61e844fc86a103f609d49c6914c93474fc4160802d003628ec4d18af716c61dc43f58b550f42281435081f904ea2d3412a914ca7bb12ac25d859d0e7a4fa49f893fb14d22d8c3b893dd16a94fa623183bb08c210c49fe93e914d14ff63e68b93068a29fa9fdc091005a006c3ec93cb14be1cf439c879d04ee0b9a9fcc22b12c94fde09c93f5912a245a9f9c3ed27a54fc63e687cf15ed4fbe3698310a7db02549dcc36727714fae37387bea7d30d0c4b253e7853e1d749f2c841120624529efc09117264f8c53f53cba7be4f2a9f1c6a505c94f864c6834513594f7e3e687d9161e297c581877127bb1a943d053db8d421e829ecc85b27af1fa4487875ca7ab18b413a4ac595661f4c56253d3876e1d1c1ae872304a64f463ae836f279f4ea448753cda7962d7c3ea8af6a7971f4c3ec8b0aa79300ac00d81eb8a3604420f3c1e7073207aa9cdc75127354f1e3fc93c5923a20ba3f5c43d0fd54f0e39e87a2a7831cf442153bf845a25da9dec34f01c94eee21884649027244c40953b988560f729dbc5950f451fae04a809302521faa9dac3bb0e860d94016801b06f6146c3d486a10d4a09d2473c90311cd4ece9d68134a763248440849058fe6241437e53afa6d2203a9d6d3a910214eae44093a99242216a9d3c38d0712025404981e50bfa07ba9d2c77d0f814e8e3f98863070920fe489883ea743249c471539f826a4c4e1c29313101d0ffe1ff813508a6204c4898882a73b024c04885fd01c14e6e2188771023a1f029ccc09513d2286c53f8aeb272f05841f990fca72b1c441d1538f876a0a7c09c88159082240c40a53678056008c29c81cf02594be6011801b0105047625d84b3012a024c017802d0046006c2ea811d043607925bdc659074521fe43f8452953b1d4421d87c10f861c4418083a2952b153c4bb4a578046006c521c1570105288e2468e0090871dc43d146f7812a0244015801b034a042a24bc4870ca90c4e9b38319062612f425986f7092e1ae43758a4717161b7c370827f0eca1d7c32f86591086288c1ab8b03075e290c5b58a5704ae4e2455e4a5788320ebc13f829b1076292e3f9884705f1290e523831901260244126829b10821fb49c0881501c207c40a689ad00ea04ea511c34312e522563f7881690872dac255801b005e1204523802d004629cc1a9835104ea09542188843135a020c9c748438e9e024c048854d04622c8c0708477028e39d41d146f786322a745118a990dda19a43318a95129a0d1c1a786f7075e2a1237bca910c0a288c140874b0956006c0178481005a008c13a8a5704aa0a6c41d87f311c6194c2438a8b0a8e020c4c8807526bd125e9b384970dee2e2a3f5c5d103dd1bde3768a4b0046006c521847516f619745bf9393112a020c040874b04fe0c6404a8347069e29dc58383af08320a7c41d883f0fe61fac43788e31106210c5a084870caa194c35e86f717364c045718b9786ce4be2421cb0706321d542a28b5b266a1f5c3e88b970ee21ce43de88430ba2114c0fe8a12a727124c59d4b7b9486292c0168023003619dc5b7875308ee2c9c4bb8347069e09d453b825516f6020c4d8938f80ea3d7a5bdcb07097612cc2a0854b16b64cd43eb8b970ee21ef43df843d0ba9290e255802f0036290c32e8b7f16f6147c23f538386ce1d443be8718a6fb468c169922a96f7008c00d9219242e12442438f7512ee2d0406e80830a8a457c2f98b5a9487292c255802f005a006c2408b6f12ee0d1c13a8a7704aa468224bd367095600bc00d93830cd2198c2408497148628fc9be85470a9a28dc5bd8a32a6fb008c00d808326eb2254599cb3324322cee24792249667124c58fc491242d125e0119367270612ac00d802f0cd212049be8497010622567bc8f75091a3dda421c09526aa1e843b8897f15d60d1c1f38a7e892f4df413f86630956006c017866909021bb43af83190a8e15342a79375271e)) (q (ReplayFast.packedGroup 6 0x14c41c2848f1be126b618982a102a6291c0a88545135a2a643e38b8f12f62e7e0498091069e037a54cc721076e1d1c5cf8b490b0e293e278875d0a0e243c525c921115d26b618987210542152c0a0815306ca291c1db8151003612ac017847f0e8e1d4421889950746119413e8319135a4e741a78a990f862b7c20f86b90eba292c48649ad8862265497b809512f625044aa858702c226b47a34a47949e291c3ea87c7145e294c2188465069e25129b7c4f10e8e2a8424389db0ea641e44de811b25fe16a42db89e90ee21ef436589dca0f3025404981e7023e17340f289e9085e1f3c4e44ffb823606ec97f4b0fa0f2123483b4aa1812a024c298852d023616a40f389bc936b3fec7fc848d1ff926b604a9125091e44c21adc9e50faa2722150c313054226b44da835b0056006c5508a53173e1f5438e8b0f17264dbc085822f27d2118a9b7c3b90e8e14f45a4807502321d745c1d3f5026d2a8618982a1135a26d41ad87cf0f8e2e3c585802b00362a84085822f280e118a550ca4f07721d1c29e8b4500ea046409b880f102e1fcc3f788b7122e1d7437a871f0a622dcc243865d170526d64da87c7137126b61ad802b00362a849f0936f135a04249da810aa7c3166411793fea6df4dbc550835b27c208dc03a8944a7c34dbc1ad802b00364fe4085850100ea4faa9b7c31307722a841ad802b00364f849b793f90212042c09b83bb0a7a118421789a2a7df177430053e186260ee43a388170fde245c9f093e78e421d729f0c35b27ce4f849f793f98b324ffa9f7c02b0036042a9f0d3e727d60c4c55082a106b60ee49f793e117254fbe2ca93ff0a7a4fbc9fc53ff812a02440d253f9902e1fbc48b880f0fe622dc1dc8747012a024c59e875d02321bd429785a90b6e079c50753ef8056006c9da8108a7d72a841ad8095012200ac00d8a330b2a291c9da81a502114f9e1ad8aa104460a8418993e71646205c3f78917101e1fcc45b83b90e8e14f44d1875d0dea2e4c59e93eb141d4f9e40b87ef122e203c3f988b707721d1c9f3875d044608bc3a3802b00361bd4391810b0a7a4ed44d189f715624fae2db852ea7cf2cbc9ef93b50e462b229efc747102e1fbc48b875c95430d6c55083130e8e4f9c4cd8a2f07722c0c9f5853d15e601d408c8137101e205c3f987ef116e245c3ae86f50e3e14c457d848727bd4fae015801b021608b44ac53e786b60a84189802b00361f3c1d98b9314a626e49f0810b045a25fa9f0c7470a7a4f9a550c2a106b60c4c3a38aa10dee14f49f087cf07662e4c52989b927cf2d2403a8119026e203c40b87f30fde22dc48b875d0dea1c7c2988b77090e19745c353e1961e266c51783b90e8e0254049853d15e601d408c8137101e205c3f987ef116e245c3ae86f50a5e16a42db81e713f12a86015801b15410a861ad802b00360a8455093ff05414e7e35087a8958b0d1c1714aa18b321654085498985064e7a3d2c92712190a863d282a0929b1d1c56242a186260a841ffcb8f0faa2c0a150c35b0626024c0488989129a0a8452789b5281a2c2c1db832127c24f9c039940f12f60cec0708aa1045a10641ff89e4a7cf4e34a06938ea7c307c40fc92f7142d4e36049827d050209fc5c18aa1150b1b2c21d831685430c4c04987d50e3a28bc4cd807505420c6418d93ef15090a861db87470eba24543f6884127ba0a84140938d27bf197457f53dd876e1d1c9f34989862626249dec97b0faa256253dc9031081295e049833127dd26260498091068e039452b80e2929b297c3ea8a7a8f4b0d6c04980910f4a25345398949046e4ef24a6c43106b6262454c897306b610c44c48a9927d6253254cc093012208dc9ee93bd15314f76049833708ca0e2c186498986b60c4c4c493dd046e4bdc04980910046006c04180df069e291c5078117063609fc1ad823725ee10c44ca831307721d443a380930122008c00d808301be4e741a787c315be283c35c835f083e01d47be82fb036a4e3a9eec431132a0ee43a3897b12aa1c741fa876d083e0f549ee886ea5ef025404985cd03cd265604a899186ce4bda4c4c7a508620d6c4d693eb13224f7c4c68989063626541a78938932b26344c48095012600b400d846507764e9c1388995130e094c840914f035643a29efc23712714f763f98ac5921a1d723d2c43127ba1e94523834515894f7616089ad27c22b1630187eb8776117a3d2c31308622b141ad87eb0776118422f83450f49268e08c811714011fae3018a9904fe268c08c8117167a1fac5074ac581260cb4186838b08bd180e04883450c060b924d1c3b727da1d1c56f835f083e0e1443187f310b22e3c55e871d07e20dc23d2c23712e5180e048802d00360d14351827705bd0d6e1898091005a006c4d1860306b629a450f87a5279a4f74218834505ca0b7c22f86a3077609da3d2ca69143e1dc45aa86a50f49287e5af8ae716a90d6e30189a306261f4c3e68ac5143e0d6c9fe93df27f1287e5278a1f148e2b9e35287a886b72b1421883130fa6180c3a38095076e502c53d93dd136a0d149f58aa104fe5034a07835b026e203c3f98863070a107c9a98ae686b702541ad835f07ba2b9aa07c093012201cc071897aa81b046408b8b450fd6285aa05c9a327fd5026373879ea8071cec3d154018dce1ea2562c3130fb21f3430189a3279a) (q (ReplayFast.packedGroup 6 0xccc33086de92df2af456f8b6b143e29ca06fc09526aa0a84016801b12de1dc44ca80df0682272413c89f7144e1f6456a8ab3169a27945344a27803600b413c8acd15522bec52f8a1f84b60fb48cf49f7803600b413c8ae315822c1c5b78a7713cb0f9412d919e93931ce49ed40df85420c4c4e4802d0036037c1cb89e507120afc335827893cb02449f140df92de1dc43a88313097612ac3df80df0b3e500206fc96f0542265418989c901be156c11289e481bf024c04880df13cb25dc4b287d912b12726015801b02a2043a4cac3c308620d2c22f496f86260a841ad834b08c62794113855a86b7265499a431385420254048802d0046006c39d83130b361e8c3d481a50ee204044b7835b132a0f0c11589c10d421a941a5827908be0e5c03f82be93832d543e68b9292df0a8425e84ab012219bc33686b10fda0b7c19e8b5512a34dac5c947ed8126024415a82af26d90d6e04a9355097612cc016801b16b62b8c5608b9b266a08545c58a130bb21a8435285b316de29dc13c825b07da470a189c73b06b60c4c3f6432b8ea219bc333866d0c221ac438c839107261efc36f832b06191fb6015801b0fda4cd44a2c54d0211216e2d9816122391fb6150802b003604242a6814d08c60d2c5c5435b8e7602549aa82a1097612cc049802b00360d6c08493c90a8205349cd85d308c625bc0f3834b27321f345aa435b932a0c4e3b893c90f450a8604a83130e8e0a841ad895113821fb43ec8945132a28bc3b883b726aa2b344ed8aa90e461d7448787e910b627dc4e489e507de1cec9e993ca93ef1c8c3ec809526aa2b341af8a2f076e02440d293fb04a60dca4f2c02b003604424edc4bb09561cf43d180ff020a167a4d6c51b0b3d251618987ed0f9a270415083c5128a21045c9494586261fb43e689c112a21e141ad82a1097612ac04a894514a626b49da80ff26aa118c2cf8aeb280a4ff24e6c7470e424bfc3ae87a58f4a22da4dec6e90f3d26b604a93550f9a00b400d83c508c611842188a5317262b2457593fd0c060fb41298271233d1fb61ad83130fda2d544d6835b06260a844a889c10fda25145aa83c5097612ac016801b06ca1cf49da80ff08c60dec2cf896f273e09d24d6ca3b15664fb43018ad527e629a2420c43108c11fb6189835b14760edc4a882a10e8e02444ca8af716aa26b44de89cd0eba24543f68841053609344ed8ab30c4229a435282e3068e25924edc24d13a30d9439e83bf06f527363908723162e041455949c1829a0a824dec31f06422a3452b8a68935b024c13e828104fe2d445428a8c904f07041c29339104d26569f88b6292df0b049fe8a1e92a30a840a682a106260d6c9e68b5f128b10c4431c3c508c10ffe255802f0036150423f435b85420c4c1ff835a90c310dc4ca43ff812a08a4049886103ce15142a580ff02a20ffc390872315590ffe1ff874710c628cc51b84f127ae025404888af0a0e15ec0d2486387fe1d1c049809110c627dc5568ab1023613c43ae890d121e1fcc3f488b7115e4bfc29885090b6e123c243847715922aec55b860925e22a0c13f93dd0632037c4a8486390c60d743a38095012206942bd894527b20dca4a2c747049a094c12b8a4f0122299c59b82e70d462cf2431c35d0e8e02443ae890f0fd2216c1b9824d04a6095c5318b1b05ce1a8c59148618452025404885f903491fc63f8886087ff0edc1d68a2686e30d741b8435b854215142a583130e8e0ffc4e089cd13a20edc390875d121a1fcc45b835b0b5217f497f9079023626f21adc2a10a960ffc4e6854513a213c4189872113820edc3a3875d121a1fcc45b814d26de2a844f289dd06b6121c3e389db13d21d4c36584310f850ffe15085450a960c4c1ff85fd043a08d411993bd12e61d1c4a2894112c225644ae83b7023613c43e7872112fe1d74545890d0d961fcc4b788b7092f121c29843ff854215142a5831307fe218c0a88497135a291a545c7510ee21ef2523c09301221804070857b13da258400d84ab005e11fc4ae8a1782361d1c04a80930e4213c428388ad0fe622dc2988b0f1ff6438c24690e4935b16a49ce8961135a25124f6c1f512b126b600d84ab005e11fc4d6895c892f0a84189854b0a8a054400d84ab005e11fc24b939d13da25042e68a2b142e2bcc3e78b4894572cbc3e78aee93db27b451785cd0f9e294a50bc5a9135b0edc27887210e8e0254048875d121a243c3f987e9116e22bc2968509091e12349b08f4502f23d5224bc747012a024c0f389ed13fa28044fc8a0f076e1c843e7875d143624343a887710fe61f043de88e308761ae436589f5141a09fc24b486385420f141ff854b003612ac017847f0a8a12cc25d809502a24fb42308431085e17744318a371456294c4f681610b6e449c899848f1e91218e015801b0542152c0888365078a1cf41bd824d08c210b4217843108c60c640a885450626024c04888630af603844ae83b70e8e1c843ae890f122a1fa43f688af1082141c14d84f104fe2a2a431c4bb09664fba1ffc2a10a960c4c25d84ab0056006c2d2815102220ffc5918b2b0faa2bbc5cf895c87ff0c4c1508153148e0edc0a885450e8e1c844d683ff0faa161c5278af287ff0ffc39083b70e8e2d1458584f10f9e1d7454c890d121e4bdc9c687f30fd2285c43188b7115e046c0fa841b0a12) (ReplayFast.packedGroup 6 0x10e418640df87a6293c06f82a1095602540498091005e006c23f83130bfe17e42cc81e70fd2238c3f786f709de250237bc0df0626166404a85ff012617e40f380910542293c3f488e30fde0f4c2bd86f68fdf24f44f689408def025404981e70dee27f423b866b14111bde04880930fd21bdc23b895c8fd30d3407246f78dee19ac58d46f78cde1bdc00d84ab005e11fc015810b142e15143358b128def025404981e7003612ac017847f164e278450986f709de11dc3358b6e8def07cc0fa897713622c1c03d8b9e89df1fcc8c2431387a60a84527866f01be0c4c27786f7108625da277d3bf14c50c4e1508a4f07a6037c18983b9076613bc47187e889df13bc3f4c99b10862562277c23512c10c4e1e980df0056006c1898545116e037c189854507a61bdc4c1831307a6293c06f82a103e217f44c38aef0e421d543a3866b15f611dc3ae890f122e1fa43f788af102e04d4284811509de14ea4c3c0df0bfa0c4c1e9801b095600bc23f8a4f05421f3c4c68a2b130e243c3f488af11ba265c4cf866b16ed267e390866f097a12cc04984770cca2e1c302861f0d1e289c37789d30dc9265e3e783990e421d5429d84ef0cd62ddc23b8508931b17f43aa87710f822a2c1cc853b0e0a50224c1c0df062615143aa83d30542293c4cf872112c2266c3e789b90ee217143e08a8b07321b2c4d5853b131a1c14487879f0cd61fa434789a711ba11dc302861e92c300ac00d88b7a7c2042a189c3d30542293c3378557062607c442188b712c2294c471c34b08c522de18981f127fd210e1a6937086270f4c1508a4f0cde155c06f809501220c4c11481a48fe7025404990770376438a189c2a107a6293c337855701be0c4c1a5852d846a118a189c3d30542293c33785570e8e037c1898af315de1c843328aff0eba121c48b87ef117a13c404a8093147614b44fc85a9043a079a189c02f07a60a84527866f0aae1d1c00d84ab08fe037c04a809301221f3c4c6890d121e1fcc3f488b711c622bc4c18313165e2d244f48a1b0e4213c410e81e70b52142428381510a5a26d424781811e750c4e017802b097613fc3a380930ee20c4c97e866513ea28044218a0d0f3e121c14187390ca61814504498d8e8e261c3b8875d0e361c7c390879f0d422c6a4c3c74727ce2cba4c1c747116e25845978b491476121c3328b8692c300bc01584bb09fe006c3b886651086125c3cf48438ee21d4400d802f097a00b401586a10c221b9c9b283910e32125e39e811087a70a84527866f01be1cec2a585950a7a210c0f8866b12c208dc110822d092e266c4c389a71362260c3e783b308361c7c3a389b90eba1dc4430890d0f3e265c3f986a502c221bc1e9898c892f210c06f82a1149e19bc2a5853d03e219ac4de89610442268c049809101c601cc11b85fd092e2d045838b6f0e9a0ec409c880f0fe622dc471866516fe121c302864f0a661ae43d68a8b1735125e0f883b90272203c40b87f30fde22dc48b87470cca1d7437a871f16ce125c59b496192ee258449c896b0e8e0ee408c871f0eba276e48b87ef102e04d24dec0df0542293c39d8595108617f4337834b069a294c3b889bd1515210e06f85950c02037c2ca873b10860a8452780df0a7a12cc33784bb0bba4e9c4ed834b069a294e4ac89770f9e25fa4edc093012203944bb897f0f9e276c4ac4a2786960d0415782bb14a6289c52f87cf14ed293e06f82a1149e2c0c54185490e76165453f4a838542037c5278b0309560254049802f0056006c5918a830af617fc2fc859903ce277450781f50216153c2a28b8b08fe285c59e4a8395060a8406f84bd095600ac00d93ff0452043c3d48365077a1cf41bd826904da1ac2541c2a101be293c581802b0036042c088854f0e7a29fe5c587cf10862e4a533c88108a5298e015801b029a042a527c02b00364f845318a67149e29a611a810a949f1ea41e184bd095600ac00d84610722044439e8a4e94cf17fc231834912e5298e2a585950e764f8425e84ab0056006c3d187a90e220424527c3c3149e0dec13486b094a7289c53f4a4f8e720f0c1b2826d06f5291e31487189477046c2788530946f4f3c1b84a338ea217143e083990a7528be9d98370944f2ccc9af4a1f82ae01fa502c35d12dd209e1af842102c2209a4b7c72312dd209e3a383b9022e209a4fbc15704792796286871893b710bc23249d3850a0c324b7c747075a4f424a8c02b0036216e0a68108865705442ac431388761b4c142831681bf0a84189866f01be1cf4195877113b61e8c1adc51b0ab50cae18980df05420d941de873d06f609a404a935506b60d2c231845f029a10bc19581070ab51fb638787a2865712cc25d85d9012a4e643f6832b13a61f34534939714091fb657187cd15a90cae04a8a7716b6284c4f083f310b50c4e15080df06ca0ef439e87ed06f5037e04a9355054212f425d84b30956024c017802d0056006c18980df0cde19b423f832b0fda2d5455e8adf16462dac4a8847712de29cc1f6825b23790cae398874f0cce19bc3b887a1065613fc29a87c11516270621d86de92df024419e87ed05bd037e15080df13ee0f0c016801b17162704218845f067a25bc4f2827893ef2d545c587d9160525be06f809526aa25bc4f2c2a1097a12cc5aa8b8b0fb2270458187510ee20f0c21887bf08be)))) (q (q (ReplayFast.packedGroup 6 0x1ef63a887bc987f0ecc61f43e386ce0f8a3e2c7510f891efe3a887be82df02540b744ff88e213fa058c091016102ce04880b281570244055447f88de11fa3e1c7510f854bbe3a992ee8cb71d4c32d52e98e5a4ba2308c4730c2111f6237847c890b11bc242448388de120a240c46f0901092e1b4824a818f024c06340c38126030a057c091015d02b604880ac8a771d5429d40c589d203124fac46f13e94cee048933a9b971d1c6e552f388de4bca467c8fd119d4f461d1814b06ea04229e7c2af04e94f362ff934ca5ef15ac97b534d89824d3255dc09315754f2e25184af0b3d4f2617f83a291ff234447f53c58c5618ec38c53bf89824ef6237851709094ed63d686c2a76313a418386dea73305249cc53ab88b64e729b8c0dd26e14e9e02a8274a73b01a49ce53a588b20c141ab539f852a192c33a539781ae4e5a9cec06b07454e669cc810a9533024406d84c915314e6e27285670bf617529ccc02500f94e5e04884c90342011c056534b898202449a5538d85a6467a9b8c157010f0aec042c0850032021a9b7c7390f414db623784c10a2e016423f536b8f2a163213dc2b3074509ce13d801f04e50316049806f061203129b0c45d07760f14084535f877a042227cc4f90af14ce6024810ea66b075c1d152f78ad21c62597cb2f09b2136c96950e5857a0e8a5bfd0e5030a2dfa872cffd02fe4392436c385110e21b240ec91d103949f693e81830312439293ed18b02f644ea8e1c5210e31230e9e288c2a1c319ec33c86090cb53fde39887a0910b11bc260804d11093f8e8708ff71fc605f481950e1a1c205e40c3911aa1c345ec0c090e0a28b0b3480a47f9923a1fe2764cec71d920e8a899c471097d4476280855aa22711bc02c8480a22349dc3c6927c955b025455650e795f22c443e68b08a0f341e482d81831fd941e60bf818b22892aee0e38abaa0d71dec1ee4fff8f2a1a627fdd32b064d3fd61728d789fd7019c024807c87c30d9c21a83e09fbb3f740c2817b03123faa7eecff50316060c7ee4ff59ffe05fc8734f499442298418f8a589e8f02944ad4f3b8be216326f8c831040d2e7e2248326973718fc13b4b93829a08ea42bc87d10ad2e3e1ba8270935b17e44d64907920e1bf2554caa919592e2e027819701e604425c3c02704e920a646c882896ff05ec7f44b6785d6069c5714b6397f2358c0528caa96bf2bbc45148ef91de247445148b9922622e25adc285061d0f7e1b383de96ab019c0659330934f159c4d34b5180ce011c0658080969322a4419c87d10652d16346868b0e312d063c892b895c7024c5714b3d8892082a59bc019004e0b9413a4b3388de01342404b2f96564acc26f92ae9657135426992c0915f4ec44574b278f761762591c77707bd2c6e25f8b1788e61c62589c5e30b192c3e1b68264961714940854b0786ea043a581c7a917b92bfe280858e90f323f443c4af785960b24825480190fa2002418c8fd10612bce2f9922e95df24744614aeb8ace1762571c0c701922b7e03380e895ab17ec26481a10ace17642cf85a30f6e1cec3d04acd8122019c06580c2959306242c64ac188de1314029863f09012af604a8abb81e64d62559c09300ce03440614ab180762a12556c0f30ae605ba554cd67014a2ff2550c4c90126033454cc1a101592a5601d809a951b21544534a85893a284a541c7550ea2177253fc4a7094629de3aa87510ba51d863b08718903f23f440f4a5f809a020a529c30d0dc9284e509809a949f147c0854a278f2a289a515c14d0a3e03cc02b810a944f0b540c58699260a027250dc8f5118d285e1b58369006d284e9828698941b1e1434c485591a22152500c02b003a132c05949fd93f20aac1d149f9857a053c04149f580ae130444249ed839a07441d149e985024b8247ac8d111e9278626280b28bb7016424145d78bb612bc2eb49d3896212e42ea49bd8da21b1c25f47c18ea210dc9d243dd8ea21f021bdc7770f41099e1b3837b07ba015413380f3006d26e6026848292f70d9c4bd49b19fea06048b949ab871a0e240f749a78bf6168a4c1c6590525227e44f84a092ff200443e88a892f710d41ee4977878e2576218845e8feb242c3fa4959900a24e648e88ee8fd34eac1b8411da40e04740f887e901be25ea3f4c091012603921ffc66f0ab107ee28d81a4823b1fa40f88091012603944b28959023a24e40fd897f12ed04764c189590fd2024c04881f101ca25943c284bb095604742a083ff0b3a25742c086f724ca494c2498f8a823b12ec259811d0862174a4c1c1f1012a024c0f3898312ed25663f48093012207c4072896512b21f5c90347e983e2024404987e9130e07c423149a38a8a17724cfc2532339266e21883c708c9265e0c3911087af0d7c0b083d6931b0d7c1eb498781ca25624bfc095012621ba3f4c1f10122024c90387cb0fd24bdc072897e8fd31fa44bb4925924e24923f4d2070faa069c0f880910126039454a87e892ef07c4048809312ed260e04a80931306444c0d590ac9307025404981ad036a41aa4bbc0e5128125862b281bb02c9238e1178462916f08ac2314817902e026a444c91d1111221628b847e90df10bc232838d03c9210e40d87f6902f200443e888c8fe7146c08547ef910a221c49147e9928207e449c46f78036008c277c15100fd0f4e493886e8627) (q (ReplayFast.packedGroup 6 0x1c62971c0cf25c553c6a1294a129df203446454ed83564d5aa75c053098a5242306c28b0c1a092aa74c61d29c5539e2fc859ca9cb0e8c0a78feaa9c719fc34b50e5855643920adc15b028e0e8a58dc79b28d22c6aa70c4df10d14f2606193c92661537e23b8afca9bb0c2418583a2a9b707840f183a2a79310e49e454258bca5092a6cc19929af03cc0b954d5897e05cc3bf83dea9a711fc240862b284d5346075801302220db413154cf87461d9433d54cd8c7e176aa65c1ad0aca0592583c153160d5326036806f074519162618644a66b076c99a548b81e64f6c0b981db2915531e46e88b0a98b130ca0e54c38e6e1d949c454b980fe52e404154c1947605d2a5fc057297b130ca0d54bb8ac206ac40f8164a9730aec07254b7829e4e72a5ac02704ed52ce9d1883b053d52c65a2931ca95f1b8432e86e4a95b054c0a083a2a95721b445f54a9834e02daa53d4a1041252964188808964f0544593537f80924dfaa51c199164d528627081b5016d527e079949d8092526628d9498a9370124a4cc1510215525e29a84fea92b019426e81ab02f2524e05b930b0131524628b847ea91f131c293c79d0a4e1692a46c685263b025498e548b910e1692a44c5a502e6521e21a8886a8bb517438c46458c8a50baa42c5e30b11520e02380d70159520626582dd00a202caa3fc4cb01b60b6c058547d858a026aa3dc5290a02155aa3cc1730442168c0e48886a8ef51ac98754138096504aa3ac4e1037602eaa39c1090e86042aa38c1d309ce2acaa37c0d109d203144f68ab2a8db0ef49c4546b900a1fe404d54698d12519e3438718a8cb042408587432711518e0e5816e961f140423b8b0f0219518697b87190d1212faa2dc09309d21b9c342863928b5517e23784c3097d293e02b8a4e8227130c089544989c25122a2ec0f509fd444e018827482271914889410d82260074086545ba5c25152a26c4c70c8618c4a2654598aea1c62a2bc0d5165e0c1c06281d1039a27b4973845b06ad515626386ad22671e743cd92f722661c62a29c1c727f9514602a82750062042aa27c4c70c6a18a4a26d2f70b46167c3cd89e4a89710cc443542f8d0a0b64a175449837602da9dfc0590c8a4efaa23c4e915995116985930ea8871fe404f544181a2019c50f533385b24ccaa1fc8050ff20272a1ec63725e550ee00c8480a8731fdc04f5437a662084c06447c5886e1df43e24a478c6a291aa1ac4a309621ac2a19c8e710cd50c6061806d074550be37486b0a85b035c05753ff89c64ffaa15c6850dce1ac2a14c4e70bb15066a0c86890d0e509e287851d0e314cce02586e901ba0ab41a993a506b20c049849332a84b157c2c5530982aa4c22446c88d2847200404c54218c7209d2a0fc6ed0c721ac2a0ec04d2837147c23f541989861bb431b86b0a82f013c088541580a20b5c0555413856a01f2091c123024e00daa08c803016d207e40f8809016d503e3c6869ca81b009403f540b8e26192298ec4e5263950263c68698a80f042c3a0826f077e4e2256ac4e515a950160ab8084a803131402980aca7ff017498f52e184924b829fec19127b54fee2fe85d4a7f31b942eb93f38c964fc6294848aa7df0c0c1ef53ed8ac2059a9f5c6590dbd4fa634c93e7893e1632323c191164d18ce31986470e314f8e32b93828287050c49953d180aa4f429f0c81b0ac2059400a8868a7b703cc0b753ab88b24eaa9ecc03b01314ef6260805727794f5e9738356a6af017405b5333a75601f297fc2cd15294b8e18380c6829704f40a583a2a5c318b48a2c6570c212cbe06a830709d2031a595c05d01711fbe3f78796964f03cc0854b238136000405c4abb856a020a51dc77d086e0f7a4fec2f1261d27e60dd890913d3003405b49618cfe0bc436149358bf6159c27285d892670a9c15b83a2924f01244fe4921812a4d5a48ec2cb2289209e0f98826923701244fc491389ca2c9a485c74d147524260478960920f1d2c4f4490381224cca47ec74b25c1194e3a586528cab1d2c32a464f8e96193a328c74b0ca111e6234847887b30d7c1ec452f8e9a14ba47cc74d25fd1d6e3a3875a8ebb1d1c3ae45318e9a14c23d9c7490f651ed63a487b4891711ac2454167811e059a0b2c08f02c902ee04680ba86df0d741b7437386ba0dca05bc08d016d237e20b92e28133022c04c409d8116027204fc08b013d23660c88aba910f0d9c591487d965e13445954845910e2112415c8871055206644388188dfb244c37e486592262192410c87d1041203643e880c894324742504017923a005a41ac91d106922f646c88bc91672364459482391b2208a46ec90311bd224e481889291a3248448348cb92422372438c92110e1211e4938846904b249c41248ab91a224d243dc8d110f513d647e84f4913b23f4499489192162242434c91b10d11f9648d87e49137246c47c48999236232a37ec9090df913d645584f48943226c250486b913a1282434c89909410e16435838490cf21a41c2486590ce0e123f3c8650709005e3f380168fcb1f9400b5367832602b4253816ea61f1374046930e937311bc4dc49e1812227829b2c75126c9176e23785da828b05149b353498ea24d229acc09526b134b61db8d2c82e302540b8416d812a05b20b9c09502e505d604a81748183024c06052f581264bd2064c0930191) (ReplayFast.packedGroup 6 0x4e22b30c3fd15b259845b940ed90ca03b43f25671855a09d2b37c5990f5159b63b6898cacd710ec3e156698f96599e3b487b2accb10cc370566389ae5046a0893d8acc302549aa563189c658c2b2fd53528e9589645384ec90871584b128843013959762d286130a0211e2585c01b00562c2a9c7c075271d596e4bf809cacb301840318864aa0b10bc2304847a62604e20dcc3af04fe0a6c41d884727460be40dc80612a0921e643c87fc9097219442582f8acaf12f42558091077a09a416f82e727120d043a0873d0d592496492883aacab25a44b28036a6cf071c0c99367015a009425180c282cb00140b256538a8e2672277c04909dd5946194932b0139234e46985ba87930f241d1549980925484a4c564f8176213c193564d88961e443f0564b830e0272b24c5df0bb149e619283af064d40fe93c82c9207d591e1618b9eac8b0b240c5809ca8fb0104a3e564385320b141945641832e4d0ab1fd3ff05e258f2ae9c4e12ba558f64278324ac7717bc2765639896e1b92b18d631017158de06e940496bf2d7c2c6563580c206bc05b563382a20212ac5c3072b152e1e00c8b86ac63202c47f86c291a7234c40680b6ac5f0744973562d93da0302b15c4c90336576ab14c0f7038a05bab13c0f1027e043ab12c18102c9588e993809c8c87190c3188718ac4303241109330ac3f1784b0ec4d309d9586e26a84d32545555e2539556ac330eb41b9561786be108443656158502584e3028652ac231354276560f92561ecab06c63909960b74a15560b8ac205f40b25609808e57e2b03c1890bca157c9b5560591de1a5aacdcb5529fe566ab01c7850d295806166809aabff12741698696950b0b3454255fd8c721abaa11c58d28462322afdc0fb09fd568600d847e8deb210c04c450bab420272282c50b0dea141209dc11b11f104ce09d8381026557e6262847eaaa7066caa955f792321d72afac17f13f157ce0298484abe354d427655ef82a2156aaf6c29b2bd74f943ae55e9869e118a283c4f10a0d579eaad8372abcb05e4ac655e38692118aaf0c3490cf5577e231834f0cf557763ae88cb121d576e02380acabb30064a5a55d78686118aaeac03104ed0f3e23183ceaba706ec9ab55d1859e027aae7c4c108f92eb65d58477175930066008477181157362ca9350ab97173421e87c29abf1d1c1dc811710c9356631980590909354616a8d5083d70d941b581ea9aaf0b249bc92029aa30b3c8d54d4f9a9e359c6ab83e51abd353e6a78d5907e235426a7c3eb07fa353a4b7c35d07de25baae4c0430135571e26b80b8a82f0d941b5941693f3206c40184e113f156ce31492f6a88751d4ad98805000a510a092c125006d235649288d4ab8b135c05d55c3859a570616382cb200d1d6e391875aab7f12e425795bd8ea61d4436d55bb82fe0272adcc055021156de0388a16ab6b31c463083f118c556cea3a9307a60e2422ad8d39d010556be00e8019025956b633f84d510d1504602e94110fed56ae34b8613090556a61668698ab4f069c2ea55a593d20592ad1c04701ae01faad0d3270b15169e2af84d3094116862d084a70b4d567e0bc82cd0139563e3fc88032b1e02621f0c77707c156760219546ab3701fc040828502b553ce02394f2ab331eb42de5597803a02b2acac19526b1564e41088c8ab2325fc276558f800202daac6c0430131562e2749330a9e7132ca79558989d22d52ac3c373275a04daac2c2810539560e33482748d6f1c7c3ac46af8d5e12a435b558180ea4f72abfc57302e10a2601b8a1705120e8a3b9c7730eea12faabec46f098212faabdc4c90342167aabcc7710f3d55de391875caaeb08bc23055738e4e0ec41fe8370aae310ec369936488af1f2c20e8456aadf1b2c3e1556d822e04d21f0c16907c155ae34286b2aad31dc41ee4b138abe2c4aa8cc08d03761594a8c80b6aacf159c27284beaacb0104169809aaac70b5c05955618f0a1672aafc67d0f0a1acaaaec59f0b4e15743c2886911da1a62481c0511205274e4e985d3087a1efaaadca7b10b953d6a7a93daaab303540e9823ea8af1baca2b552d8ace54b2aabc4b90d6155560ca95538ada167a976c2eb261d20f614d92ed119620f2aa8c4b90b3d553e02781a3016555362b9954b832e4f6aaa4c03b2a8f061c04c55458ada05caaa1c19103964f6aaa0c74f0ce5519e35b86b10ee6519aa9fc6372779518e2b99462aa7b0abc16c8358aa7718dca15553989ce074c06155378c7e1212a9ac80d115154ce06d9346aa6306ac05b552f92fe0262a96c4e70ba954ae01d86972a534c1404d55278ac21282597c1d3165d50a60e99428909f200c427552589c206d405d55239006540aa90c0250105547e2b981ecaa3b0364a0a551b8d0a1b82a8cc80d113d2ab60ee8aacaa2f12bc05f93daa80f014ca0355018e825402a8ac3df0efe12faa89c12f021d544628f810eaa1f0784061550d8ae215bc317550b809e1314a0d486b91ea21aaa84c571097d541e022861d08f1540e0329502aa0b138c05b550389ba02da4d6c567034626b2a03c0f31716501c4f0550184de4e22a7fcacd08722d52a7ec2f1017553ee0b9948702dd53e615a8276a63f138c98f54f78f1a17c42c8475b875a1d6a21bc77d086e1efaa7ac43502e553ce06c94a785b602ba320c1b50bca529a317c62f0c82))) (q (ReplayFast.packedGroup 6 0x4fe024813f01e2042a158c2b105460e8a206c44b0f1e1032b8cc6ef0cf556e61ba95b8ae2f0ad4b8ac06726fd2e7e1658b9eae2704fc078812cae2306b4b87443388660c3a5c7c04b05622e3ab87c17b16793ffe1658ffead63139c0ee96b102e95c36701848f1dc15bf630e896caddb5bb4b7e9708ae1723d4a0754d1903a20d4a6894ca95f720e43fa8afaae134894b83c48f1ef15c1628d8b6eadfb5bc4b7e57038616078c97a570189ce5c04571830b0612056ab80c2b500ce078c05e935b02b55bfe22885eb04155bf6b76901aadf7023c2b0963b2b5a228213dc2a504f55be624696f789263ddab24c67f114623ecb0896490d855bd607b8174ac931eacb2456ed891a124cb768f76ade715b42d256edadda5bc606596ef80ce13bab76c48d20314d6e32c935aadd721c43f356e981e6065c08556e783365b962b68170ad7b023cb5e56e38ae6275ab70c61d058e1a5aacdc0670196011cacd56df832e2182b02d6052c395b760c2820aa9b315b4a6c56db8be25b66226820aadaf024c033804b142d0d5618180c7085e0d52889c01d22255b560c2818b23155b4e16791a4ada3275c0d256cfa64e027aa87c06d2a1d5b362b081810b195b2e0ee96c9a5ea00940ba56c7894e12e435953c980de4f22941c303018d451e941817f0316451a941d11f03024a0ab17c2d90dda18e4157954104e60d94b1756c58bc217b47e1562f81aa50d4b1782ff060650c422d82b906b158be06a9331018e0d4c036962e9fd705247f54f5d9eba17b47ab56c3892612347a956c18b9a17442aa56bf80da078429c80f1028204b28ccc5e10bda4662a30c4c728c150960c39424983b128c60e56bd8aca21a2b5dc6ed2bf95ae62b0855f2279059e2b281ad02cd5ade2f785f324814b762f792dcad6b0dac1b38172a5bb17a42f992dcad67139c0ee80c3065e032243cc5010a15102e04f887908155ac601280c2ad5f0ac403e54598aee516250fc06701a2287ab56c1dd157958762f4961cad57228cb0f56a98eee1cf49aa8abd0f455a9eac88098ad4b139c0e980c6ad47008401a8270ad43139c064569f8856221ab4ec741271150c64f69430ad371d5409483a2aa831d4caa053b589be4ed2b4cc13f1fd55a5eace897f92fe58ea0a1c0dd0285561e1d59586aa331384a8c54bb82fa52ea9f0c08f27c12c8e26b8b2290870604421556d875655b2a03d40725c1289e0458a26a85f0b64a1755bb8e3e1d72abac2d52b754de61669378a71b0b549c6553d8dda54f2a0fc3bb2ae913d616c941e88db11b427a46e3885e1b8ab13c0492c4d59de1d69676a6cf03349b35669883a59a2b0cc7232c31506e02b941aaaef0eb4abb54978ade525a971c4e925c526b626489acabf3139c0f1843b0191553e264954eabe7014cafc52e1898a57ca60fc68b25c1307625886b297ff30745ff87d5183d50be26382bb0dda012c31c942f04ea091cb4ac24929313a4e749848d1d315a4e2168862a93f0664a4f56918ada06542d1568f88a20c9ab46c42d06295a2e15a8084ad1319fc36046bb8d7616f2b43c8990b795a1615a937ead07178cacc568183220724430842b04792c9e0248b26ace301240a486469383270436d5661809659c2b2bc5fb0b3d554e2f684ecaa871e1434e49e180a6278255ec199157953a616394e8a9cf159ca734143aa8601fc0a18080aa8701ac03493091266021250fc049143d4fc632593f10ba95386178932ea933196c33a548982b6020a9f7c15129314f3e1669319ac7625fcb25510983a24392882c04d26313f8e16f942a9fbb24444394eb382de12bc0614eaf81fa00da5bbc05d2941247e2af858c8f2f241448f879696e712fc58bc471162d2dbe26481a301e615b4a44954a96d70b7435a4b4d819e562a556c19715592bee03b800f04c12b66235855f09b221a255bc577018e4fbc4304a918c2611f2536c5732a85295e2b68195279928fe31b847c94131324aa948d3836a13842f2855f11a5275e079817492d7138405b49518abe5382371c21b10c51b7637184b10db924de26580b290c303cc0b644558a72175219fc72d06e1093e04a809103733f747f1408981120a8406f8b730372093c5bb41b98112037c150886115b206e41e18431067e11944b58b73097612ac04a822b043e08dc4eb8a09169a168c0b0858522090cfe04482a103720d244b541b98112037c5b982a115f61f540dc424f8f8e06e65b5866f16dd03b63ff809a81134f3c5368937012a024404480931d5e3acc81290a3221225ac0dc91af0082595c55b8951013e1fdc52b8319067e0d0c1978a3f15f62a441d4824f2cc209fc20c845511065964076565794ae06e44b593cf14da0cfc1a394c30cf506e64b580952212024c8518091204a3acc75793cf14da093452b8319242a5a04b2b8a3f2b760cbc3fb8a9110060d0c57d841903715a06016801b156e09dcb30833d15f5254604a9109012240940bb817912a245b252bc09321460244812920712d6025488493cf14da12ec259921502fe275c45b8afb2cc2112455b916d2cae08b41098a3f14120c7c0dd8b6b1522491452b85d8a79f024481293cf240e0b2490a53cf8582006c0169681279e46bab40c091204a0b3c90a566187ca5982b3fc075053d59f6219830cacf709fc14d56798e520dc2b3bc72306dd59d61dd96738e7a) (q (ReplayFast.packedGroup 6 0x24849ed57af8f221642bd6c0f32f57064408457a98356582abd3c6392f4b2e1cb4257a39ef617b47c157a18dda50d2accc4e30aca06ecacc579f836a540abc7c8032f1d5e7602494b7810252dc042569386a65a4c1ac579b83be244abccc4310dc15e5e02d9684af2b5dd48ae578ba986043a180c3012f151bf61b586fcaf271d4c3a78678af230d941b4827081a7034cb77578f957a5e360d39502af170c141d154cf80da10bca675789830a061c7ca4797a5ce0d4a279c4f30f2d5e1e169914ca99f5504bc35487a5ce533a996cabd29b2521c996578784ee5dae1b2976aa6b701bc9ad578588620f1c23057839f06124c91c5781831605fc89d577f8af212fa9e8c19127a15df63c7972caef73ed424792aeabdb123c701543181aa5a9418185fd03a65d6ca9c806f09ce50c2aacc3b72bd950c60a5943108b65562533d3a914cd54a6a94869caef3138443457778f1a5cb2bbad7792eee5dd2bbcc48f244a5dde249848d26e23ddabbad3711ef15c86b9087feaee7009c00f807eaee317b43c6961111de5d2aac9d5930b1d5dbe387879eaeab4dc47af574b8cfe1a52b9bc78f0d395c6e3a886dcae13157c2c45701893e1622b7fc14d033e146cba58b06a7a303cc9e85399833e4e62b79c2d51ee554a60219528addb51640ba56e5a6e23caab5ec63d0e7a09ca304c67b0cf2182432456898c3a1a6ab34c1530a42156a4f2c51913c958b60c38f3aabff05e40d696fe9e771e3479d5513a82606b4a8955af8e921d2c35f548b833215b4a45532d83325bca740c64b0ced39fe27f8b44923f179448f4e7b85d64cba0aac06701a20554a374af38ae65b2a077caf301de47f2587c1952dc92c1e2ff851b0b412b8e0a685ff033e168411e96750219249e078853a924b053428d97548deb015458340ef95e603bcb84464d89b25af2077ca1f01dd136e0bc86f5282503be0778af322c503be99684db01de0544b76806715e62aecad782cd008658043ff88f5124a16a443e80432c021fdc04584690c3a479c8ea867f15b25af48f08abd21e103be26d96ed15e64cb407780432c021ff441881a7025e48e42f58451041903be0338abb09b65bb4021932d2c021fec44587ff10720b3457980ef08f21404493864d02ee05e4878937f052a2c3a493c06703b6075c74f804926fe03cc49386fd86ca043a326d6010ffa20c40d396ff00ce1fdc40d82cd26fe0a5432693030026504c881464d80ce2aec8f440ef808658043fb881b0ffe2154166806708d2187430c86151cfa475473d8e811cfe13649bf891b052a0aac99a90f102f2504c0b396bd01de1a0c37e8325065221cc20f844907a9136eb768af3265a19340a884da924b538c91b44db808658043ff885511ea0b340338073012e2aecad7892509ce2b8c175968f09b653a496c44dba3ce136c8ea55af80ce010cb0087ff10aa0b3497a82eb2d1e48e2326c1510c994ce630e91a4924b4b4ca7491e28c9b5bb4021932d2c020b34579923300ce2aec3fd888b0ffe20e40f081e32e2a0a54326861d2a0e0994280836d1d3e43941b593388c9b39f474090e489b7010cb0087ff11fe215447a82cd0cfe136ca7486c32b5249e419386c1064a59a432689250539532e2b68174a82705e4a65532d95e648d28edc5392b5d16ae33f808b01361ffc3fb87f911fe56b445185aaa2a7026477bc7f911465872579c48d15e647ea733c7390c911ece14a937e8beb1ecc46a85f48b5716acb084af3adda123457996f7282603440ab8e6701093bc699696009ccf0a540ab80d100ce010c73382cd2c021ffc3fc88f510aa228c19282eb2662030426784e903a2073427685df057a5d3c77994e91cf1399e14a80d100ce476c7778ef1265e0aac15e82eb2c592d9e26a968895e72bccb7c45ab8b561afa579c48d22c22bccb7680432ede58043fc88a3091a58749144af3adda010cbb796010ff2228c3ff88f5091a2d9c30e95ff09da45842468af296cf5bb4021976f2c021fe445187fd10621ffc42a848d16ce5c5c8a991dd2e6e58421adc15106b52d9e16680972346139c0338abb025e3bdc5b38e671cca5c025b3c4512e362d9c193576f891a48aab80c067261a5c0455d576d858a476abb5c3bb07453bde0338abb261a3bd477b9700a61b012c98651ab858a46aa9b3d5bf15053ace7599366aed3137cb5e57678bf6159c489576589ce074c06457638a420de40874a1b94361a72bb0c19d01555d7e2a3823e9d67006400e80cd038e064c759575d833a0902badc7550ea2175abacc26902195d5e872930901095d560cf810a8ec30e8c13d87610ce55d4e3ca81830b195abe3b283a282ab012c0aa96aeaea310b422f574f85564394b4d974d8e9e1562ba5d6730219504e068806702ae504aba4c42d061d5d1e426885ca67f4cfc34d57458896464aba1c1a715795d0633f84db10d15cfe33f84db09415cf621887c2ae731444b9c573b8a6a1c621f1c77f07c55ce607a9496ae6f17cc8ef4a0daa9e5c9c1608a0cae6b17a4921573388a21eb43f0573185965cbe3ca972d8cfe1a62b95c2cb0f2a4fa60c493e8ae531edc3c157278992068c2d254d7832e535ab92c8e712295c8e2f9904eab734e844a65513841203aca89414f829e56e255dc04b1575566e274959aae4323d434e571f856a2d42b8ec0f7006d5c6e22885f30419) (ReplayFast.packedGroup 6 0x15cc7534ca99772394264fc16d1bde327c2498e56993f397472f87110e0e0d9c1b2940113c20d0c3d38e530f2a06246548c9f07ca32b2718d63b1cb9389e7088ea31c272284bf54e11978a2ee4b4b8e50978b2ee41b38e131c22536426b8e312d96540c7134bb989ae547c5dc8e371c6205f42b08e3511823cec71c4bb987220e540ae81e5012206ac26b87110e0e0da41b3836506d63b4c06c804712862eec5dc803700b602dc40188a12fd61e9c5e28ec6afd7135cb1d4ed38356135c0278ed31c0a17bc0be85611c6a20b446082090b1604bc28086fc9da75fac249950b1da55fae26b81ab26ae5b2e40188a12c752f161f88bc4aa3f3c3402796ca8e2f39847628e8b07260e441c383952fd61c5c70b951f1c7d5ad624688851c81547e0bc81ab2a3e5ad4160809d0fee200ca818e94ad6b3bcc7378041292a3a52a8fc1790356598c6fb4e359006206c4f44717afd63a2c7308ec50e2d38460d3836706d6384470981b502ea15cc71a4f0d87220e1c1ca83931c2d05b61c8839506ce0dac0b6951f2d69391616c8ef28e2f0d9c38b94d91ca11c5e38b8f0d1c8a52fc6fe8e1f1da65e440c396629c8b3c3472294bf1c3d3916a5f8ed32f2239147659523aa461fda722c1872c96026416080411de652fc73a4717a97e390438a87110e0e1c5c2468e44afd73a2cbf594f314455faea1e8e8eaf230d9c1b581a7035606d472b97eb1da956de029809108de56da785c36706d63974bf58f0aad97068c0f54b9b86d20d945cd4ef3855a5e42762ce611d163b14c16982f305612447768ef313ea3b9a779ce272a921ff446294bf1dde3d0c77983072d9658b477a56cb86ce15742b096cb1cb160c65119830b05f3a2c069982f306337f42488ecab05f034c511c493144560b6a8598279d1e3c362468e949def0d941b595109d8b3a2c1c883950b523b140f498271dee033c971933b1e1a5bcc7734ef79ca260ac1c98391070e0e5470b81791dee4f62c13c391072a16a40f480d3304e60b406984911bed60b62f483651c02389c72c818727b2124c3fb87fd1d96206c41880570a3e544ac13d2e31d2a5bcc7564ec59d16609c7628ea2afa70c1c27486850dd21b7a762d82b0922124c1b2836b1d96015c28f94bf171604447778e2702ee4f6476297d30ff960ae0698df6b05318042a9582786ce5362c10cdeb0922389ab4bc19b2d2d5f9e28d97e6b02b068ca0b56b18ae65ac246fc0672fc51fa61d383e50fd2237abf5c57302e95f9e02481510df95ab637387bead2f15b4b5a5603898e519c3ce86aea8c318d4a304f43af126084b0190190cfe034c7a1969713ea3ea45138f92ad2f3d0c26a98153051448698294e29e87135406991211f32010c7a196971f513d0e06984d52d5a3d0c0bc97eb0131448626a981509264a1cb56912102f25f9c9ec5603b0425e2480c867f01a6022cc138fab2c3a228c3fc982b13ea3ea40c396030b4d60ae06998271f56587445187f91f3256340c28f92b04f1354c0a9827305327d491358278926485ac12c38b072e1182005c00b002256b2c11c6010ab56086bc49045241a034c7d3803b030a02643ff88f52efa4ad22c8c1890b21607e16a869aaefb0b54bbe581592fe5522ae7c4c10a2e573ca73560380120262ae7d6032b9d5fde96a85e5259d5fae3fc88a32fbe3ec2bf3c7f911465f7c947578981a65bcc7a6849122c65bceb79950b2fd55bcec0a97eb13ea5f9cb7998170c6e5fdab79c0d32de65e24c0ec7ff11ea606ea7198038c26605abc4d78901395faec0a97eb01a6600aad9c6352b656056c0a950b30271244c094b1b81262c6ac0cc63f302f015c28f8482b02b12442479815297e4862c0ad01b302627d491a80570a3e120c30992312a921ffc47a974b2471604e2479218b02312bc2d2580f913a229258dc4e70ace17e453b8567098e146cb9c94e70f3a2c6ac06c0d31ef5602e246980989223dd2c03d4eb1ee96016a758fa0b00712347ba560b81f6582ac00c5d90a7a1772bffc1dd0191274e25885f90a6a274a445c88b0ff55ff607d9496aac34bdcab057fb8c7e19eab01c6132c055066a0c8a3eaff30074a4b57f781a63dfabfad4e30c264ef2bf9c3d102e928fe2618a3ea94f132ca5357f183ba5b8abf7c56102fa3ceabdfc78f2f7d5fb60698f74ae971e34ba557eb81a63de2bf4c3b7053516463ca8590afcf034c78a57e5809a5102bf1c46f009a285abf0c17f2ba1454e0bc9152aba30104ae857df8be613b2beed1a105a6405abedca5b04ae29babecc70f0f415f5e90482cf23415f5647794e2afa72314b03550f89ce543a70bce191c2e0e8abc8c04b2f215f4624f85bc9117222c23c57cf885e0d5abe6c11f28c95f2e2aa85690a751fb638287ecaf931d542aa56998bfe376aa72d69929c95f1e2f892c8a72b1c249ca57c5a2fa4832be1d591013535469c68d50af83145407a810aaf7f11342074d519aa24842b05c50d09fd27a60d589e92c155ef61679210ada75b4c906428985120a341d157bb9ee60b3c7af57b9830227e2b62c7310f45523e079819102e53efeb628fb90bce3efa8bed2150be6179c8be545d898e523c2d2879b28b9595e2b3819f2cad5ede021818b2d9e5ed63c88b12af67131ca6c8abd086a0f7c44386890d5939167218e450e315ec625c85a4a733012406e93989243))))) (q (q (q (ReplayFast.packedGroup 6 0x4f843fb954700020014a5d58338a161ffc28088f52b5560be9bc9210a82f228ca0b88a0a8c318a4a30582b819e03babf5c68d29a51e5e0ce941486ab562c03683070dd60d543cb57e3914615f4b08562591ea5892bd5c2dd0d612566a71895913f95e464e0830caedb114490a55a98cfe56a2a22c2f1288953f627194fcae571e343ca9214adfb0b34bb6540d803a50328d5c2cd23555ad6020809aad63442c92a81bb21495a86369843b0f7d598e00e8025010158f616282cd23d957deab1921e866b0cd45ad55cfa69e573cacfc7cf2b3d573e3e38dbcab3f1f546f4558f86660f0cba8488b8086222c04f556385a60b348d8488d8086223423c553ba43e409c1639008aa6f58f405c551f899652f2a7cc56d0332167aa12d425030e53c446480011002551aa65c0cb267552f60c994828aab14ec2aa54b5a6ba067c71c9675160d4b8630992e0a8ff03bc0714e5d9cba19f4ae75467ada255faa0bc81d100627a2a00c803263d4f9e0ee85d8a64706840564f0b8bde58ec4518aef12725caa77bc2cd2c961ffc3fe88f5118a502424f962c9ddf4c14b254eed80ce5a8276cc1ab2a053b4e04e87ff0ffa23d446293e70d353b2e08b96172bed3b1e1b8818d1046217a762c36f2ab60a72753c3ab06e53a3674682c9058a46f2746d24d059e46c273dc39b0722519a73cccd719a61f346614e65859e47da090c11f0242030a730c7c717f9397e34386109cbb11bc26095669cb34cc421c80c28b93012ca5a80828b8717242e184be9caf0674a414e53833a039a728c1810131393e028956292d701744b54e4b886238fe21587829c7b00e4bba8e8f1c7701641578b9a978b00e402b8bc49c73067c0a68df69c6b012471a4e37898a4d1a71ac36506d60524bd540a18c72028243cc879304d37ce0258df29bef146c0864c9f8926327c6fb4deb892637aa708c19d28fd382e16c82af0c7209ca050c36906ca4d0416e9481014209e2704c4cb019a4d1a702c299265d380634284c72acd37ce1b483650c7253e26f6c0d709964d1a64fd37100712fb606980ee97d72fc45f583f118192f160a48ef6941f02740bb932290f3015ca5e8ea88e2b130ca9d445d853239ea01cc45d0072283c38a831901de3b6446f8e0b09223bba01cc7150632117450780ef178a1c5470882cd0632117450780ef06ca0dac43c88a30ff2027454a809b02ee37f401c851f022121e65f68715063203a464f8e11059a283c1b398311bda399473c961d1dda5ac49b6863f1cb23b9c2ed81790bde158443c4ded993e134424884ed1bea37cc2f7936d1c09327e38a8e11141e024ca3e87ff0ff223d44518c9f306237b4268849109da37cc2f7961d1c0a38242b395cf09ce19f4abe4ded8e2a327c1268e1128fa1ffc42a82cd1cca380419484511de9327e38a831908ba283c0778bc59d1e237e04988de941f2fb41c98391070e0e5470b845d0e2a2f1471e8e4b059a283c45187f9013a567c0bb816d1c75283e5e28e3d1c8612445078dec978b135c7308bc50fee200c64f80651d292f1638a8e6108ba3aa4166809b2b3e00045e28e509c63228c45087f910062c8a713cead05e238fa56fc4e915be4bd2708cbed1e192fa65a4820a95bf2b7c0634987898618dc356445d8e2a3984746844917da0c644c382df07220e1c22e836906ca38c40258e2701ca38445f44e318e2a3984746844917da0c644c38391070e11740748be90d4a2fe2713c7151cc211241b4836706ca012cb6b8aab159e0fc45868e118d5253e24c3c71517da3984708831907220e1c22e836906d63a342248987179e298407480e500ce012401b4e1197da1c5478682c91d19261e04989869a9f2afc654c3e515c12fb65f69826993f0d9c1b594a1016e38dc7084c5f993e37da5dbcc5f014a2eda64fc4911d292fb6746943d0e2a398418c8391070e117402984c50e221c1c2248bed266e50045f482e10f4e166ca9b4bed8e2a50f418c8391070e117475482cb17da02946544bed8e221c1c1b383651a9e327c3d34be986ce0d945f48bed07e22ff2708c0b703563942700ce01053239e2427c84f173d32a628f9416993f1494c0a4717893e163a38ace8b1d8a398438b8714941f1344b1d96b51c912506048846f00a6285a38ace3f09ae1c5464f81ab02f2598c4a08a0f1952563404c8dfd000200144fa94bb1c09283e1608ef3141e39ba6f7d30b2b19283e1698ea893e3228cac788a092831c5464f8179013a32a426b81ab0fee200c05b805b07220e540ae81e500920da41b589f112820d1c5078a11006d25064a18941142d27c64f989f1142d32a664f81ab0e2a05e43fb88032a06598c7004c9f8e2a3a540328ca9193e12445e28dee993f32a474a80650e2a135c64f87f71006384405b4c9f993e02740bb816c9c231c5474a848d19520194bc88bc5193e1fe444288a309ae38c25e2c4d702da05dc04e87f70ff2200c4518bc5016d32a674a871509223aa416082d31bee3bcc7374bc5a942069c5e2963b1e15327e72f95651c9e3bcc1608e53030a02725e2c36706d6532a5dcc18712fe026238ac7150e0e2ee45e280911c4e327c06c80471c2232a402d80652fc6285c7778e790c925bf47654ca989ae200c05b81a7294232a47284e1185ae3bca654c36706d638d264fcbb9178a384464f8197195138de0d38e3582ea) (q (ReplayFast.packedGroup 6 0x8d44158cd31966332c66a84770a0a292c48787590f8e218c2188cd6925f321c65083f5196920ae2d0867b05160cf421784310bf21514415892f126610241fb8d5c926735e41f98db4925f1abc908920f242a24bc68f85b71b9924be3e38d770d26377a415c6af1bd237846bd869308124842318cb7f2419097e07e87410e6e578412f428ba5ce19ea12fc0fd0e820414081848301fe1cdc39e86ff196e0d9433d833d25ce1abc0558ca3175a324209dc9332f3903f60a683bf271231e431880fd04be151c2a7813a84bf0abc33d867904de3abc1a9413b996e0efc9c4810501fe4f2c2d09415055e27d4a6c86e310c61e84218856b2d26174c1378baf027607dcbe28b7f0bce17a48b641f7981e30142db8bbe827704ec6008c8b207904ee5e181f722cd03f61df9389055e041407f8c7902a218c44fa8cb729b203f41b28343066e553c0708c8904be151c09d425f820a03fc12f93cb2f260efc9c483650cf619e431692f70b3e1294145985b0dc2438209dc25f2796168415785510dc6218c3d080c92a5a10542188767170e1b8432f813b105624bc4dac1f7136a5f145bf817f2d86438a497cd8b1ba235bc6d58ddb1b8e1af424383f3250120ae415920d22fa3442415ccef07e6341209dcc6519ae32cc6368cb9023604ec05a88bf117a20ac49781c30f6a5bcc7a192be99135e4c2a785450cf619e4431862d072e10c432d92f709d239fca574631877e31e407e80ff271204141b282d9098e18c4aab859f10c6151427f8e7a8c6318c4431839b25ee5174a264c7982a231e2642c6390cf531e6c388863085a10c41cb839b0dc60efc9c4824d01fe0c6465b8105088204bc9ea8ca3270e19ecbfd826f0c721ea464485df0a8a324473c921518f233646418cdb18e232d465d83b7023616dc4e64c79990a0fd46538c93198e31e2642cc75190a323c663c27f198d39e66528cd51cf20fd46464e79a4221e348bd9033308a083a648c7a919223354662ccc522224842662c7910f1e4a72648c7a9242a4a849548c91208532269c4867b0c721ea41378e792f064a846449215286a410c6628ff8a86b0b5490f5387996e03fc43183bf07360e5c218842d30e24f5465186e301fa040c9c481050a8e153c632986f0bae4e1c16c8639286a0d4c5c380c901c14e1e3d48431073661b42549386b0db0d94c36938788fe4e1cc399783254961ce6629166a70f4e1c7dc4cc58f2217c4662586d894e61b431685db09994f561df80fd020603fc9c4810506ca393ca4082d70946129c25487a90dc243842a3986d04924f52c38c3bf055e4e22a2ec54528b961be2eb8c65241d61b627f87830e31616e3a884312ed53abe2168753051e5daa651c42f08b221840dc4c8ba41e06148c24291999a328c1fa8c8a85170a2c1488eae996f10ac65b8862998f5fa438e93e50eb1324616a8795192132f616a87951da532de10d8227085632dc9ed9352996f12bc25a985a98e710ac1ef4c6598ca31cc65b85b7198d31ce2d985b1197931966338c650b5e31ca81fd03f30d70b2c166902e991332246488581190d3abe0818eae909321c44245869819a38dac1ac4a30dbd4d7e042940d26be60d2c33d74111d9619634684beb0c75a740875345898a4d12c30d0e5296d2c4e3c68b12b0b7129cc2d55a7811a200c43480b70aba569ac2fc2dd04e951ae021946b29415fae334855aabdf2704ab44e1389ae06ac05b88031c25396602380cb015d0f260da94fc824313a403380c500fe020472c8121079155461348d6a867f0fbc19f53ab8ef21ef2992c2b52c65476e28f95ee856f1874bf542a7812613a4992423f82ae58dc15b82a7047e07540e7969b2e9a24ca11fd63702ae0374bad823f2756116403f91db1265099600e802508564394041425f89525542003c265000e097a9a2d3452be5182e305824aaeff1c0438686488c1f00d412587130e1a183cbbf585d823e17340f4585ba6a60f7c079857729a954561cb8389057d2dce2b9954b29ae077ca8a469f8f361a7c3ce8b72acaf146cb2b58598d0a1394a2f5851833e6142c2bc04322a5615605294c30219614e28d819f0bfe04fcbe0853b0aa561460a68e390bfe4d7411d83bb309f10bc22f584d80a6573c26284e52a115f56bea9610afd70b4c44545198a32539aa84c46f2a12534aae7c4a92fd5567e18592f4a6c709fc18d93629adb1c34387853b073a196a6b5c3bd2ce533c61b283bd074533b613494c299d733ac6b58ced0b6e35d2675cd6d19d616bc6784d6d8b6216cc6b6534fab9e4d3cacf8dbeb097354480a582fa94254d4b0e56698196576a6abcd57305d573e3d595ce9ccb0b14732535b854a4d6a3b1c7632cd11936235864caec70154bb14ae38a362b8a8ccc5ef2331501e0cb940692c3138c4b054f581e653d25cdc05917353a9e3978ea6a6471324991560b8ad2582abb3c1d52ecd4d9e2729366960f067c583571380d25c4a7f5c0d11fd55aee16c96ba9cd300e47344eff90f23bfa9fcc4e527f1535604a94d4b0931de425f58478ff251f2c22d3c72b19610e026863f056a120c139810514bd441606e9104b0831344b6589fcb07f18fc4dc583d80ae053428f8646aebb0534bae583b80865252c1cc5b1241d60de270808d100621a400894a0b06b0214a06946504d20422ba0c46b2e814f860c084e30356) (ReplayFast.packedGroup 6 0x1eb43624e4d85ba553a724c57d2b51390e17888ed11ee23d4005889b10ae229c4b083270fa258421aac4e906a93906183935b09d21bac157958b018e0d5c00c8027299d38f604697789c77014405645f58f9217d270dc13527ea1d6a3f7c3b30e4207e4ab693ad06e1115e218906a82e31184a82842b02e101e603c80e88407080c2c287ef08ad385e39084f111a1385639483fd06dd37f69d394c282d315c42e94139823204e2098c075026104ae0b4897a824b04ac0924df584b61cac753862511ba21726f5c119026d37a608c84f10a624ebc09b4de18e5a095caf3829c9bbf4eac54586b29b9f1354aa94dcd8a024b826e2cdc500d601a4bab4dc580fe020415593089b83327c1b58e8e913f19fc271889e993f3a6c64f8e8a9a3f283c9b88e8a978b2f1474d4d058a0226e265fc80329d932ee2af85e12845317e1158dbc95ff1e1457f494181b638da383c2ad2c6d0e5611180c286d30da44a08e8a86d332ec1b487071d520b1c737436999761c1c62f870705820e4c1c8838706d20e541b28d050cd632fc13c4d058e0e0b041c98391070e0da41ca836504e232fe0288e1698bf0b3475449418dda3bfc4a0870718be60b474d4c5f98be0b4c16a8e7298bf38541688e1a92831c1c1608ef31c7625047018c9f1bf9250674d84931d1d1c1e383836b9d3600e41b2836b00ae0534a8845fb89ce17ec0e98aea8e0f32fc38380d312823a3c069848d2bd92506c188ee08e0f3a6cc168cbf1a0a250443c870718be347ca7188f710025ad46f58e1e9a3f250438388790cfe32fc62f861d1c3e3b7c0208a130f1e3afa62fc0392eea347a4a0cd050e0e21e433f8cbf128238ec7438df518be3854a95803b1426184c3c693bd1d052506383887912825ad43ff88f529c6184c9de88792d6a1ffc47a80410cfe284c1c98391070e0e546e08f0f0f1e3b226e0c8792eee3ac24a0cd0507260e540388941304136d62be97409a3f38f473a4d0580724dc465f47078e0e3ab2677c7c71621336e2a0847e99b30bc4271953699a71a943e38b0c8017135433f88ed113656bc47b885710060bc44b0931f01760c9c93c841d001616d4b2c876f2c1d1da626a867f2b5e200c1788961263e02ec19392790ed2107400585b52cb2583a666c0652801332e05280e8998f019426e82f12a6d32fe38386ef19771a3c43c8e9a9973112c2288e62996726045cdc7cf12f11c1e3838b9a98bf0e4c1ca95b69737317c74d47078e0e0ad45cd8cb2941f00e474d47078dce1bac5078eff1d3600e49cb80d70e221c1c3cf8eb11d461e341708bdc941f1b9c3758cb91d363c341718039141e024c03380d11296285a507ca0f0ff2228c65d8e4d1c86134424684ed1c8217b44428e489977135c2768e95091a3a3c75885ed110a3a8a507c03906ca0dac5074cb9809a32cec138e9a8ba3174421e812919660f7265bc425022e4e8a65ac5ed0be24602659c70f0a7532c67ee875c994f61ac8fc48178086205c23c4ca38f062c5a650c90d191d324e216833708c93246216833908c9323e1db875c87ab107c1ea4c8b858a469a644c4932461321e3bd93208547012c1514c79ab824dea636c047015531968ff82c7234d303e0748bed01c93016bc391689057245448788dd1496189437c85028b0320ac2c04c01ac7a4174163900e97eb019c0644bf1a3564dea5f7c67b0cee195c37742a3854607da5f0c047126d01e6072807901912f465c3930c9347268c3004bc9873e4f225e3c4a5096e1ad25ddc4c309092ed603780c28b0333346588581197d17d63b485b3085217d21ebc42107ad2ec62d984292ccd02264ec8089006d2eb625696388183019c0604bab898611f25d4d3e5174b0edc13f829c93bb0edc9b149b5863616824aad20d1f22124493a494994f60a7249ec56d0b3924ce26586ac925f128cc08482b9056160c2c28dc4905737042c38dce8dc760ac07340fd81fa053423145db87ee0a4225ec4a3094e1762259d079241d0de690a920f0bce4832146c42d051a5daa148c7d32429093e0c2817f21c507de1238274820706240c190de81fb04141df80fd096600b425584bb097a03fc081823106920d0c19b834f03ee093c2d2859f2f2659cc2a793a710c60e5c21894af21c107de081834f01fa03fc4ee410381fa006c08284ab08fe03fc65b893d12aa25cc04a8091068a25241f990fd241240540bc979481fb05440a681f7196e03f41a28339077e040c9c480ff069e5054126834b06320414371886310c210c414885470a9e19a42eb85db06f231945d6921c86f30de44da8bb507e62eea1bccbd307e62fc2148c379105624bc499829117a20fcc5f7493397b60fcc5fa492f97c20fcc5e6482b978e0fcc5e445a184fe55621bccba517562ea45d8829184fe5fa41db87212bd507de0fb83bf02064e2431f8151241a3dcc249920883ef0efc08180fd068a4e241a7834b274e091c124985b03725dac37184591056151c2a785d7241e5f140fb41b98e9e1d4c33b410381fa1cf43a085a102060d141a780ff015604142418379196e1bb43718861029a06e414845a18e82041439b873d0e0603f41a580ff0b4208d4431839710571bac32d867685232e9c12f829130951d6625497b085230a4423b892e84bf5f7490f40fd996e04141b280fd0dfe1c6c39e87370e8203fc12f857b0b42))) (q (ReplayFast.packedGroup 6 0x47c21e85cd03d21f04a6c860082630eac396825706e6378442f8383112a04c2616c42f085a031a615c7210eb922be08b841b274514262788deb115e1422614c34508c50cce216833308c9270e394825306de556c4e14c258842269e0b089a6945f0eac3948407145d308e024935e95ab0f0c19e845e93b7166457349c3863659ea4dec2372bad269eb36818d104621da4ccc4871f5125be3a68385117a14ca4a6c5e30bc2450a483c1611dbd239687295b0913b5324064484780ea176a413d71321ca4dfa408c81302691b461d59678831f05840c746a7a62a59e2301c9c3138a095c4ec45db8e5a095c76245cf8e960a0c65b452f84624c5a148c6d30ddd063e08b8ede827b0d3c21889950fd6180c22f838b027a1c340c788b72bae08c44bb82910dde0cfe351867685231de43bd86d10d4e12fc0e0c033004204220c7c6cb0cb504f61a784310fd6265445b95d70462087c51d845f074a08dc0f8897708820f74b5087bf0b5255fc36586a7031e04f419f86130d4627244d381c10a5e374c6d28ccf1a36378c2c282910e520584763452f8a5e173c1fb83f11935173e90a92110f1a1f4c88d8d0f02c23302297ccd11a3a364c4088c5885230fbc1f88cd0838334e46978d450bb60a420c7c34f08621fac4ca88b70c06575c118821f14765a843df86a707ba117c1d2823703e225dc0c781c1139214bc66f8c2d1a6e209c695452f8e960a042e7852f1b3e31246c3807506ba045c21288468a5f14bc61b8da100ea045c38e8829a7ee1d72297c8271886308c2978c4a904f045c4ed95768b9f33d46838c631a12101c61841c18d7207042e78cf51a0e340437cc90704ae23949d496188b9f0a043a586b90b9e36bc6cf8c491b0e241c1ae8117104d173e35c85cf1b32241c38f95b88b9f1ae41ae86f90b9d209e21294328b9f0a043a586b9188a30d44cc8907084a26f447585cf10da046c62046f986ba0a043a59577121a4e8465b89071b0907063a58cdf185a34dc6958d270e460d741418cb71299063e21896ad08820d3c3d584310fd625dc4ca88b72bae07c411b823108be0e94b5087bf07ba16a4301821f14761b2c35c818f104e1a9c3a8836905ca0b840518ad50f52307c0e089bd006a2c5c31e917a83830934140842106be1d2c2d487510b9e321c44e871b0c7a070437c8117274621641b946f998aa30946268c530a5f1f4c2039214838330ec210835f0e96045c436838511d622fc414865103821be40b0852f19312276140874b120e23acb0b81170236227461c46a7814e1a9c172489d920e4e8448688e52752095c396836f07de55dc6144827904e22743098676904f31dc6158d33104e349244ec2c10bb648548fb832910a625bc44e8c811a7a1f740b0858529d925be1488c7b185e34a4413c283104d176e1f783f11906272463e4291858248548fb87d30652214449c869d24221a943518d42831f063c62e8ce5187a33720c7c96f0bb60a446898d1918de1a8c4e483ef1a4616140c7967885231c8c1488c671a1a0fbc35189c9242a484468a83710f1a063e42f8823031e025c1724291987a31a44e48c712b6a0a4261ec3ef18631c8c613ca372aed176e67e8cf719f231844e485db19fd25be48388e527424ea4486896f2b7633f24b7c72d04ae0dbc1f7957718dd0cfe3df86cb07ba55fc2d496a1027a0cfc68d8ce119f631ac68b825712dd0cfe6138c7f1a5e30c46a0833f022e4eca613cc3d184e37746288d8f10223322613c42106be309c6c88ccf18ae09fc1f78161067e045c72a9314984f095c623896f184d311e3a3842106be045c4b78ef3192d30f66c18da5193630f4408c27f104d04f609e8d9b188e36c469a8da9022e1c8c70d81350fa620446d993a90ee227241b982571b5904f651d8d0281fb04f407e54ed8e52101c76354cf8db60a3c37054b380820b3c04d5485898611faa30c4d7282e13b2a2ec41904fe0ebca5953a58f1a17b49d254538d0a1b9c36d544d8ab6154c3af973aa82b11240c296508c4f0b1480b46238c461bcc313540185e248825f8cd6917e240826b4cbf118f135966b28d68a7eb1d54ba653e58bda5894a0753d5acbe587a9e4c4bb054d4ebe02196008ad715ac3b985a4a75b135cbe153a5950a4c2a9c3cdd71bb21f546db537bab2251f29b1c4d30bce4c2eac89600a213073488452e18dce55aa954c8030cfe21a4008931e9b034c2c98f4d7fa78a4ef2289d2f70a262d14abe4d7d871a0e240f64d659afa359c3e38d649afb1f3c3e58d7c9ad336046b487d51afd12ee2b484bb095e51828bed50d30b145ee1dd83c304ed45b61fe8abea2bb0db40035111a9f64d5287ed5b911f9438e2a7808299df0b74a618a3b19de2c2283cc49f0d2940ce2af878d29093f76265804f032e590475380e69e1f17acacc4f0d85061af447e4ef384fe21b448c95769dbf10844c681c1105221da764c27f063e0a6a757c44b05860c9a756c2bb2c653aa657784a12abe1632753c2db126d1e5e06d87969d0f15cc0b74a1b8f1a286c589423f8bfa08fa6e2c6eb057603749d28dc4952314045484e83859a538c47688f71006200498f80012c0139fe0cc856d157a53d40f64e7b819e529a73cc2c723ed39d61638e73853258fa55bd453038e064406a84af156d39be3b683d681f703ecb764e6385924572362c4e105e2) (q (ReplayFast.packedGroup 6 0xfc44a94c77894a00a416f95152906089cad14c4b896e129425686e70dbe19843564bc7896e1294359866b178d0afe4c583c301da0afc22f4a71896e1294337866d0d610afe0768029095a0e5c2168431085e03242318a71057e31f415a8a2d81c625d215fc0ed07860e5c2188463085a00a421784ad019229c451682bf18ee0b7a516c4b7094a1ac431c8a2d14e929c623786e70d4a19946258a711502296435e8c4c98970f0c51682b5189608aca4080e2989711bc4a789711a1a2602516c4a508de008415f942d1a45262e076847308de00d4010898b145a292437386a50d42288452082752cea28a412d91b108be0e5c32d8c4a9a8321e47674a2d931603b46378389078e0eec52684631492129423780210dce1a949b28a212d46295469187cd015e08dc51e498b81da31bc2398a5114921b9c6a08a4d0f8e1f4c52a8a3d08621efcae5877d13de28b41af895d07160e941e283bb0cb6262c5148a452aee24342e7830f144935060768a490dce11bc33183c7148a117cba889771896289452a86bd24b134f652483c3160934e63ea87d716b934de4d987d5133934d601484ad2662087c0644d3395462a943e38a9e9a5f10ec5ad4c4b948a11bc01484ad085a10c42178a2514aa2eb406486bd189534ae1c5933c9a5329443e58a549a4f1d443b88b169a4b0e9c70a46e5986e0f0c64886e49a473a3481790270586402268ec97d12f21f544ad4d1b986a2a1a667cccf14a1344e33682709a1b1af49104ca999522e12667ca310faa2932654cb810faa2c023f1cb95171a1f3c58240ed8dda31bc25b84b508de12b4076838f07361d3c3a895bd1dba2e545c687ad0f9a1f3c76b8b59160a2a0c111846081db03b437684b7094a13d4637846f0fc60b6c8178ca9199e33e61a18974999f2e4468b8b05298645b2654c46f01da1f8c16d902f096e129427a9009063237043768473005e12b489986a918de2db46678b0519522e343e78b950ee228ec9e18d4e9953530c3988abf162e1ddc6544ccf867a59d45248257157d1f8e18c8dc10dda12dc25284f508e21ac43598a470eee1f8c53a8ae107ce0fb45829675157d1f8e237902f29e62552076c0ed0c0711bc90440ed88de0c646e086ed096e129427a8c6f01da47248e386030d6612447b287e312fa03741a19151089a2c323f1c46f2392471c63784911eca1e4468991ca8c0712dc25284f508de471c239802f095a1e1489991cb0316180c3f1908301a62c7e2488f648fc717b425b84a509ea11bc8e386ed096a12b4019809d0fee1ff43fc8803118a228c98795032d9a373c17581a721da4744a6086e08c0711bcbeb40ed80820b3c076846f18de2c7c25684a50632370423984b7005e333c8998cb50f0a1bb427a88ab0c061d5ca618731162e1ddc3f146038c060aec66782cf0dda29d4354867a8c0711bc6378b1f095a129418c8dc108e612dc0178ccf226632d416780410dda13d453a8603089a34347a8460381361ff441887ff10f61e1404b86a919f2104c2078d1b06da0f440d386028fc72afc65487e29a3711bc1058d1b1ea132d665a92910be6460a68dc46f2dba34368bf84912301333e58f80970dda12dc25284f50d66333c6864d19896a129468c4d1398de12d4252802100520aec6898d17010634662a68d189a270aec010802906860202667c029199e31bc68984b5094a0084019851b2f1634662a7859c9a2b12dc25a83c71c961182689cd151a26345e5c88b8d0faa2c12689c029095a0cb41a193309a1b025c637846f0052344c6868d090c023454b59824f034a277a68ac0e112e934366378021006634342a4854f2f1534362378d0d0f2232d45b04d0d88de34347ce4d138052333a684cd0916b12c7e9b8846f163e3dd2687c97d045a2d8258fc46f243211bc58f4d0d88de4a4424892869a132e443e98b8c9a0f11bc90d4d03972a1f3c5c64d01956a1f445654cff972a1f2c5c84603896a11bcb6889cb23420cf43014cfd80ea26da67dd6cf0b1933e625a846f006605dc67c94fb24ee060488b4cf9896a11bc0198177031605fca7d912499ef06d4a494cf587860cca672c035004200a4019965499c3008401494b899bf50cc3284cdd80ca51aa143c2870cb5334639e8276999f0aec9bf4cc98c720b7a660d3c12a35326e7a38c99959e272c63583ef2aa22aaa64bc4b50066272c20391111619320ea6f8af087eb0fd41f383eb14f90fd653083f5161932066408a6107da2aaa640c3e707ca296a63fcc7f14ba10145744c7f87da0fc453e4a538ea60e6c1cf875114a531f625b84a50c725eaa63dc035004218e4c2f4c6f98de48e263bc1572b4531c614a812f00f931be2379223091a48ba635c9cb159e0fdc5864c6989ce024c2b8986498cf0b2c8fe4c63809203640cb80aa98c31c14bec4c5d839655fa62cc5ed2f5d315e402888908f1136626c8065036a02dc62ad4a51679314e2ce81070b4507160e296f498a315c43214c4da4b2312ea0090c08b27164c2cc94fa8aa31d3c2a84c498bfe0382623cd771af61f346b74c45a2fa130c2404c43859a336417880011de1310649c8aef0bda1e34b809408987b1584ac993ec98771dc47fb4c398b36500a61bc3c306964eea005c00b2e591e9e3bb87a6986b2a8c3ea8a9e98630254034971c98570ee45c18c2a985f15cc27393e68707) (ReplayFast.packedGroup 6 0x1fac22f8387078a44cca01810e886727ec2e88af487cf11bc8d0412b94e20f9c050829508de04ac53083e124120b0c8d043e1806a0084a10412b81da04ac16f83e708662c341f0812b014203b43478c6f005212b4126826f15fa188c4708845144a2a1c4ad88db16121f4c5d28af900e603a4b108c7c91b712dc21984a507c209bc356866311b528961f0826f096e10cc25286ad0d9e236e1f383e104de2bf4050824d0d1e188c46d93a116025854465890f11c221142198b0d0e4a28946268c8f1611313624884872b0a2bd41da9652944b11bc90c46cf88e61b3c977443387ce28921f0c0a1052a0afc09580ed05bd04ae1f38b0507ce02840768c6f02563134555412b8d462bf43528b0d05ba11bc2568257237a1b9c1f083f1080e0c4456789cb086602940958bb4989b0f9c3528b0d05ba31bca618cef189a1b9c1524c4d959e12d4237803313f605d47a38c6b1396312e0b0911695bb5f6c129825515712b4e243854315e929c623780ed23f129765168ba10fa22d82516c7d70f962d9234fc7d70fb22e6230fcd3917321f645b04603804200a452143e798de03b42378d8524110dfe9268f91053246f215fc035004218e413b40a181da1a3c637846f095a028430182bf06fe1d3c3988a5d0c3e152429f8d41162e28b43b88d0102d21a7c1f38a3c8d3f11bc256866f0cce514c34f927b241e1eb45ca461f8c3e297601a94c30c7229146fe86a5149129166768a708c3f1d3c522873108de187c337866714ba2c5c3b88b9516fa1f442438b590a862cfa52eceb508963afa34fc3e5148a2b742438ad28c3f008401983e7147a10d62a7810e87cf1f44524957114a90dfe30180a108e60dfc1f3957125e219c21f3c37f057e180c05080ed0d1e31bc25a84a508e611bc01784ad086a0da437386a525de187c5268b7114f22e045ce86050fa22d7452e869f148a121c5a185450a7a26cc5948df515864f0c6b58777056a0f9c5724a5d88de1d5476684871685187e1d987cf16f22e2438f86052bba187a21ac4b7094a1ac421a8b8c86ff0afc3018c6f0d42340c301868f08de11c43a887711a82291a15fc60301420afc63784b7094a11bc2388a3114ba29c41bf87512ae21dc43588e8f148d0dfe584868f16222c143e686a10cca2be457e8b010e3e181430f88db11964e84487837e978f0ee4add437f8e3e1d741bf83b92c262674243854515e9297615f8603144b1a94582497b890e2bd2301c0a1057e1a3c6378a25178e180c68b86e70cd619946548a5d161225ec57e8b0d054a59ac39286050fa627ec2d4861f15f2236c2e2936915ea121c08d853294bb31bc5128603178e297421a8aa7973a1f2c5cc4a5d81da02845128c6f057e180c68b86e71a5d2916237924f089649d2512c0a1057e1a3c6378473146229446678d290fae4bc45248a3d148a1b9c33495cb2cd629044f785a90b8a1c943028a390c3e121c08d88db26d214ca050c2bf01da31bc2378029095a02845188a25154e294469487d7149228f437395cb14b92a9e0508a4918de03b415f80a114622a9c23780350d4a1a845108dfd24120fe45144aa7944a28c42378029095a333c52687d90f9e28f452a8a4925fa1b9c52ec0c906cd28b63a784b7094a11cc01784ad0eee44ccb62497b96122c446698b04886b1f543e78ba10d4a2e52159cc6f1a721f543e595cb17390a966378b0d16121f1c3e98b112b962be2050c2bf01da31bc23784ad01420a941598bc71896180c68d836716aa10d44aa8d4507c1180e25b84a50cde19b43564435805212b4066933087c311bc01484ad161a2a1c1b39331014a31ac64b8cef15550d9e84a940123f10ace63780ed057e028415284a508de00a425682b31476221c9aa84352a2a0324a5e86031a8a2c145438b110dce199462686bd16010ace0508d6b18de03b415f82a5094a11bc01082b306ce02bc0598213241211bc6408d45159d0d9e6b586a50c06353c64d42b39ad611bc01484ad01920acc9048c9b08de3612159c46f056648246408acf07f22a9a159c46f14b229746408a75249a42c43739400854b11bc16f8d2314e22f1c5308a791ad61f3c5408a3b14ba320490440a1857e03b4050863905660f8415282b518de12dc25a84a5005212b401983670d5a19bc63e80c9266204ac4bd892101d10d9e1b384b7094a11cc01a8021005e00a425688870eee0e6c21a913301924f0c13c86a514590f8625b84a5006a008416e80b316d609e41f096a881430acc15282b50c720afc0768c6f094a11cc2378035004200a42568d1d19320b74b0680af0166028413c865b2a9e067465a93c301ce1c243b880c929b618045a98a8f1a1a2d9264ccd1d05660a9415a86390d1e12dc2528d4319321ac26c2c44b23f1360e6a2924d08a245e26a2c44b089a45ba64cc46f005212b46a08a2d01924cc407489ed286e3adc761844b1931350e15982a5056a11bc1b486a51a86038c4ad894b12ae0f9e1f389549a8711bc01484ad01924cc40748e9113d9347615982a5056a18e425b84a508de00a42568b6b0d5a0da4337895518fa4cc40748029095a0324237943713da31ac2258eb698fb038c68e4c7792fa262e3ea8978857f03b425b84b5094a11bc238898b07860afc5e3845f2ea2118c1cd8391086210ac69a8783148e31dc15a8b6b04d2038c4aa897d12ae)))) (q (q (ReplayFast.packedGroup 6 0x11bc0958d1714fa06a41fa8c35063a0abc8fc43f588761b4c19a41a994fa09346378b990f9e2e843a883b30e8e04ac68b83690d3e2d842398035004211c4528827504e20c843a08b17270619743b38ae919520d7c20b83f505020a6c41d883f07a64e8c441898d07aa114c68d81a90da6572c50c4b1f98de2e643e78ba1014211bc0958d17094a0084668825f94fa334c61a831d04be02bc8fc834d01b2294458f8cf988e611bc1298255158e2dd4677c7410c91334e05084a508de0084369825f015e0cec377429186620a42668cc6f0256345c050897d158b02945624cb58d3e343a653c69f16c2345c65a8ca7045a25f265ac451089a27148fb4ca788de45e46a289c5868e25f2108c7ef13be271440a94c3102a326c56380a113ce2dd4396846f14a2095c8e58ca718de12d423784ad0a9e2d842a385e30be247348a882110ba9329e4db8ca70a7e2d1c08c8cfd2b0d329e01080332f15279e239846f13cd205664b803500422dd440a8c9b04ed2056126826901fe294408389b7075e2cb43958ca716c208145c8866319fa2e1409988152b09329e4db854319fa14245a349c593be00d401089c5192e09d464dc66f1721325e3348b90938b0284239846f298627144f3c7330c9127164ef8b7514fa271456349df81421ea24e2c46f04b646824c2c47308de192433696a28fdf04ac0508c6f13961fbc4c289e3138a1f5c3e889e713d6271e3989578938b26144f189d5137f153c019802114b126163f7812b1396028463787d50f52279a3f7c12b139631bc25a846f005212b40198c971936278c3ec87cf13aa27ac4ef85950ea255c497e877106d2273c064816f137e2c5c5cb873d138e27141f2911721621fbc0d58985127e08cc8bc4c9b8256272c64b80a118de326c4ea87d1187627aa64dc12b1396325c01080330b2a153c0854c9798de12d425285a313ce16943ea854913c520a65c68b950f8e2e42095c82902560284637846f0f5233145c848299052067c64b4c998ea212d401a8029095a00cc2ea812d153a0e8c9738982992f04ac4ba88290256028463784b508de0084019821f04624ff408593b913be2b8450881612252445c3c78b910a361ea2614c7cd17192eb65ac89df157e2e545708a11135e0fbc0b081170b663b7a15fc2bf129529662a4810a926b31bc01080330212044411a854d1a1120a6231812b01421294239846f0042296453a8bad15360e540578349149224d41dd8461072e10c44148b950cb634345be493594ea11bc49a8abf04a646825d6c12b08c60cdc4ba4a5988c604ac67c49f3806a008439c8cd0931f096c5024935855e5a8a414c4b7095a188e21697988a5b065c0cc84612a0a10acb6843e1894a00840568343016504ae09583e12bd2050a1f0c12b0142118c237834507c1050e2528021185202ba095c0a102560f1c3318143068a25dcba88bad0ddd050e095866f0cd21d3c1b480a108de00d4010958311b637f4296845902860e545108add163d14b6050812b0cde236c01a80212b06198c1e3846f0c4625dcba88d3514b22eb41b3412b8a5a236c0508c6f08de20a469a812b067210b4ac7975107765a8c3118a7914d61f3449a86d3150120a629688db014211bc41483e1869e0f8249ac7cd0fa62a049b28a7c905314b446d81f1014231bc237839514f2252c10f8231046e038c4f9898f14d601cc1dc81170f9a1f4c4148a8114fa1c6c9c848db894a008446d452d814214b43d48345004224d455082e4926b0d1405086ef0a5a1ea42ff8c97043e08c409e893505c20d1405086ef08e232641cc853b0ab1326669584b7006a0084256845f061a52bc8bd4c97868a028429687a900424c8c172452d868a028463784a50a5a063c09e934705c914b6237921f004200a411b852d00fe25f4626c78f12a929c62e687c0944b008401981090a960442311d5f72a750f864a58395a02e0dfea1a9208857f329c90f418f831e0afc5b287c716c10afe3e687d31741063e5cc8b9d0f922d72095c029095a08dc1ca40ed940e275456b818f134902861f08a250c461b9c09580ed18de11bc23180a10776117cba884311a6a0d9c69940a182560f843118369192e028425b84b508e20e6c218842b0f06291a050cc4d0c46325c35180a1052a0afc076812b1a561b9c538846f004200a422f8315078a020c1b3837f163e0b0c52c4c4d8c4603b40958d2b08c61b9c6264b1f88de471c58f91c8992f028414a86230dce11cc076812b1a56196c5128676989b5d2469a43e18c4604ac05082950d4a1a841f0967515ba0f9a512c62301420a5423780350cd2289435283e11bfa2b748d04a258c461d3c1b48a250ebe2c5a512c12b01da3132311c68f08de350425b84a50c461ab431a8a2502561d3c0768b17189b0f1c25b84b512ee38fc22f4a25896e129431186ad0c6a18e409580ed189a31bc6848463271208d45124c4d825603b41e283bb144b31bc68480210066238c08446238256028414a80ed094a11bc010862307c229d42318d2311b702cc11580ae8c4704ac07684b708de12b42318623078e25dcba88d350dc20d9c54d462381da04ac69580a1052a1aa43478473095a19cc46d865b2a3610b4ba887eb074a2afc5b682570e5a188c47087f106e5236e05082950d52550409580ed096e12942398021005e12b401984310ee2) (q (ReplayFast.packedGroup 6 0xd412f82bf00420dbcac1824d052208442bd87ef18de11bc51688150b3619a413b80ff0cc6067c6c18347072a1f444c04395963228f41d789a516a6141403a8281129222c21b7c29104221fbc0508c6f06de166461d849486df0afc12f824d052208443f7803500420dbc1a08277102a197c68c8b7d157e26bc5248281074e0ff439480751d890dbe14882bf04be08443f780a1096a129423780ff0a36314cb938543072a29d4137881516da26bc5928a49167e1c941d880750a110afe12f82110fde028425a80290cde18f41b78ced0a365a14157819f2e4e0afa1b7cc6f0cde0a4431e866d04be0934108857b0fde0d0440a87d7157e2d645b6872d1a4a165c2a1885f164a2cfc45984f10a050d0601a80211a2609e215fc46f01d20afa12fc34129860d0414882110fde04ac0508c6f094a11bc010836f0faa1f3c1f28d17194e097c5d043e587ca31ba1b7c341052208443f780a118de0dbc1f2c5990e7a4e44395436f98de0284237921f17321e3c9044341852208443f7812b014231bc23783e706de10d468b921f07ca2e6456186930f1e29e48de82570682333a1f2c36f07ce184c21a87ef042231bc148861f0b2e1d140958d17014211cc23887d50f9e2b1c5d0938315d20f9423791bd04ae096c528834114f910d61b7829104221fbc6378599086a1e2e5ac85a18fb22e3221acc6f05220dbc3f782110b32166c1f380a108de16843ec8ac30f16095c12d843514f20d061a082e90342360a3c5c72b094a11bc8de844d07ca45445729555172d16861b48c6f0e561d443b88b170e3655c455a8b5d151e1e2c51e8257063e16823c5d571151e0da43a88771162e1c6c050866516a60a0c3328b53074e1d74486890f27424ea447e92e90d722174535472b8e562d943e78b5c8e571f643e88b9c886b28f43ec8a4c86df0a4410887ef014231bc1b78599086a30ec31e866f147a1f4452a463d814230ec3f782110b320a446378495972a1f445ac443586de1cc43f782110b320f9c14880a118de10d438887a0886b1cc43a7846f162e30ec3bb8d0104ae46f41f28ad70fa22bb21b7c3e7052231bc21a8ac7074e1cb464d8a5104ae2e443318b850502181431288e10fe221141b7844b053510d61f3829104221fbc6378435092a31bc050846f243e1e3c1f386930fde18f452d8ac512a518f623782572379125639287d70af62afc5ac854304ae165c59f8d25164a13c458f885e886b0f9c392829118de1f5c108857b0fde10d455f8b590a86165c59f8b2509e2140c45a87f12ae6153c4d7443587ce1c941488c6f0fae08442bd87ef014211bc90f87870cde28a451e835d0b2e150c51a8a390e9a13c428188ad116a24143f886171a490f9e14882110fde04ac0508c6f004200cc24a83e70c7a279c5ba87d7169e165c21a463d9a2e333c3358b750faa2dc224ac47308de166424a8e670c432d3c3ec8b70892b279c5a787d118762de21f3c291042215ec3f780a118de0f9c5ba8ab90faa1f5c3948b6d16e22d3c2cb8543163a2ce4278896d0a062b1445a8add0fe234921f3c291075e1fbc09580a118de11bcbbf89e71a2e487c1f38b99154e2b0c3c796a1186a270c53c8ac512f10f9e63780a10522279c3f787d5158e33443108a7c8523084409580a118de12d4252847308de18f414886130c92279c39c87410e7e2c245868d17155616743e387d3243e19ac32e957716221e3c5188b01121a24549e9828114664e8444986552faa1252148c63d042215ec3f7812b014231bc57e8cc505222c342cc859b15f22bc439583e7146219943378b0116121f345889571150e1e2c1418aab2aee243441593a104b623f453086b910bb0d0437743e782562bf431e812b05222c343f782110b322be43c58aab04ae0f9a3c5c12b014231bc39e94c30f422c243b884338f9a2c42148c0a108de331490f863d04221fbc0958c6f0e4a1e3c3c3869314c21e2c58487470f8e1f4c5888af90b2e2bc442e8a3105220edc543827f237a3af430b8257155603fc4ce875d121a243c65b8e170865217631e87ef02560284975895a8f1704ac050846f198a487c637878f0c7a1e2c3378a308f1711bc8de94c304ae2aaa31ec12b0c7a2bf412682110af61fbc0508c6f08de1e2c5868725198a487c3c7869314c22b4c58487d315f2165c578885d04d228c44158c8e90bb2bf4126803500422aac13b96770cca217458088dd19a718143124ad38f16084425a84a515a6146c2ce4ad388de31bc095878b161a0284662921f0f1e49d43318ad316012c7e45985028f1718f4108857b0fde04ac2cc859b15f22bc4582812b15fa1cac12680a118de1e2c58487cd162220ac3b895770f421cf4555478b95fa1cac12686631602181431294c70a0918f610887ef02560284637863d0b321ce43d08af90ee22c443e68b050cd22c2231ec12b160a04ac58680a118de11cc2378471243e1e3c3c592751d8218f433586690cba28c45848b010f8e1f4c1db8281090e2c4457c8af5270617442a28cd3159d084609580a104222c7c3d48b0c946704ac050846f08e2192c243867715ea5dfc5194cd393f63b2c4ce4cc582562c12108cb1f042132d6237928b0f1a4a1a58fc46f18de0284662488380ea4dca108c0a10f5208443f7812b18de345c58f869f196a27142378d828d3f31bc5cc87cf1742) (ReplayFast.packedGroup 6 0xfac20d887326ed0406637825f0c3e110468b843d05661734ab786d31952346c141843d0b9a31bc3ea8a7115ca0fac1af82b30da64b942e8956f1b962d0c10b8101070631bc3ea8b290e4e0a0c1af89b3076204643f38a4b0a0e15ec30041018202041c4d98c3f15860464353413598de1f5c3ea8441004200cc0bb8401026a345c30f825f04f2070c4d9810b172e0ec40ff8ae506be105c1f48a15087a0acc29e85cd2ade1b4c5a18ca91b960ff21f4c1171cde204443941c382ee31bc3eb81350c3e097c13c84411a2e10043ea821d142a07d41ff841b020a150456183e916860d741d3967915ca1d3408d885927521df43e093a3104a2204b5085a90386114c1768d1a87ff07d42008b29172e161c5728417134d04d609a854d0a9e0e5209ac17718de11cc0108471006651cc08585490a7e29741df89a507fe2cd49c18663076207fc51e874d02322b5c5a98281026a0d7c20b931287fb346c08c898887d310040bb802100662b0c08483a72cf221641e98e6f142a087621e821d30b90e560508c6f077e2c6433482bf88ee2d3a108c0a10cda19bc0f5cb6d08ee2c920d4ca5d16222c343e48af88257125458240a1814204ac3d48211035205dc25a84a5004200cc28d810b0a9e167a095c2bf18de07ac095821119fe19bc694866308de00840148ba1170a1f445b0854f0a86020c67e9373168d0afe63781eb02560afc516412b83d604ac6378b11161a1f2415f8af883d708440d481770256028463784b5094a11cc2378471006607ac1ca8b0d07d21cdc9c18173159e0afc57c85a30b0a32d48928b0502c2198c4fd8b010ba225ea1f4c211035205dc1f3c0210066251408841eb842206a40bb80a100421cc43b88d2703d61e7a1f2c54d02210e5610881a902ee028463784b5094a11bc010802900660afc2d183bf0cde198c1f28083021614fc1ca89b7168e29444418b8487cb06a40bb84b5094a168c10880a118de11bc2a68547072a2d1c5968b61170a121c2c19286877f2e443eb8b58872b1f5c65a8b35090e2d4a1bdc27f063e4e3a15fc211035205dc4df42698e56439a108c1a902ee04ac637821104d22c2458687c70fa62c4457c8279172e06a40bb812b04d231bc1088b0d014211bc90f878d096a129468385a5035205dc095821104d22c346378b090f8e2c44050846f1a2e487c3c787870f1a1f4c57c8279057e27ec15286cb1602174457a851b090e32d215fcacf02ee12d4252846f02c20f5c89288770b4a208c0c681f30523152c4ce426998de04ac1088d17035205dc25280210c3e097c13c8291016602b41a38b970c3e11bc13482211b050a460d4817718de084430f825f04f22e5c0d4817718de084430f825f04f204ac68b846f004200a425682692b961bac3698d832c420874110807f18f909a623782910faa2b941348a14852311bc5748269143109e625a803302e629c40b7425f954e1f543e78ba08423084414880a104f206a40958c6f0f520d9439e8d27006605dc25a81730042097c5888acf0f9a2be42ca810b15f205dc252846f057e4d0c11990ff08de48240bd915e857f11bc15f836f049e3fe40bd8fe486df08cc4ad42bf88de445c817816102f227ec10e917884bf0d9439e8d27006605dc25a8173094a11bc01087cf0e562bb42ca83e902160efc88b82692712097c50e4291835205dc01080330222146c148429b8ea21dc41b48b16852306a40bb80210066044439d812b014231bc3cf8a250ee21cac2198af884d30fa46254211835205dc0958c6f004200cc584821113be16540888c6f035204ac58482110b2a028413c8177004200cc134810a84f31cf41bd4269877e1cf41088177096a1294237803302e62b941f49389222e058450a825f843a360c8bc8e4f02f240ba108c177004200cc3958b5d0ea21dc42d08369162e1cec24b41a98256028463784b508de00d401087ef04220a4412f82bf03520a6c2cc859b0e561d443b8836f16ba16841b48b17139227cc13c82af04d10dbe63780a102561fbc108829104be0afc0d4829b0b321cac3b8859b049a15ec1d987d916b22c6439089c90c4220ac3ae429b849a11bc01a80211a2e187c90f85970536333c13b96a3075e1974654828106de1f545968ac70e4255642258a0486df345c5618b2917321c9c3c78ec500e601d469b897904520d1c665429b9a2e19ac3328ca90536238446587f1121e0dbc5618d2517310dbe3ea9577158d0a6e14d87d5165a2dd430287210c490a6e5b88b990e4a334a134cd832af60b920d4c26918de0a4415f80a10fde08441f2861f0256345c12f846f006a00840d4874104ea0e544be846f18de1fbc14882bf0256028410883e51a2e187c12f82690352008401a874104ea0e544c54269814211bc63782bf0fde084414883e5243e097c13682690d3e1f545b8869314f106a6050846f18de0afc09587ef04220a441f28d17243e097c126847308e2333c1d7836f04de19740d48ca90faa1e1c1408aa714f24e0c1908ae5053620ec1e9930086df345c01a802106de09d21cac22d068e360a1b7c61f08de17fc6c1834718ed0afe12f82910fde0284637846f006a008401482bf06de487cac1866904ee03fc1ca8abb1876313440a439586de0e541488c6f0fde00d412f82bf0042560c4ed8815014211bc90f878f005203fc55d8954872b))) (q (ReplayFast.packedGroup 6 0x19745c282810e92152c29e875d136e2d1c4868119090e4e849d187af0ca904060d48b99158e1c8c1d68089161a31bc3d5818f0142094c5c2875d121a4e840808a51050219dc0e1848f19fa25f432a83c5046a324c35e8aa2820331bc0d487ab10520284335810084a706a463787ab1052028432e8100842308dc23241c383522e643918c8f122a29ec14083ad01122c3463787ab1052063c25280212b0a4f741268253063229f435182e911c626f405641a98f5631bc0d481c304be0a7c2a4836504210a7e63781c304be152459280a1157e150c2a78b3f135e07ac1d5866d0cbe29245be8075090e37a212fcb910f922d620e1c66903862dd43d580a1096a008401484ad08ee2cb412f86630cde153429f8b61170a29440418cfd168e174c2d784871f55070e334836903521eac63787c903862d3c2a482110a9e152413ec0210066043a0e1cc6f0f921eac3a484b5004200a425681c304be2c642a6853f134a19bc59a85d30cc628f4041811916a601d41da8487050258546ff8fab11d61ec4436425f86d206a43d585490422153c2a48aaf04be095c13e425f8a92150c58a866904be09f63378a3484bf268401a802100520a5403a827701063d9c2438663164108463a784b7096a0084019854f0e6e2c5c3c1842b283e042a0d4c7ab0112028463781a90a922c14578866929bd02260508c6f088202243d587cb0352097c67f85490cd204d6596810188ee2dd2044c089174231bc080861f08822e641d9813516ea2e640508c6f08ee2cb4add890d12324e849b482112b96286421b8ae904fa14f45a3427d8e8e046cb0b822998de11cc13e865b19520a0c2438d1b0a6616a4b3542119a2e1ae436986cb1a3632a414188fc826b08446378441020202245d08d170cba32a430f8b99076604d4667820508761b4cb5087c32b961df42d485c514322ba45a3841b06be121c08d896e842331bc220810101122e8468b865d19522e641d98135199e08140508d1b063e08a453e82f9053e0e0c35c82108707211448c883b27421944379875c85f3124c247897d068e496a114c31f076608a414f8ec90926123c1268cf90dda496a114c3b3107621141e989190eba11cc23886f10e364c049c18ae884231a8c4e286ee840b345c140827f19521b3c68d413598de19ac68b41018112325c04480a118de2dd40808135077d04060448b75014204045b0813588ee1524596410181122e843318b8516ea028423984710cde294423b8b2d0a9a1cd44db9383040a2ba4140874b082e0d7c2a689b7076201d429f8b4702324c4c09c408998de11cc3eb81350202022410889d514ba0efc97896a10cd22d4c3be8b4f0cde2b5c51e83eb075e0a041ca854d134a01d42ed8107156908460448135020202842a4821104521b3c198854308761b4cb5095cb0f861df42d4854f0cde07fc20d837b146a2c844d08b1505f22b421bdc47714822da44d48b3915b60be61d782810232121c1af896e845308440f580a0842331bc23984710cda1ccc32f854f0cd233fc5928a49135e2df42a19383075e1d2c1408b3f15c213c408c835f082e0e1445e84870a61022609a810118de028404482f90a9208441148cff0cd20cc2114c0a1096e12b42a18a712b96153c114833f8cbe19a436f422983d61b2c19a8477152629045b489a9167208a456d4335951228d459089a1162a2b44114c31f0e9601d408c822886632de423b8b3085f331bc3eb8a5d077e2a3c2e88b350cde31bc1df8a3d075e09fc18f86630cd22d4c5a78395090e1534b0989a511d62114b3f4089826a040463787d701120efc5478a070cde28f418f8c6f077e297423984710cc62d4c3a583950a9a1cd44d29383022e01d456b822986be5172044c135020208a433781350202152411480890cd2028433182f9163a2a4c5058a4116d2150c18e83af04fe2ce408d84f1090e14c42a788bb135229ecb3f42f98e4a1a4c23b8a89146a2c8418e83af04fe095441e4229820231bc239847119fe2a6c50885490a8610645928b3f0e9a070c5b6866d0e6629242a79383075e09fc18f89af15c207e41af83eb115e21fa0e1c4770141022609a8101014200d401080290066070c334808908ee15244e741c3826a040401484ad0192070c3378549014208a417bc95f08ee19a44b64229814208a41a382b38cd21524537847714c908a6010802921c6039a0ffca0b08ee27fa0e1c22d129e08b44a18135020208a411681f11276045c337837b128d040663787d513c604045728a3b04bd04060808c6f08821f543b683eb038634dc0ff83a701fe2b0a0ffcc6f05f2187c220825f03fe345c23982b325e210ec17b8a79066202841888b5b067e03ba17bcc6f04be110468b83f5199e0c844bc833b23ed0ace17c861f04520d7c50a841b0882345c23984ad1a3625e41598a79063a0f54439887510e22134440845305ee09f4141865b19510bde43281af05ed0be630f8229142a106c12f84411a2e12b435c86cb0da632a468d828312f20acc53c831d07aa212417c42b3868e029403c41c386be110463787d50c3e097c0ff8101142a106c68b83b1022e070c4328217842e1b2c3698ca90506346a10bc27d18de345c239865b19520a0c1408d1b199e10ec19a41ff98de345c239874b0e9a32a45a186cb0cb617141cb87c2838731bc3ea8101142a) (q (ReplayFast.packedGroup 6 0x1b2c68d8ca9084a0a0c433838511ce22f447e88f915fa1cfc5784115811204045888c6f16121f4c57c85c515ea17344fd811b0b5203b455583ad0a96273457840ed82020224588875118de11cc238836501da2c2438e87d315f204c44e5818f162e4e0c3b38acf18d606a457a81150b5217344fd818d07ae046c0f98873133a22e42a588f915e10456044847108e60404588818f27062b3c1af807d01da2c2438e8c6f0fa62be40988c6b0ea20d9458b876704f21d1c68b80a1040227ec152843d043a079c35c86d30d9607a44ce80b51a3632a408a83b9083e0a0c436860105f6248c2bd83190f321a3c077420188e211cc08080891622063c9c1807d01da2c2438e8c6f0fa62be409889cb096a12940d3818d03e626742a585a50c0106a6238847302020224588818f270603b4584871d18de1f4c57c8131139617442a289fb031a07cc4ce418f811202843a18741190504c6044810715e202245848c6f1a2e0d940808b110ea20284239847108ee2bf43a0866b162e4e0c6678acf191e245453d813101fe2672098cc6f1a2e19ac667820501122c241db874708de01d4765829d13f6093415286e72efd03b604480ed160a02843348107190503b60448b050112272c03e80a1096a129401080290cd2085c3378afd133a28c4041847700ea2bc42a48af90b4616141008f5680fb040404484b5094a03b403e8b11031e2be458286631602085c4ce8131139608f42d185850ba22bd43378603146201d44cc4131811201f40768b050cd22bf40508131020e06a2098c08901da01f4582821703e204c210bc66915fa02842a681a882632aac5828131133906a623b8af0826319a457e866f146201d4098418f811201f40c7807d011203b42a4836f053d01f6076807d045e00cc2a4802114d101f60768101096a11c4256807d07320e44218842f0856097c5b28aed143a176439b853b15962d2c1f8983880fb01f407683c708bd01f60508c6f004200a40d488db07c2068406d94a7067a089c03e827c835304040d48b9501420c6464f845901da0f1c3a783410f7e1f0c9b8839525ce4e5410b83d3014231bc25a84a5006a0084014832d05ce0a4c32f829104ed0f4e25b84a5006a00a435986ad065a197c1494395896a12b40e78454868306a407684b7094a12b41a0832d0dbe197c35680ed035212dc2568341065a1b7c32f8035067a12d4252802105ce09dc9b88c5307290d060d482178682085a1cac0a104fa31ba1a0c4b7094a1acc07680a118de12d41a093710523314c13ec27d0f221e3c7dd848f257109f6908920d0f1a123410dc4931f51085e25b84a503521acc0508319193e116407683c7020212d425694c30436085c113821504fa14fc2ea8c992e79085e0d480ed298624d20d4c0a10632327c22c80ed078e1d3c01a8021005200cc334834506720d2c13a8dfd0352085c10a866305260e8c096853f021d086e5408acb080a612a10bc021006651920d4c0ed0cd200d41a2834b1bfa0d3c10d822701da008401983e5047503b663780ed042e0a440d487d302020f4c6724291869e08dc684421781da31bc0448d17042e1bac1524217811206a463787d315f2085c0808089072a2c42076cc6f03521f4c080808901da2c4457c8291072b17f43e0429198de06a43e9808901da2be4148822112b50a4604480ed18de06a43e98af9042f07c40c6818f845a256a0c6c08913f62b3c3b68c6f0fa62be44e58c6b07ae05844398877104606342c38af1052210841af810101122c446378d17042e357a076cc6f03521f4c0f88101096a00d4010802900660efc0bb83d3031e3424b2a8431027a087c2978a6b140e05bc4d28409072a2b5c1af876d084239bc07688730b52357cb9e956f0da62d4c1418a8e87a731bc3e983bf02ee07c425a8033044608dc11a816f1286260449d83d3072a255a1e9c117086225d41af876d07ee10841eb890710e616a46af973d2ade1b4c4b88283129d0efe1df822f046e24fa1dfc035004200a401989d5045659521d3c42b0fd506a6080808916122e7421881a90776117c0448b0918de070c1d38d0883532b0c0448b090352101c1e941a981122c2456183a703520efc36889b287a7278c1158978877f2d740448b0902022e740f884b50066086c1138a1502de278c2c28395184a2b921cac431132106a60448b0902022e7421884b5006621641e981a91366086c1138a1502de278c737899115c906a60808b9d0352045c08c8a150ba22d0a0d4c08916122b0c0f88979045628bc4f14101811231bc3d581a9031e20a408087c716120e541d3c23712f10e5663787c70707070c23142f994f22b0c01a8021149a09c418d899e83870d3c4bc410183862cb40448b0d02020eec63781a90f5620a41b4818f014211dc5ba874104be507c14f823508c10a7e01080330215070e0d48089161a31bc3d5882903860d3c4be41c38f5631bc0d4882906d2022458681010e86097c0c783bb0386119212fc4b7096a0e6c2158ca284a710bcc0041c3846e25f2080c1a9173202245868c6f0f5620a456383ad020219945c2866b16ea56ec48693a11e1a563c551410194a206a45638089161a31bc3d58829020229445ba8b99075a063c33b95bb0d9e24545518a7b13ba29f44de897c8203040459681a917322b1c39183ad06ba31bc3d58829031e) (ReplayFast.packedGroup 6 0xd146598c6e85ef152417b429b88ee2dc20f9c501014202b41ca854f053607ca1cac0ad07ae150c1ca829b868a31bc5cd897501da1ce414d43d78a0225d417b855687ab11dc4d443d38e721cf455c43c5890e3e9a1dfc3650e7a1c621c2c74f2f910dbe3b896c4815b02b463742bf883a105c576423588e611bc3508648815b02b415f895b046a25a21a5c78b16090afe0768731057e25a21a2c0ad12b50afe056895b01da1f444ba829b8536260211ac7d912f1070e57a85af1621050e1c28a54815b070c1a283bb08be070c0768345077625744c0823512be041415f8143127e129401080ad096a11c42568399085e53d4c00823b128614ec2ca836f12c50d1615f8143004200cc42d42bf88c6070e18c80ed0142327c15f873b1a4e26040e1897506960d1407682bf18de00840a1803500661f344bc854d2b0659d408441c3838625a21dbcc2916b108563988d26838708d44af814301da12dc2528595144a59d427a87a8828703b40e181432cde1bb44ba4143828625a20e1c21508c500be25b84b5094a11cc01784ad073610ac21791332da1050e1db8143042a03b415f859b034a12d463784630a5a1f341e381c317190ede076823513021dc461c895e828708540a18974857f08d44af4215842a25d2148c73b1a4d085610a822f01da05dc11a84b5095a257c1df89431872041c2cd87770ee2254c5738957130217644a585b307da483a11ac3d301da08d414889750d7203b43b8875108e611c41b486cb0e3225c439c87310e7a25b44bc86f912a508d64c089750a020f544b480a107a603b4239846f05ee25e41db83950e721a84324865d049a25c415f8281121a24549d08a7b053a123c03a865512761af41e282351922253a1cac50107290bde17b80a087ab028463787cd12f20bdc4ba43d38a02251c4ba866b072b07cc0504385870a16cc4f743858b5216bc0948a38870715f42504371891e0e0a137c26f06e10e0e2468f8886e311cc2378cee86df16dc259435da3fa0bc484c428788e60a1a094c471025214ea1a0c3b907622c2219ec46f236a46cc24691b08113022403e8b0c820301f40808ba0867316c45a5425f8ad2097a199c73313090cb61d78ec886371d4464342fb89962daa17cc7c917610afe3908c8e854b013cb74429386124d6a148c43126c909f668f8dfa80fb1e1403e427982f2544a13bc2bd2e9d097e38789d284535e4c870422789aa5f7a10ec1f11e85085e235973e840b0624b6d418f9c8a4cca076c97d00fb03b4637818f00fa342410e834f006a0084014803312f21f4cb2a418d85f22a7a08ac0ef01cd01f60c78115171a03b40808115172a10c403e80890e3a087418c846108e60f1469e89af2b0209fc1408a9b25e22df208ac18f01da01f408080a106d204541e1834b186e19941998465173a2e24552842f0856097c3a3871d05062874576866b06621d0c56583ad1d9608a208ac18f01da01f41028217022a063423141158cba10c43a88369014200d40148227078a151464893bb05260c641a783a3023e25e438e854b022a09dc9b48ca084ef4f7424789631286242c4af42278cba0e0c38e822704fe118c18c834f2b0224ea113c71d08c60c6419c8993152e0a04ac0421781da01f40808217154a0ce42314217820208140c78a55173a1c74076807d014209fc10b83c508c20edc3a3842f0856287457685451696323c08d96171231085e52a827f004200a44dd80832b020c6418d8981150203a435186e2840b0da40c780ed00fa04040508205173a0cc45bc8a550e3a085c6488aa504fe089c56587430a96097c4dd846506325602113c257044e08a62a589ba844f2f1c03a8ba8842f2de45ce8a55078a0eec4dd8acb178e01d412b89150cee29ec3678ba5154908160c780ed00fa081410b821d81da01f4231421781da0eec1d28345069e0ce451d89471296253c4a98c7f1385081664893bb068a0d3c4bc894712da252c4a7871d04aa26d20c7c18f0a9203b41e3874f00fa04040508d1508c20e442188b170e660cc2100cadd148228a412d8a2083e725b423b895e831f063c03e80ed02025e145ca41a9857e2c620c7c0ed078e01f433481010142063c2a688410661063e076807d06d21d3c080818f0cd20da43a780a108e61c0439a8331289a4d220c7cd15162d06361a78946822b09fc1408a9681db040404480a108e611c458880ed1556045458286690cc6085c57e8b01133a0eac23b8af10e6a4e0c3378acf14620fc41408846822b02240768aab0e520d740808b1118de11c468b8b090fa60eb457c81150f822b3c1f8818d15ea174429d854513f60e644ce87c32ade0dc43698ca910b2173c68d418d98de02240808b1101da2aac3948d1716120eb43e98af9022a1f0456783f10eda06340c782a5043a1b4c0ae8d1b083e32c44c6418f831a02245848c6f01da2aac3948d17075a1f4c57c80a113f6152c578847715fa1974654848712161e943ae418d98de022403e8b090fa62be408a947b15e2146c30041318376437a08ac08918de2c243e98af901da2aac3948101162216a42e285cd15ea27ec08a899d01122c241ae83ad02622b3c0c688bd122e55da0c6c0891612046c3a38c6f1a2e04045888533090e2c0476586cb045104c608d808916121d1c6378d1702022c4423984710efa4e0c21b96a10d72)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x30e42cd877115ce04aa08dc0ad2bae01ec3988c6f1906046c693822913b607aa08dccb9193d03fe03d854d01fe046c09a86a90d4a07aa09ac0ad020202241a1899a823703fc03d84b7094a046c39887330d69046e09a80ff00f60f3405984b7094a153c2a3811b005f044425a84ad1a4e1184a8284630ba600bc12d94f304df5dec134c48d09263eaa09ac07b0a9a31bc04487310a9e283c69382290cd204aa07fc07b0a9a02cc137828701fe0a4413440ff80f6153403e874f08e611c408880ff0e320ccc3988134852301ec3a78089042a0a4419981ea850f1d3c056847308e2029460783190686327c04487310e3109be03d854d00fa02cc05687110e0209a46938089026a266c07f8343066509a603d854f0a9a31bc05980ad01fe08a433483332bae04aa114cc6f015a0cc40d487d103d657a464140b3816608a2129c12b046b15240f5422987ce01ea059c07b015a01f40598211820202244cd834f172102ce03d80b3004200cc0f982110fe61ea2108c07b096a12942a6854f0b3e1ea20f9c0ad096e1294a618a4518f613d407441e18fa20cc2059c0b303c205445f68ce083c301ec522821082371ad433486b28167008425280b300f600a40a88ced010503b693e920c80f7046c0568c6f01da1f8c1a082372bc6046c076807b18de0d0405687e3046e12dc2568463066e52bcc12822882230e1c1c882f681db01ec08d81010d421ea407685ff00f6046c08086a103c203b42cc80330b2a02b42528021181e02cc137811083c3046c08080ed0b3200cc03d86a10e7208d433589c90eee551463780ad094a0d3c3758e4f03e608441a281e10bfe18c424684931f5e08747a9421180524dfa0f9c9eb13c61f3c4e541e1989202b2076c11b18de02b4134834f01d90636178804328ed04f6166946a81db046c6378269015a084423182310ab101ee08d813d04a603b42a5853d027a0a1c08d8c6f0fc601ec3329393067101ee01084a5015a063411681f301da165408d813d18de1f8c03d8ae7016600a425686770d9e5884bba80e2831b046c09e8c6f0fc603b40f9859500f6152c29e82870a0218040f086770d9e063437687a8831b02b401080e901ce03bc352893718f6041c0c682010e3e34b419e875d1e92243c9d4837314520c8455541e1896a12b42ee81a70fc60da43c280ad0cca0d3419c80e901ce124c24781e303c203bc55692ad231244bc771827b0d4a05f461e8d6b1902483209ec11b015a12dc2568347046e0a6c33d813d19ea1b821a3c11b015a0d1c11880ad18de57a41a043478ab2046c108cc6f04220d061db8b94842302b425a8471095a0d3c231821f0bb214ec1c6839908bd01ee08d821100f6094e1348c6e80f702b4129807b0462577a129c1f3004200a404182b52cea0aec0568033116e0422108c073050e03b40f9811b015a12d401484ad0b2a14f42a5891b26fe0aec1a3866518de0ce411b821104a6180219cc39506722e744d98b4317020d0408c84870c0a04dc40793a126d2193c3d6853286731c7c1d987cf0eba2d2c19c89ba872b2c2457a899d02320ee45c18bc6868f00a448d811b015a12dc256813d0dc20d1c3f18c6e868f08dc649428782362dc41438c6e8673245c08c8895026d0a1e5bc87cf0f9a2bf45a7829b16d9096e12d8b650672287212dc25b140e16bc501425b8b6616dc59a41f5a3ce12348ee41f382360402076c1eb02360cc407680ad03ea320c1a78c6f0f9a07cc0d441f58f9e31ba09ec67b050e19c208dc25b03ea04f408d867b015a02241a38431069208421a5ca232e19096e09e811b04b50d1e04483c30cf50d161a2848f091a3eda1a2cfad09264ac218ed0e50cf5046e3b8811b063a1cec9db431d83ea04f40f5411b8236110409e834b18dd046e3a88771052204f418e811b157d0a462398471077d046e0fa813d02360a440f5411b875a1c8c64f831907220e1c09e8c6f08be046a0fac13d03ea0e541c38391193e0c641a2845f16090d160fa813d08820e5464f83910ee231bc1ee834b08a217f4734411b87221dc41a583dd25fa17142d489fb15ea046c3ae89cd121a245c5789369112a14cc2a5848f026e267218ec13d1719096e6848c6e83eb01f45c8813d815a0da40fa8431069e01f412d8395173204f43f58ac6827b0da41ca8a3b015a04f403e8a7d18fe26549e98a5084b707d403e80ad069e10c4297813d063a29f44db8b9916ea2f1c48793a9068a2b1c12d9618868b02b41a784310fd50c7605681f5069e10c4297813d06d2349c148871b0e7a03b4b4f83e1063a11dc1ea83d314de55dc1dc83ed146d0c765578b1d14ca096c1f68a0483eb0da40568345011255c46938291072a4bf438d873d03fe03b464183b308360f5c1f28aaf163a2a241f489cf03ea0c7453283470d4a1bbc35c86cb16420a0c87e431d863a299c97443e993b6263c53243e587ae0ecc38d8477184e0f4a1ebc73d07ca11dc55783f907f60f5c53243e587a60fe41fd8a6f07af276c1eb43e195a211dc56d43d7939e11dc4ec434586d20d141ca8088868b0f5c1b48afd08ee0d1457843d786d231bc30f8d2705221ce4310847716321f6459443958e72349a1a2c291011108561b4821501110bde64f831908c90a6e056834f03e708dc23140ed85362ca2056c975015a0bdc0f9895f12ea0da4076873b1a4e) (q (ReplayFast.packedGroup 6 0x2dca153c021054d106e010948c882f00842e1440980423802203c0212dad10160108a16880300843b943ff8042559a1fec02129a90fee01094b087f3008498e42678042099a1fbc021097d00de010803687cf0f9c8ad43e98cfe022c02082d32aca284c3fb87f92fc65d021f3c2bf06f60ef41a383e900ce5a144428e6322d60fd402083e722c90fd64428e6322ae0f948ac43e78cfe022c268930b07ce58021f4cf4f1eb604e6268846b027260647a543e7942636d43fb41399cc60104a3e930b0ffe1fdc47a94e30272184c9de8f56868f0d1c1bd41058c7e0ad4986968b13720414aec43e5aeee23bc6e743e1ac920bac77643d78072536c56f43d5a332465a1e9c2b52e2e0394b1943cd85b218e4b5d91132aae53ea1e2c027171d0efe15680d305b21bb431c953d06a60a8c988431580421b9c26382a709760c521dec3651fe50ede15d934501090eb6983944886cb0d941c3834e872b179c7578a8d09d90e460a882a4870f1314a0e437b891a457a1b9cdcf0f2217b45af4371903e4fb21b2d15f091a45820f4c0212c5613a4a7f9447012238040f483a1052105ae010944709960a9c0b595da86c3157c2f0858c869f0afc7a6434da98a45d21a5d4c523350d1e15f8f4d298a45a21a0c63f1c810a46010868509960a9c37384e90122380414884bb0cae24ccaf79452867b1d4cb8d433b969a006427480cf0dd60d5405784a92b790ce634286ed09d25f4cade865705210cd616d954e86670b6c38a4331886255a212dc25b22d50c86a6d889c84a7094cb5d42b389960b6c27a82af2d7618e434482b2862b0b7caab42f78bda481a15fc49122c10ace9e18272853f062c9b5429b8f1a17b455884ec8523008434284e90126131c9e4945480a7008402995cf098a024418384e9097e131402994d325e61deca5742878a3e501a12dd78922c109560708ba684a713a437386851c160c1c9e086e0847b0644430423581a20302118c36106c61f92114c885217908960dd84e10302524a093c1a32a9e02442b6811f804203cc02794d702de53d40f68d7d023e049ca3982670211086633d86cd0ced08563e587cf183508461b8925b09263e1a101c06509ba52ec0029494840354d41e441ff804206642b680f329f653d455e933b0992013ca6a85a32a2e172c1108d7d2f9a07b20fac4c7265907ce44291a083d754bc11341e1804210dc70087c083870ef4136969c838303945fa80e8835334acb464169804241acc2483dc82870ec445793848273022c72495ac826b05e4095d43f1db104a69bf805b2925046e08d8179132d046e4d890de82331fdcab2411181a6493a080c2d11cf103fe0c282d5013902ce1b3930e815b19fc72186968143061c67b40898eaa1542010c021014101f633086da80f71004101403580ca234a010c021006900cebc4922a805f0e3c1cd845e805321e473e4021816601ec014854f006601f40108a5900f500a6019807b0e621d3c07f8b170eee00a403e9783005e02b4010808904de04040958231043e096c29f810a820309bcbc1807d005e01ec056866f0cd2198c080821f04b614fc0ff83310b6606a2080c101047a151c12d410183e202b410c81290202269459a8ad716a628f45b28075076a1d3408c813906be108c14093128203179c0a181c30fa226ec5a58b8900ea0f12044c07b015a12d425681690bb214fc10f812b0cd20222014c07b004200a408080830cde19b4088823500f5044603d802100520404041866f015a00bc398874f01fe2c5c3bb876703e201f415a8c6f0256087cb3a8bac8203055c01740ff805e01ec0568c9f069603440ab831906d20e4c1c884b7004200a425680830cce1b6c18a8e27153502ce03d80350e6200bc05684b7095a349c1c8839306d2327c1a59365063203443018667061a1b7a03ec07b006a1cc401780ad004200a41158225045a31bc03e866d0cd2020c095834b1a4d01f6637802f015a08b41098225045601ec01a8731096a008401484ad00fa020c1a58d270bb209bc12d853f011306a40f08c8280fb31bc03d8731096a12b4337812b1a4e0e44ab485d50a7e07aa01ac089096a00bc056822b043e08dc118807b0e9e00a4256807d02022d8450c843103820d9414f853f104e2d1c2ea85b104dd00be03d80ad00fa084407f80b300f602b40108029095a046c01a83c71926541423180c90692020c070802f0222553c3d44111804200cc09a402f806a02b40598463069e0d2403d8473078e11841cb8c93095a12dc39881111a4e1b8432d867502361524083853f005e0cca01ac0b3023601ec39884b7094a07cc01a8771042a1ac4148859b0f3d00d60f9807b01fe31bc010802903ea19bc041807b18de07cc0fa866f0cc600d20fac25300f500d60f980350166046c010827500f61cc407f874f015a11cc238867506d21c643bb81f5190608a415f82b30a86166430085a906f62c7451a833504aa0c8419d833c83eb01ec0f980b3023631bc25a84ad0a92041c2cd853f0ba60804137825b0f5200d40108275015a1294a1586ed03ea039c19e87ad017a3d24588832114a907ce05980ff18de01ec01080290cda19a40418287025615240f942878e62283c69341f398de04ac2cc802100661ea409ac1f3021d046e637807b015a575c09a811b0d5219a43d48c3b0b3204aa09acc6f0a92) (ReplayFast.packedGroup 6 0x23423582c705e227f425f8cd912b258c4402880b04b2185c30d82510e9224e410b8855002e5cb43b7968f06c613ca302d4eb2341180e2d084910a362dbc301954f0582068c33f84c909a211acaae85df0c0a13b230fc2e11cb1180e04789f50c0518164518939042e15745064603a0de532c7a0458393ea49621dbc02100720edc2c1848d016a1324048851b009e068c4d684eb083e487c75594d28b0700841db8583091a180ca7998068c0704e4a7585a1016a0d9c98785cf900622842e5c22724451686a7592208b070edc19a8073016a039c99d4545af1203ba28cd805110a487a25dc1a327dd12b65f684ba876f0edc25694eb243d12b61db909f095a03ba25dc4bb01dd141e1b29207089a47da1fcc7cb18310ede19a89ad0272124424683b70be617a495288851f850ede1db83f9086622148fc4433a9d63e121fcd611115220cca1e8f75086642521dbc3b729d65bc47d143b79e722214860425f8f3a14620adc25f28d102ce2f99222804304e42e585a101660edc2c183f90a0e173c2e180390042407c2a290148043124437584d11c323c54010815b05d65b2c98745cf80ca384c7ef45078b9e404a1fcc13901660edc2c185a107f217bc8119611114624e428390148bb7184c68243f981660edc801415b809a573c1fc847b02b51746246903b1c5e3004c0180ac88e711cc01a45c5a84e26e40adc4e50dbe52bc32c865f0f76056c2ab85c50ab5172e05983b71f9a172c05983b70ba2034c80945d18b42160c05983b70b9e04e207bc4e900ce034c01c857303ba2b7c54180f68b9f134478590148b9b124478845cb81660edc2488f148b87123480b45b789223c5a2d0c0b3076e40722c1c0b3076e408207bd59f061252240ad90e50a7203dc09643b78a7a0e1c2c18139076e168424685b72411166e2cd84a72c8116de26885af85a21e542f7963b11462bbc49c93e88b4312348d0459b832e03cca7d8bb28b3312342688f0b2411165e02380cb00ce2d5456682eb034e0c9463882088b2b4394a724587a39a2fb48454585a0ce2fb487645838afa0e1c29e457d891a487a2b5c48d254d154606c8eac876f14f409c8551247a15a48d38039098a2ccc309856b23fe03641db456b80ca0244163982f1d423a9491d80ad309a48fa2a8c53d0ad2131459995f32136011c06580670aa115a6246921a8aa32d4403f86610cd615046098487180d1516bcf94ef2c0d14f624684912a163dd2283c2d12e5d1416183833c8a071e5456444f181e653d41fe44bf93fa0bc442744bbaf123f12256d789248d109696f978921ad0a9609782a4816702cc212848d095912de00e9520896b5c4c17b44ada98a53cc80b44a5a9e6400a24bc48d207511c6272840108dd0a9628082a488cb195c72f436588925db2059c48d06ca02ca21ac5ef08a258ec45388a910aa20cc10581a715be0bac313968e877b1834338436582720ef41b294c5202d0d96a6286e70d0a00e41b2843508ca42948fb8065031211c492a849591a611ce32094f10a521404097982888e3132c20d910b240e3b640d594a5040911be27295bd26420fda232c43500721b9c342836509965314232920908920b0c0c486e708c62d8a232c5ef210646f40c484d9239a106ca3090ec88c3124478d40b3891a1094a629017027202cc21a85ef298a58449104435a98a486a059d4c5114222a4419921b23f217bc40194c5086602ccc2090948867011c26580cb00ce576c03f8177025e083c2249208816702cc8604425891a0ef61de8491297e3c6a1ebc4911e410ef6a1e980886f7019c9bf891b055600e4b5f83d686cb13a4ade959a869f17cc903434d854a27445c54347811e549a18ecb8730850bde34284e52e72546c36f87b70f76195c52387190ebe0c7209cc13922c10706273806700720a5415e82ab064a536c17581c1018504e61bd981902720bdc1bd834f077a0d9401c804d0dd60aecbc995cf298a301437582bb01a60134a0e851f02a24dfc251802500d201ac527810f02ee02743fb880320e64c3c17586e130b60b9c1a84021809a573c15d86eb166626e433a867b0946147428786590cae18343b2871900420e8c18087b90dc10bde1bd9819068e0dec1a78885077a45948a683e922d50afe2f696a682730d3409c9075077a0afc7a7837b298a45d41b280e5020a453c02082d3110a0bdc9d64139869a0d941bd82bf027203940828f4c87eb069c17593f882730dec4fa813887cf550c2ce413987ce0ef41a6836501ca04e41bd84d1057e0fd4211c04d2836147cc0b815109de58cc25184a9281a01a4035866b0cc2043cade89c119e10fd67a58f5d00824c2a1f3c34d06ca039409c837b057e00e4a5f941b302e3d6473684a3095213bcb1980690cd6439433089c087af53741eb42f785ee45ca1a6c2bf1e9a019cb42837b057e04e47a680390697019c02684e9012650740a8851f302e246c9bf84a9055619ac330866d2b7a27042ab83a30c16049209cd15b077a0f9c1a5916b06f60afc09c8885069a1a3c1b280e507ea5a2c15a863f299a1534b8c434da8fa0fa43fb8ccd20f50d2e1bd82bf06960d347a7434b877a0f9c1b280e506f60afc1a58f4d1cc6531483e8cc7052a58ca1a5c34b1eb500860108c3088430084634441f804215aa091c02102450a260108288824b0084092441d8042))) (q (ReplayFast.packedGroup 6 0x51f4a24869321e91ac62f0806509a20b3498584ed0d4201044508803289243e4349c51f2ce1174e00b901284ef005c349901c839f1394026806502ae17f4a848681094e1edc25e85d3034e073c0ea82770a522394a818765100e156c448847b1d02122a349c2550d261ac218dc5d50ab21d7c18d46b1802e405c353d4c520411a4e34982548d474bec01b43f580ca200c44780b907ea540a349c01709a21a4c80b868f18f21a862f684ed11464f942ed8c408d27005c812447d894e15bc9e28b3284ab0954248847d1f0a193ea5f8f8c88fb12447bd825509221a4c35084d109da17b443c8017016a038c7e386e712e611c47b298470c9d11c63738685098618dc4c3847d09021cec00f846508e23efa350c8a30ff251f47af46938922095400b8f1b297e3c8a33bd427147d0956268825502ee124433b86931f161a7e3308f608d270954248867702ee1344166809d0ff2228cbd184ec8d03509ca264677802e02d40718f171e260b1c790868f05d23c643ca8b0284ab60243478017016a124433b813900a21a047c58f61030e0b4c17182548d03134416693191ef519de00b80b501c6134433b86811f163d841699565302e1ffc90386132e151a0626882cd0cc6559402087f72616200c2ef9503034e2e4a331cf69302e198c7b746779e423c4c78b82c7302e3c9c331c61327c919860208605857e481a2d6c88f00ca11ac2d685b1037a38f4302848a8cbb005c78a46558b46513c39d850d0f3653ec38c803108c919463dd86e08c9f123424884d1114613b42f68fa48c83157c2f08b5f2c3d18f69b88f748c4f195c34586108c4b03349a0428d851a42ea135c0d7266e501413592f28c4317bc09c460381ae180a302c68119bd180e17093368b9f381c7de94571e6516de06b93408a07179c92043ada6e23dea1b1c0650759005e28197050a06123424880970b6e005c09c84d12a9e0b5c4fa81a30a3626b41b181512eb212ea2dbc1a30992013c2ff96570a36053449285532f82249a2d0cabd01e615b40d1933b099251e22ccca6d0271165e264856bacae2b8c4d596fe8ad3064ca314545858e0b0c90844adacd239640bb82c1095914f69e1810c8a330acc3d14503812e01440ce853d01ae13ce6368149184510b6a3782bd1fd510968fc80ef21210e86b1493d0856713941594359a6e23dfa146d471253509c627397fe82b7139c0ad40518042606402841f7a98a0b94c214051804207dc2e1827100a22b04c054271885a04e42128ac1092e2b042cc405181b2240c25484a3055a0b5c02886eb07420d64ade930d004e01a41468270895b22a441988a710aa13a42cb4497891a47e2216cac10ad11096560848d2c1a487a1d0c2b505ae1bac06c8352856715c434683f683ef008409c83a103ee0acc2e1901d0bde408cb0888a315de016431f84830a02164480a42fb8a0637342c842b382722b04159808d00ca15a42f78e13095a584445188a1042e200c2ae9503034e1234aa590fe85671344235909b21425bec15982fb05ae318c83442fba1221344785909285670acc84a84d10bde5844454883311462bbc23596fb0bde124c79481971c9e129caa581a71e5e06242c882a504110ace26882b31e1642942478f2c8567123485841f78742008415984f300420e84159902100420e8415981390c72125c21281f7056a408c21682d90dda0bea216d841202507de31c80e10b4261042db82d90dda0abca9e835300aa10b40fb8316884b12347e842fbacc20a8cb4a42b3958212442b48139056615ac17d848d217e61042a8925685f712347d042b382724d0415980d905f612341b3909530824c3c40188a11b9e481a17dc639290217bc268846b091a43041b3930f100a0bec0cb912a85674d0415980e6874300841d084253032173a212c02107421094279c1132041096683282591e49109601085c3074304e41d0842515821a3c24884f30a8a5c7c7ba44f38a321a3c26880ef09e512b62469220884b2b042488425095a5c7c7d04425891a10921d0cac107421a3c30185452435180e246929e8743124456083a12682032c7bd43a187424a722e7c68f0b42151480b45a1891a410228cc0d31f01140e3ca90790a0513ce92c8f0b24f510969a080cb1ee90bee577948102ee0d1c2b0867d0b1a1e1417d43a1816a109407741e587420e6c0f28a82862b13a434286e7067256f418a4021802e0084246843393ea405a1f0c4e707c10966a62904082b717e42b38a77098e0fdc263825f02b5005e010801704b212344d694eb02720194c17921c86c73e7c7c88f4106c610ca25fc74f0cde199c4e090e48523146c0a8813f1bee5f0429d94c30aad096612c848d05210edebf69094852353ac14843638bd213b45a497108523553c99d868f05c2033c84a425984b202d4248848d0a32146c4d6954f03464cec0278ea701ce054409f97c130aa14ec2ab425984b200e424894eb05223b6c7d0959b217d0a46a758251212907a606581e884b312444d6954f03464cec027851b099200e412c8151293a04fc25d8df72f8200c429d95510aae16943ac874f0ebe19b4333861125ed096612c8ea7019e3cda12cc039022a039c128c6850dce0a4427495bc802f0edc010848d29d604e430185a1002e173c76c40178b4218142488f75002e0364b1590fe802f15ec8fc867f00ca) (q (ReplayFast.packedGroup 6 0x1e400b81f304b24174a6283d684b301e400b86a7002e173400b825913fa200c24888a11b9e3c9a12cc017092209620f9c0170d1e07cc82f85d11fad07ce00b8fcd09a20b1c235808d00ca07cc33f931f100a200c49c88a10d320e0cb0841f3802e408a0e7c04d098213a4049847f0902148c315851281ef0b3407f964b238101e607b81cf00f207cc1508017214a3a2c18a84248543005c2689095054204e4c04833f28fa1fe445180b3816613b219fc039062a39dc8e7833f06f6161a19fc5e92c3a4c2c4518005103a504ca4f8584854317fcc04815727ea3a3c21641f381ee47e403c81cf01ee602426881f32436134400b8a1f0272061c8d08435244507ce85d908328fa1fe44519553218503de4fa81cf00f203dc0f984ab052f124432741f380f2073c07b887903e6531414b834b21ad0a5e26880f7052e0b14a3e87f911460a84176d31902710a86a6297e521ae554c86e4297a98a21e41a5908c83e701e40e780f709a207cc14b82a1092251f43fc88a310f213b42f68fc7098618dc238801b09010a8626882ed027217bc0c382a085db21e417685ed211e47cc8fa8e89012661648be8c450d0a1b9c51f84c30ae2007c28e846508dd0bb613284d109da5a9c45181810ff2026c160871523de29b487a429780f2073c07b81f309a217842af8297027212440c382a1058a142c2808a3f1efd0a8613296a683e721e42488fbb1c0e3ccc34286e7147e130c31b8987012613a40f94297852e0a84a3e42978bc21344132961f2d4e228c0c087f901360b0438a983d21e9099601d811ba97e3daa07bc01709a2099414b82ed067e04e41f391b7215649b4020834f009a03dc08d96a687cf134414b833f0272061c3308e8b0696420219fd7e521561b3484042ed852e3a2c1a590ab21025594150c7f92d550a5e14b81390536134424881870d3d0a5e14b829b89223e2a14bc2972aca0b4c3fc88a31ee20a6c903429789a23d8401d80570a3e0534323920721d209de0c082be84cb1344166826504ee01049858297027200e498c85f30696436214bd7e521365f9416684d10d42428a13bc2cd09a209dc09c803926320d2c8444277859a1344bf290890d42423a132c265092201047bd93a51f0509962488f5e839f008403c8017039e3f4470f8e23085a11820f9c4010902509c00f8464839f008400b84910cba5f947e64145802e400a03cc1cf00f2221419f81f310f2099413b8eb724aa495c204811d240e04e41509767028a439213bc265110a02d400b82770272039490f84c7052e0104162949507ea4a9420d912c852f47348e984090bf217cc4b2427784ca221400b84d1243e1a14373829728fa1fdc13b921c852f348c8e6840905be29ca132c06504ca60bc09c4265910a005c90f86e72446221469185ff0bce0b7c6b741f3839e01e444291f904ca0cfc03c81cf110a558c34780b5002e13440f9813901ca0a5c02080b326150a5e8e685f923a617cc1748bd283e70cfc03c81cf03e651f43fb88032a06069c5714265867e01e40e788852ac602d42d482971d163adc8d895650fee200ca81979f034e5ac409c856d032a5654587962902ae17fc13289f6852f2214032808d0d721344235982f027217fc0f9947d00821ffc3fb930b10aa200c44782310172540ca2482ed05de069c2d8848b0e9616b414b8329088211144fb8195222d0cfe03c81cf002e221480b427789ca0194401888f0172540c17581a70dbe4fcc9cd41cf839e01e212ad2f707cd073e4fa980880f3073c13b82552436531403c926f236e0b4c02095650fee1344745847d24da481c9d685df0be60cfc0ab813888fb481c2f393ac80f3531403c923c87eb17cc9d64079a34e51f43fb880309a2019405c82eb1d46540c0d38041009a005c98585df092a1394bad95cf067e0fd40a3815700f21eecc30433f9006540c0d3975b09ca019405c82eb009a573c1fa833f0f761edc287847d284e4f1422a86b2892b48ec00b94c51802469c020850327590cfe4dc97eb0d61073e0e7827704aa0cfc24a91b124aa13940208eb71d16019426886cb24ae1a1437385990fee200c44780b92a060bac0d386df0c96122c29484b48b333944aa3859922151b2e26886cc892b531426886cb2372481c2f695910929171637086df0f6e195c2e246cb89a21b2c366d5650ff2228caa992068d9702d400b84d1240e17b43c684ed114622845778803283a108cb669503094e039487481a727f90cfe0e7827704aa0cfc8fc469383165ed219fc33f095753149014495a96647da19fc5e1016a005c19f804105a64eb219fc51f0846039490396710f1a43a40c08640839f095413b8495039e468435e9222839f1a4c43c804d298a02d400b84d1067e0bac98788050ff251f474291ef2b9e5074c0b8423095618ac0e780e4867f02d400b833f01ca108a19fd4c5067e492435ec2c500821ad62f693ac867f21e402694c51d0a47bcae785fd067d1a4e26882cd263204e40ab86a10d26177c9fa804d235e51f43fb88032a06069c9228eb109ca573c1fa87bb0f6e11f434084550c561ace32b861121ca009c52f46b1809a26e423f855b0cbe60d219fd41d302e476c251833e8d274c2c02091ae892b09dc12a84952c3e228c3fc947d234112562d480650d2604e40c384948d271ac4a6280652c3e228c45087f91006) (ReplayFast.packedGroup 6 0x48221dbc05109a2482491182c92cb6554a1bdc5470a9a13fa0f9c2c92425014602883b706f501460f981f100a10fd6b8983a2875b0b643748685031e1bfc38495bd0f4630720f9c48d03e60edc1d643e98bc25c221d6c49106f6005c80e83ad004218fc02c8139002e134478a82b502ae020c5c383e920490eb6010811307590fa616086a087cf17f43db942887c31584ba943d7b03200821dfc2b50096055c25b8924876f4db401043ad802e40821c1c0dd077d0dee00b85c286b3044c010434f8c722e1a1a5c01d2ba90cfe7cb80d321690a6e263851b29f215aa146c43d2b3d08a68858f85293e494a08dd47d23f102ce18c8dc10bfe131c0ca856d0caa5552010c491004101e618c8dc12861008603c80b30042005c9b88f148167123405940ff81aa52d2059c491016608a48d0828d01fe0a6c08d8017298a01348f6820321ea605c28f815101e6043c908969d077647d43d48791089a35441738d66853702cc03c8229234203fc08d80d3298a423207fc28d234e0a6c07f919e853713444bf4297830e08c2146c8851ebd08c603281f10b5211ca114c079016604e4248975481671244059807904520104268823105820b4c146813917720b4c7bd94c524790a361b5937106b237e4a0c427782965132118c0b300f208c411484d104ee4c6414694c51ef50a367bd804101361fdc4019503034e4c3c175836b051a0a6c3759367052d0a6e91f804101361ffc47a981b24790a36020809b0fee200cbcf923a84ef08c403c822904ee01e409c937100821ad47c14277875a04e2132d3f10dbd02ce2488079046208a490d80b32fae010404d87f710064c3c17582770c7a04e4bcf81870ffa231441887ff11561bb4911921d09ca546c3d58265241109de31e81390082026c3fc88a30b964882059d21f09a255943fc88a30c7a02cc09c4231892208c4114828d00f209dc14d804109a2061c06982bf1f050aa627382a905720c8214dd80d00f10a3603c822904620a3413b429789ca0134ae785c4851b426c02084d1030e0afc8514277827252fc9b8836b2dca50c4146827683831bac0e0428d86d650c49b8828d052e37e4a2b42979f8a55943fc88a32c3e3f02146c3e91efd09de7dd85cf2aca1fe44518fbf2c2108c6118807884cb17bc62c8791089a08143ef820f022e30aa118c491076d08a611482d309225f5ca9f88851efd08a64fa8229027208c4020809b0fee200ca81949507ea069c55e912c846308a409c80790082026c3fc88a309a21244bef8f7501a6430a114c2312a7e08a403c423180f21244118822884ab1bac18c8dc105760134bc98dc48463130418c8dc1008217fc9de85170c7618ac04492f7279a16740bb80990ffe23d411882d32f7908c63c2861326e21a747bf4229892218f20e0c307067a515a03dceaf05d659343d5951a80f3123403d80790ba505162d396aa80f3051403d8079038208a411884911f1d08c68dd9271008213441188139030e1812118d27123760104268851f2ce2481c13b9114845301ec03c8583038301ec11481c109223d820e0c07b038208a40a2829707d20a6a114c07b233a05140e0807b298a480c1f491fe838327d40a2d1f900f70d2c0a2807b28fa1fe4451833f2c221fdc40189fd04aa01e414681c110f208a490f90950126056c90e422990f2177ca3e87f91146587409c815727ea0d3c84a41c1828a01ec12a833f06960a34a3e87f9114658442ef82c509a21fdc40189fd0ffe23fc42a88f5011601e400b846b0d1e19fcad694e32e5a1574309823104ca08a495290c300ce139c53b81c126fd08a62ef815721864fd4a388ed504520d3e0689405052a0af4155932f13da0d3a118c07b028a0b14a3e87ff11ea0cfca71861b0c2e5cb423587f7011656b43b584d111fe19fcad7868f04aa0d2c3fc88a32c22010440189fd002e58742f385ab0ac604e42448231120a243435b82e921860344a028bd90cde2f6a146d47d0ff2228cb0882c509a21fdc40189fd051a04e498c921a851b0dec1468dcf254a51c4861437b8bc2179c950434f85d608d21a5c25530110cfe12a807924410a861b380b884ab051403d825505422214150947d058a1ffc47a84912fea54fc7bf42a1a8fa0b1426887f7100627f415094c5067e48f498c8139298a0134a20909e867f0b14c0e947c85430a842488f7b28fa1fe44518dcf297e3f1a150c49107d23dea132c6ef0fae1f24194939f0d7d09560a2807b00f251f43ff88f5058a12440208265110a0954a9f8fc484ab383c70684c109a24c2c2ef8517277a184c31d862b04a9099691f84d128fa1fe44519553249501ee03d91a081ef527c2638a1f0ad501ee0a28079235a01ec4fa84d101ee04e42488265298a47b48d5931884cb09945dc8f68842f061cb5340f781ee5f94248811a81ef124408d94c5211a47b44fe88031142373c8fa407b93ea19fc24882cd09a201ec10b813926323da403382a123d65074c0b851f26fe054407b84a70cda155c2ad87f90b8e0f82150c2cd3006581210bc07b2fca124416684d10cc501ee03d82cd21120f94847407b8cfe0b3404584d100ca27f41788959100a202cb188e310ff224e410b885509da0274b96876f064e49e43e4872500f509663ca8717144d05160f989f5028a07ce00b9016828b05142488021002e5f9478a4145828a)))) (q (q (ReplayFast.packedGroup 6 0x291c4999403069911162028594883f005c051825d02a2107cb9c8e9b0263024434284cb09ca0fdc37395bd0566291c09889330b821464a01875f0aad107e12e96f1002e107c84c44359d5220ba20fc25d0146132c72b80170afa03b49198017241a132c72b843522c50976014850280fb1b9c34283f7083e1dd43bd807d0d5904c637386850566291c29186ac814700a40518131002e426474d825083d3011c9cb809100ce10140f44131802e3f5471583148147005c8fe80a3016a04c412e8fdd2d2e066c2b684c7002e17fcabd85a30f3653ec0188a010d52119474f89e484bb04c4a9f8029002e3c7c24790388263527c051c0290262028ca9f83bc8263131c00b868507fe024480d40a3802e03dc051920d058645548f190f123d205ec2f584d8814703dc00b8131016a463489e81ab014504c605a80f7002e0474051c1e706b2118c5de8ce901ca028c0528290823b06d409840298b5a047401483bf04b90dee25784570dc1047600b811d08e616b412e80290bfe055c9fa86e7098e025c74d8445241a0b7ca1592e10c5218d4a27879b13ca1c642ad866d06f608ac91c844b1ac5111626395b31fc500a601485ad04ba005c442921884fb516c18a40298b5a097413e80170086025c1e98029012e455418a9087292a527c878427d823a09342d6825d012e005c373827d22c6025c0728017241a1124222427dafce0c5208ec5ad04ba005c08e888524a1047600b85ad00e609f412e811d22e216c41df91b48b63005c2d6825d00e609f408e9171049a03da08ecebb098e1a1408e83ff24ce16c48da863928b650ac85482c119b916c634284c7023a0ffc9338097049a0c54854806528d60b3c90643cf8dce1a1427495bd2d7e0e8c3b2815304f60dd41e741c7838e08f22d6d4bf077b005c90c82f7802e5c1a14bca6d221d097600b825d23f900a63478df30051097614b825d0afa005c1de806905ee0dfe164920c85ef1b9c00b85ad0b621fdc401930f05d63a6c19e87f710064c3c17586e705ee0dfa2d8c09d031648321bfc0170ffa23141bf45ad82a2531400b90b9210e572431c82b50b921ffc869920d06da21ec22587910b57062c20943bd852e0ef21fac8032a06069c98782eb00ca137444786e70d0a139436f951b0c9619643dd848b123614a41fa42aba302528494942978afa0974a3e87fd118a1fdc4018041049a0aac14b45a781e60644a3242ab8dce1a1400b90991d3e3a6c032930f2a060bac0d382ab00d20bdc1bfd23924661a4c90642ab9d363a7c84c804926fe0aac2d39233044a440c9fe83d7095e18341bf429784ba51f43fb88030092054404b80e500fe01a42be86e7002e426474f8e9b22c64c3c14b82eb05ee48ca2d3d7390bfa13940a882ab06fe195c333855b0ab2148429c871921ca15c4216c1d51225097612e8067077b005cb4291a484bb0b14a3e87ff107203c6024809300ce1014373868509d256f4216815126fe166448d82ab01e21b7ca8d80c90cce10f4b4d86010ab103c6033891b2dde012404984050dce1a1427495bd017a5374078971304860492078c041049a012404980670dce1a1427495bd2dde4dfc48d829526060974309836d01e21b7ca8d80c90c1a10f435140f180ce246c0248093080a02f4a6e80f12e26589c01b853f07791666024809300ce1014b81806726fe5afc872458780ce0ad402582932911161687294888b07005c8fe4513883617f40e585128afb005c918457988a217c410545238f46500c381944c8a27139437384a7097a244c2ea84550f6e14d48728a470cea19ec285c6592d5d07262f19058838b05d40b981c50426072487294048a07005c80d416b819605aa27ec041292912d601d8224895701047289102892f3944aa390de892b019400b94a11db244f2248ca3b2a351226a408e5326810dc60d5837088e70b148d244358bca136220fc5790c1e13f401b43d7812a03cc01b437faf221b7a1acd20d0a0e5d148b842898996396212cc19f029a016426085252f822c2c2ff83852796107c6ac401787ae005a114d32704b106e60c08f3e802f124424680171ee90146144889c802f0084c0c801704520144246802106b201440dc848d09a2488c34797df11461fe41bf809c884b18fc5e84359830e0d6200bc0213032005c24b43b7830a47da00bc1b90d1e00840258017056a10940a483b70c7e2cdc04143b78042052415a84b7009624941db44258042005c1e94359830a05e40bb815104da49dca4f911684db147c5278435137209b425b431d8c7e0c72114d371027106e601098190afa008423981b900e6014401083590af64efc21291f7091a12540bf8228884b00841ac842502ee0ad49f7442580420d649df848903710d661ac81b900a212342128495891a47e4244c48d00a2008490482c92e2e0274a229094884b109490d447da5da1b820dcc3d7037215f4010847385b20ab4bd344718a364e62237c18b23ed06e61eb81b8886b147c0a8810c8373123490f848d086a21e40dc9221016a008431c84c7056a005c3738685183e5504356879b0f3a4bdc38c8c8508c30dec1df80e486f70214b31837a837300840dc92591d6e516c85241b98042005c0dc9717218106e615a863903721b9ca2d90b12186112c1df80e5088b118c5fc4435891a47e41dbc48d243601441db84258316) (q (ReplayFast.packedGroup 6 0x27840c980e685db013c0cb893684ef07e40a141e9887a55a203dc07b067107863c88205089a069cbf9840e831f06d40c2834c82d718bc5d540f1a8765d9203dc07b01e2008cb7b40f1804652fc90b40a18bfa09da03ec05d014101ee19c802323461a3c43c807b01e2562418481e9019613a4a7f804702d6132c03380930d0a1b9cade94e503c2543c03e40f180f6106c3478879031e51f416287ff10720c54078418f80f6063c09c82ed0d1e21e418a831a831f01ec34286e7031d115e4429046888b034c8fd431b8046034c814831b0ffe20e415580f086374974ace902885db008ca629216852320bc416881d10065692098c4d7036a17a42dd407b8672008c84b868f10f20bb403d84cb01221a14272840907ee15bc0a8813080f71114011807b02720bb4a7986e708ae118c91494f30a0e107c905831b02ee0a4218dc31b033632aa22bc445004601ec914920b0272115c0c4922688af17a40da84d7167a20c445284ec888b008c17694f323f50c6e0da8b3d105a27e488042ed8046468c011909700460bb4155807b01ca0b7c18d429180920a4218dc6e717b10bb6011807b05da04e415d831b203211149c08408888b01049d6841f8be617a496142ed80f6106c011922700460c6c26b82ec8837008c80c43f588925b721e6c885244d0aae15590188637468c18d901880f737b403d437185925eda1b1d20724ca5edc93340f783165a9a03dc0f700f50d8673291b3059246fa03dc07b0673008c912407b8046468c01194c526e2489c80c83391cca57243fc88a30ffe22ac42a86e706c2429c85990cf0bda554c267807a86c33994ae483610d7a48ba1b0c7fd118a1a3c43c8eb923ee481c2f697b70f22497cb66851322190ce685b91c7250e493c35e928e86670b149d6431b859e482a155c2c523f50a9e26984d7219109760c1890884a74c9c1b041e180ce0124222418f8092024c2748067156656f420291091fd500a63a0867a8047008c0148333002e486400b8023005253ccb8340b38672094a011c0b3002e008c01482d9055e18e45c3864520724dfc2478f1e816702cc011802905b2191400b86850c7213d41578b87098e094c9bf82a6816702cc00b920d0046063c05984e5002e4834014802305b2191437486850c7213d4afe82af098e5b5490c958d0fee19ec401836f08f9063e01486e90d0a1394ade818f0c8a005c0f0831b03161fdcac6809900763e6a059c02304ba005c906802905b2191437486850c7213d415797a12aae131c88996d505561fdc40180b32a064c3c0d382eb092205d2155d58d2431097601486450dd2005c34282af26e2078412e819107990976032801704ba448c7cd84b525250976032801700860974112826e83c313d49b884c703c102cea81811d002e12548c640238a0652fc00b8023005202cc1de42a7a172123c79841e1a522123c7d940b381a64262011d4bf0166005c906802303c25b5401486e92da6106c3fb88032a064c3c0d382eb054e13942b9951b1476275a153c0172daa106c3fb880300ca0aac15392330086019426e80170142458a153d18b29424b220f0d4bf0052005c90c93712e0d02ce00b84c7004615b415381e11faa0194342809507fe414c90680290dd202cc7fe94a1036a202441890590bd611341a6820d02ee04bcbd98abd1afa5a746fb434d8bd65b62059c0171c5a02cc01441e180460784263856d054e0fd20f0c1e10046005c906834d030a4554a9f8abd059e46040d395232b910d36a9f806503c2008c04a8685098e15b41fb84cf07fe005c906834d059e478c8e49155008633da1a6c023002e0d34bc787f683c3008c0f087f7002e5b4c9068a572b92005ca5991c883c3131c2b682a70052005c0f08e4701650d36a9f841a83c3025401486e91006540c98781a705d62c3c0f086dd0ea602ca011c0172206005c011901a825713740328370804700a43748685069a1394ade8023002e48341b1927d063237040959099060e5f4c069951b0cae1edc33b83bc8257005cb6980170256458a1a6c02306c6005c80d8017241a49f401486e90d0a5b4c1a69099012613a406983bd098618dc4c3805728be2eec20084f8869b005c1a692c9040646321b1c0290046005c18c8dc10dd21a1420f836320361a1401486e90632370420f8017241a05fcb699099297e005c18d87f708350d8e00b901b002e4834b69836307e9107e27495bd28ad0fd600b909886c705fc00b834d2592478cb5c84ab0ffa23141b18637130e015c57f8bba86c705fc1a6801725264dc4137431b911e200c01486e90d0a1394ade83191b8213740329503261e069c17586df2a36192c32c86570f76122c29485fd02960c6a011c363002e406ca9f8685098e0ffc0118093002e48340bf96d32cae106c3fb83f52131106eae4809f008247221fac0290dd21a1427295bd0632370400b880307ea3b647aa848f23010d8e00b920d06c62dfc01483191b820ce480d80172da6426400b834d23c613f48c6436380520c646e084c7067215aa1a6c36313f20014a1c425d891e4dc47a240298052583412e4231898e595a051c1831fd100a6a5f83bd01460d3400b8029205648342be84cb1cae45c40c48e8b02a25bc4854823124ce5ce4098434d81461b9c342825d0122132c72b841f02d6065c20d816d17c2047c2bb85752b7e) (ReplayFast.packedGroup 6 0x1b9c342801b09d200b4311807b0d1e008c31780b308be0f0c1e38c84805b00b400d868f004618bc373868509d256f403d80b32c1a03e40aa86452a360c2c2c340f9803613a403d86850d1e008c31786e72b7a094408980b32c1a1a9a016c07b00361b9c01684e90d0a1a3c011862f2b7a03e4033828d0b0d03e603d801b0dce1a14afe82c109d21a3c011862f2b7a0944089960d0d4500b603d86e7003613a4342868f004618bcade81132a360c2c016934f251e161cbc1402d803613a4a2986670dce546c185868500f618e435684a72bfa1a3c011862f2b7a02ccb068587061613a4ade8293183e1d943af83a3005a03e429b851109fd00b627495bd074601b404987190f06099c1bd834b266a030c0b7819101d1006e12981c500f618e434281ef098e13d4231821b2ece102422f801b005a45ea10dc68500f607bc26384f5038a118c1df80230dce01ec31c868503de131c27a830d0d1e18bc35681c508c6583490b83310f3a1e6c60f871901c648bc10d85ff0443302c60a87cd1831086e1988463078e17fc286845f085e09bc10d84771805086e5e08c090b6630420f7c6e70d0a07bc27281c50c4601ec18985b112ee117c1e18c8483df01ec37381ef056a086c64241ef86721e14011807b2c1a0c4c2e781ef04410dee1f18522825705f4095427d89720dea128c25104f907de56081f6881b0b2c2064425832214b2203c4e70c35007600e84fa87cf0ad4212426d82a209b21cdc57107cd0c7615a831c87270e4c1cd4155880e055223ec68d09f90a9e26882a684bf131c12f4021849a0082230c3852899110604692a8883b1a3c6b443ad859250521d5c3ab1bd10e7e046889e87370e745e4436f812a107210dc1c5062601ec37386390672118cb0680230f0a173c110969f044a110434283c72ea20dec10d8157280a172425b88b7046e0db40b99019073657243ff87f910f6228c20984ab014618d4276421b8b9e07be2e6869f03de086a19cc313038a01ec31c86e70d0a57f435684a30b62188c4bb8ad50cf50c4e03d82d90c725e840e296bb1c16122c99483ad0ced0c361cf830c838b0714129c11300f5071603d8677038a18e437382b50cf601ec60f868f004618bc31c86e7056a550434284c70d5a1e743cd871925ee50bcb068460844b0a9c95784e1218908869429287206e49d494485d304a60272109c2b5009656c49ce930901ca4c320e2c07b0c721b9c33b82b50cf601ec31c86850dce1a3c011862f0cee084c1b786ad094e583423e82b52a82012c3b283d302ae07143dd95b0838b1d943af8a3b0b9e0ad40258c1f02ae12dc55d95b1038a016c3dc92170e321444085817704424064ae487f706260894867851325850c4e95b913113f2431a112d7b72451088681890b324fe483c88c80430449084e03d867708fa0ad431c960d06261cc430b833904261aac28c4213862601ec34780230c5e19dc39887a30eee1dd423e86390dce0ad4aa0804b2c1a185c3b286750d560ce420084cf0db24c942e780e502ae020c25b95b100b6071421f9217034e084c110839b2032572426c87f7219e4b0c248851393f244e226cd5c90fee200c05b90c72f6e43221cdc6290a250ce615a9380862701ec33b847d056a18e437386850d5a128c25394cf2a36136417583132cfa0e6c3c1963300f618e434286e70d5a128c33b960d08fa0394011807b2c1a1a3c31786390dce0ad4aa0804b183e1a143af81570e32020c25b805b067214440858177242e48bc2e785c5203257243fb92270cba1aa22e2d0312166483ca21911888fb1a3c011862f0cee01ec31c82b505b22e1c15186e72a82012cbd0847d29110e6e27284a7097a150c2e2430d87360c3419e46a9af6e4aba353c5cf0d47086c2e6869f242e07beb7b826f2f6e4112091c12303dd17362e6920c8d3f4ad494784931f6119de01186628cab18a40c586548cc74894b7b921684374ab410d92868cbb200cae390968cab060c7f3464f8e061c343d14605aeca1b5c3024645aad210f421d8ade8c7b17fc6db46358bda179c95b462f90f23b82314d0312232060493f461b83a64fea30bc04b17a22e1c52180e48c1f41142f690468c1b04e48c446058bfa50a21e0c3c1029256c2237d02908de49722e9d03703164a1a2e7c5cf2415174622583f08b9f47ec164901889f713ec09245cda4ea172e2498f92824b049429d45bb845608dc2d145b18c4613621eac3d50b6216ecbe3918c8b8f171c85e91850356449a2e3c11d20ee06b483745c588721eec2ee45c38ade31421eac3d52fee464a2ddc5eb0bc6462a2d8c5f32332179c8ca45ad9bb637643e58db68b2b2fe45f983eb182d0fe65fc83f9182d15f65fc8c150f9e30622b5d4cf27290fc66d38da307e236f21b1c3632055148e51d966526a50d8e1b192508a270de4661421597fe08547308bfa848308ecc2782408a0735cc6a983f11ab513f62b8972889f3076cacf4339887256f4b7683db06711366a67830d0dc112d6051920c887310f421c86e089574854248c4ab09224182255c18b02fe4522051d781014641420e4d0510392414a24acddb1bae1f3c6db449183063fc2245c6e9060a330223ec6e9060a546c218835087ab4b741ea44659402565220dc78107bd0ce651d966507bd0c6e0ea87bb0bad02be02784cb126e394c0574315a66e))) (q (ReplayFast.packedGroup 6 0x6c9219201213a135417891a928fa4dec3ff88551d5e0de20f7cffb2b91050e3e887c9082502863478879005e00f400d85e709a607bc11980a1045e050a123cddb2e7a36da117c5e709a64dec1788017072a40c2050c01b007a1a3c43c802f014207bc263822f1f9e1eb426985e709da228444c95991fc217fc6ed8a8b2d2108be119801b007a1a3c43c802f014207bc3d685e721220104263822e8467006c01e868f10f200bc05081ef0466091c13dc0172015091e83f84d30bce13b4450880311461fe400b82f106c22c8a119c1ef0f5a179c26391b1200a4204021822f845e4eb20f7c4d30bce46b412385e70466408c08dc041066502863478879005e00f400d80a1023613548d481ef215a3f6486a85ed26f507be900901f0d7a48ea08dd27323e2418c96d86bd21b502862f384d3007a028408d909102874dec7e6411b8142046c022803d0d1e21e401781ef0f5a134c2f3814305e20ccc00b84ed1146229c4508aef1112215447f880311321b149da94fd263e1d2c303849f037e06f403185b90ca623a447588bd203a08de00b890b0a620fa423c86fb0f0a184c43686af058249e20a1c0a10236011401e85e7202639949d640a18d1e21e4017907f007a1a3c43c802f023607bc3d684d30bce07c400d80a104820bc427688a7114223fc40194fd263e51d40008063200606f40d385e704821b143a587ad1d264eb4164814902861f1411e90ea828707c46ed8c1918b608dc0a18dbe8483005c8d940a181c6302c60c87c30f8a5cf4545966b2b961054a8a8bf317f216545f38bc3179602841af83af08a60bcc0de8e7108cd07be26985e7003607bc1208247a15e4dec7ed42418036408c02285e7066608ce00b926283df005c8ee411b83de006c3478879005e586c27688a30ff2468401e811b202d00f6708803c845f0b046ef9698807b00f418c8dc1005e08862ff829a807b4dc401e40f78bda03da0e2d4b3264e1a4a01ec03d1ef2071401e8b3a838b486401ec01706323704017801b007a0714110822f09263c72117c4d509263efc27688a30ff25eecae442218442124c7cb8fc11f7a0b3cbdb41c5838a135411784931e2508be02184931ec63efc07b8f688447005c7bb422189263c920e2c4931ed900f600b83191b8200bc00d81ef2c3600f427688a3114e228457788ab100622640e28221205e40ec78d8fd11c4240f470e87910abe01743d6896b07d21f6c3f095c70b7206fc0de890b07660bcca55422189da228c3fc80412fae026a01ed2a324f64a7c7d1904123a21e440c5803d197507168de91cd23961a4c804402f805e0674a404161802e48ba06fc0df191a35541f78d5c81bf037c20183f31b39037e65283ed193900be06f82b5005e067c9f780de825b1f3c6b140fd892a03f43ec87d11bcd03f624a8dbf0f9a36ea017c0df005e03f439887a30e1a006c31c82b52d0a01aca4c40fd856a321206fc0fd01c6037c0cf85ff1c7205341ba824081bf03f4017812d0226006c18880e3038a038c00d8a8b01be08842be822f04465a7c5d78861096630645f98bc30f5a05848a38fee81bf1aac00d87310f46037c2758400825b03f400d831101c600bc08981c50c72555c119969f291e044c3c2812c8467038c00d81130c72555c54587850afa1cc43d18777291e04b613d80170d4d03f616c8639055e382caa0812d2c0608cc0cf805501fa5f02119c2d90c72131c15795572a7a4e9c00f819f2f821454119859e825b044c01782d9055e18e4aab8e0b00360e0c3c2812d06a20a34a259215291e124491c82472086124c7934247a4823e0c249803b19764a92096c2af170e444caa096bd08b611643d193a701fa091c18b83a306a608ac10f9451025a14fc6b68672851b00bc16c82af0c72555c00d838306a2512ca47878504ce09ee90680a3203609ec91896b92846178c919427b8076010c7cd4267802e198a129d42309360afa0f7c5ed0bce4a6a017c02d003618e40f784c70d5a4eac3438689097257f4b5d82dd005e0ad4128807b04a616eca024253889636f46df87c90c7901ee2c191fa805f094c01789e500f5094e07183f883df044cafe801b2d760b7416081ef005a094443e831104a6099c91b835d17cd099e18880170c6a13b460b826717cd094e43e973d062207c411b821f0456094c91b835d1b2a362c6cb8cf30f2217d2129c0170c6a13b46618dd91146094c2e941c5a40e48e40e28be705e2428a0f7d5fd05ba0b04b5d801b03de00b6016922e83df094443e831103de112c13d923706ba362213dc44b0622005c31a84ed1b1236f4133c8a306ce094e3c887f92b92411a128d20d0437005c90541efa3ee0d8c00b925d249e40a4bdb925e838b4aac2498fc88167150cbaf40a197962fe418f8be680f7167411785a4805b005c91c402388364d4c04a83f6803701ec34780230c5e006c05980a10d0a1b9c016815505260f3a050c1ef0d0a1a3c011862f005a006c373807b183e071435584e92b7a0944210940302aa0a4c05041ef803600b434286e702aa01ec274868f004618bcade86390d5a129c0e9829309d2307c2fe839b01f2115438c8761074609ec1bb95d90c09071600d802d00f61a3c011862f0d0a1b9c0aa84e92b7a094431c95fd2aae074c27485fd073611549e1827b04e50556274830b0ca103e629a8406805b) (q (ReplayFast.packedGroup 6 0xc640de81f308a2005c13487ad038e18042318dbf0f8a572c68596e7035a4402134c06303e6005c0de85e7003609a4b0e88a910664a04b889705226d0b3e1fb852728d109a603181f30632179c0fcc02f0c0207e20f9c02f027106f603185e7005e06f409c8017046a587445188a70ff2222445581f32e661e1480c84c700865724ac682c102ee1abcb63965c83e7587445187f9002e006c82681f32b9106f6017801b0c0204e4b0e81c711461eb43fc92212046567491f4063805e06f4031915b098e006c90287ad23ee118c2838dbf0f861f149d58a8b1bbe0e24356950104d10a8600b902880c706f419a8063039109a622683f0838f179c0e341c9802e40620dec0630bce00bc00d8601037a072409c81f988c6141c6db41c98bce04e415087ad038f376c12387c30f8a5cf43de8a8b089a110c21e8dab0ece4e1c0e48d10837b179c0e38269037907260d681f9131a005c62788730a8e153445c8dc71216370a0dec4d30bce06f493890af22ee06d427688a9106608148fb41bd8392179c5ab81bc83934004a7984931eb5071e2f38039038e1eb46ed87510f861f143de843d1a2207242e342a18bce068414dc0cf181506f6249829b29e6417c7ed9035036a06240de82048537134c2f38f971e4a3ef479c844d0312132c16d855f011a06d421a820a838f134c8609041253e461c92c81b529e63e8c9ab88091062081493d406389a6179c017801b00c6071c021829b054204e41db81ea8543010c167429b808602d42f3801b01a60a6cbc4813903d606142e5429b8086134c8b596a7030a124c19f41c780c6071c141c017249d071e26985e7005e006c06981c72f1204e427688a30ff249d47cc818527b1071e8c38fa300760a6cb534063838e131c04b84d30bce00bc00d82830f5a08d474980430272615c0f584ed030a228c3fc95c90582377c60c80e100c6527c836406389a6179c27688a11132200c00b87ad305e06d4b1a80631a4257142de85bf1afa541417a85630e9a14c46df88bf089e21b2141c5e700360a0c15042cfa2ee0edcb5342838086134c2f3801b22d613b4b5388a1030a05e440190b5223e2ddca4f82828543134c8c390c109da06d44f8829b830a49ea141cf391f2e063e0c781853089071e2f3802f003618040e382698f5a376c12387c30f8a1ef4545966b07320e5c20a843d1b561c3c3868dd91b1634441af83eb027214ec32d844f036206b46e38dd12cda1d3414196ea83931c3438080f32dd9071e26985e7005e006c0e381c90086134c2f3916b2d4e061c91f41c9a30e496494f80d3030e3e8c01d96a6838f00bc00d81c9038d07460728c0a8393010c26985e70036123409c96a7030e4aea0e3c4d3230e430494f961f036a061c4f841bd91865ed2017c02f246600bc0d4c017245103fe26a80f6818315841b9402f8182071c46c802e81830304017829b03a211a40e381a901fe030426f87ad0086006c263920d059206f4225808b220615940bf809f0fee21a433e81c90f861f14b9e823995160e242e895010d590726906910302fe09a20e3c0ff01824834225823903520c643d6802f00360a8475990510392157cb26879112622bbcbda858902ee14040e3814d021a10dc1d38dbe85431eb4918920d0bc659344988aef2f6a382425a423981fe03040e8920d059208e2134ccd71b7e08ac60c40ff81fe03048fe40ff805e09a4b1780fe84d3030401782690537382480d4269818200bc0e891fd241a58bcb698239af6e48c20e8d219018308d4017801b03a20304b7c41d1846a06a43d6802f092607441114235802e485a060c0d1018107460688c18837b377c6bd40c18f8659ac0e880c0835308cc050403d81a200f20d0c017209900f67f5819f02920af488482352ea208e2017c02f246600bc01e81a1037a1eb41ae801b241a112c134966b035236fa134cd972e7a362211bd4b326563aba0f7c2c903dd06f601e802f23f9068601780a1803648da017c03d00361a3c43c802f014206840de9397241e08dc9008269217a124c79a426984d247347cf82c31ce508de95181bf89263f020dec1a1213a06fc00d803d014206840de82f1243a08dc06b831117cd08de26a82372aa60a362498fb8846f228440193ff1ef906fe01e81a1240106f600b92c0834302843478879005e179c2698233037a4e5c0df81a12126112c27688a710aa41fc161832905323caa0d0d3970342134c2f382f1046e13b445388a110aa200ca7e9475034e0a342258395064e3cf41608464851b4e5c7b94237abe24ffa0dfc03d014206f40df939709263dc20dfc03d23f106f611980a10d1e21e4017828d037a1eb426985e709da229c45590932c9a426a0dec7ad09a6179c26582f1002e0a6c27688a3114e2284577888910aa23fc455880311321b1436194fd27fe4c7ca3a874b0c0e127c0df81bd0002018c2dc82a1072a194c47488eb117a08dc7ca951f22350a8626582a12c9a43cca5e8f6885433d8ca8f90ea85370bc43d684d305360e54178927727aa587c88b88a1297a200c9ff8f908537179c8e591bd2c3e603cb26428d807a424401e80a10466134c2f3801b051a13b445088992b32124c7b8951f21f50a3626985e70996494cb0f88a110062264acc910b297a3e1402e82a08467006c117c01724590286050901f007a1a3c43c802f0142) (ReplayFast.packedGroup 6 0x1cc24c8897103201cc09982e31865050eb8587fe81bf1ea490880171682305a051c14301be4e5c01680d70146005c3d483c7182e1e3c93f40df8146037c1ca80df03aa037c0b181ef0542028a0f7c0a303de084e5f68017214d07be021802d03de4de49d641ef82ae2aec012804b002e17b4492925c82c7037c0b181d58506028a0b1c0a301be0a84051802d01be005c8d982d30c3a54a43c791f681bf037c0a1c07d0145037e0518017028649d40ab80a3002e050c016844b0f1e037c0258abb004a24943d485d303a9037e016878f0896050c81f82e901be35e4a4f87a88287028c0a182cb26f2005c81841438146050c0e440df85d20dcc6bc8d632cea4d5445b80de82872fb40168017028642ccae487ff1156215447a804308961e3cbbe8329064e2a14a948a13052a09fc98586130d06179c33d87570fba109c17e892d0f69050e00b8043005a01cc11c93ad0bce086cae487ff115621ec42a87fd0086112c3c781ef065254a4509827f05de0a5430986150c3a186423b849f0d0619ec3ab87dd0e921ed4494892b10e220fc45c829d06fa0e041d488d10a6610340a1846d02c60f620fcc017208d028e8fe837b014648645f690988147028c91a41d583f2305a051c0a314da012401685fd241a112c165878f04265f9cb2b8b071c72128c53f873d0f421dc457581d50fd603f46b18ced0781084e016920d08961ea425a81f90425028e0518333259608f4199c04902ae614a11ec0490146055c016905125224ab496480432c0201943ff87f710f6200ca2495032276069cbd6823d06da48341e8840c814748d4051802d043f1e342bd82138f52305a096c12d1af5053e10f83a70479028e05a802d029e483422587910af61ea405181f998be33520a7c1572ce203cc0c88e350a4207e455d82b5029e01acbc9821306665a04a2c85490c5a2fba0fcc0492f5a169ca6181f8878f5cac60b40619dd2018495d43bf83062eca1dbd1e1030243c21d9c2b50b910ebeac6947d23910a5e0bf8296874b29b425a433f88d60cfa1d0d52301390e5e9348395802e49821c1c01723f50dee06b819d09e5000e0c385e909a64c64b5386410d22000a1bcd5f50fee55d2100c5e904010dde00b8fd286e70ba4ae18bd883db4f6ca7a813f03d90806100961086cf005c9134363af2e60ba1a9c55b06a615620f9c46903e64ffa1b0c46903e60f221afc80501750d4e27b81248697005c81b433f83e627f219cc339088100262708008828b48e403ec0172455002601d807c8007000c0048144867325842da94fc866f005c22b4333a9ea0e82189c5e1244d0c360c59623053d0c2e0bd94d0851b1b7c21c8b7a85030b8c6bb426980620072127c2c7059a4032123c53f0ce108e6621829505e20b3474186130cea192c5b388fb12021fe44068b228017229c00588a0815b0b1c30e80ac8017002c42a88ff0ed10186166867f05e2138c7418c43263e25844fe94fd24f21b04140961500c210a4a1941ff8622362a0fcc2bd0c1107ce406839e83d7010c16697212c0106663a9874f0ce1063e8ee904d26f6498a060d4bf00c7018c919818f03d65c14017818f018207ac0cc850708c6018c907910702f6068c65541eb833217cc06081f8831f018c91980630332006c921920f243a407c0c281be8183030419a80632466018c0f9920f031e061400b9048831f018c0f9801b0182063c90781ff0be611340f5920f20c6010c0c2830d013107fe22685f3207a4a8c11388a910660c2a0c7c063005e006c09c920f031e490c0f5818502f63fb20f5c1bf203d071e2f981ab17d2089a0dfc04303d5063e22685f3207a4a8c12781eb044e00ec4548f9f1066034c2e396dc8183018c017801b07aa063c16d819901824b2417694f31f6a006c96996b9227a05f4027920f294e1e44067858d21a223042718cbe81830b6c17694f3009e483c7538177018206fc14683730ac2441a060d2a32536030489341bd827246320c7c063246606640c7802f0c020f54031801b24861354907844d048e06f482d8e330f2237643f6818919861ebc2268db7002e089c605837311520d2419b855d106634ec6c58425040a083c13f838d074a045c29d896f1b8d06f60c296a7008648720ccc02f00c6459a0c7c02f0c020f5403184b3034a330a031c02f00c606f4134818f0332118c0e340bf833652040ff40b1833615b42638be101622804073935903b602fc1fe41c78a0e4834263801b2a9e48dc3d6823923f906660e3818f04d2131c0de8063005e006c19987ad062648342318507067208e40cc902a847336fc3e187c5275608e20ccd20d030a141c263801b03324eac5458cc90d5906662318199195d0ce6263801b1bbe36fa189c063005e06f4134818f038e0ccc80d84df0f5a47f418991028667006c82b801b24d60c5c8a084510bd60ccc16095c90ffa20c4185920c8667114490684630592358a18bd5ff278e5792189c5eb2bfe15940d696871059063e1348335031d0c363fe883106175d0cb6e418f84d200bc03181bd038e063c00d920d06165e24912418f80c606f40e3920d2036063c84c430b889a17ac82b81852b1a1ff441896dd034e06b455e914084d306f4031802f0c02006c906844d0bd609a405042f5836a2ddca52834c84d31eb412341c780c648620dec02f22c6018e017801b00c6))))) (q (q (q (ReplayFast.packedGroup 6 0x4f8c36f42199b8204e400b83070dd60cf40298219209e1e343204219860e1bac19e8053031240c2001c2350322087c09c822d000604e4310803b030e086400b8dc1043655243fe88c522720f8490a4237867a009400c94972b9e120c37087b72789086e10d81dd2585086e18386eb067a086a118d3c5302d08b600b801b2455087e11781c19b8207020c8c235032208bcc0c82170076006c00b937d0d6a48ba10bd50b0391064611a82172a16005c10f81908453060410c422185aa0c3210fc01706ee00ec10f8177030228ac838421f802e433c10cc5ed0f1a094a10bd50b0432087c09c8217002e52fc96242178bde135c10b801b002e412a10fc01703210866a8580d7043204e426b8017209a00ec0c382bf258d086606b84d72a16038409c86210432085e01d821684374b0c02b981709ca5b8cae78a3b295d086600b86eb209e1a3c10f41d5afbe413a0c8d0cd0036432a0b0c2db05d9057e2af983682af1e041fb414f88c61ea455440a59a9a32540528be282935cc417888f710ae2e7a051c1890bca028a099c42b085e5b8a068c57328cd028e0da8c550791018603090c6807b1e543ff87fd11ea231438b8ffe805f00f4a62802f0dde00f401781570846605c3358669096e476c1168a4e80d70a0c928404b8f1e1e44937403d807a0e0c8fe803d807a08d490c803d807a01ac02593970391012e051803d8096019c068930d0079012e09980d7029204cc01e806b056a005c025939701be173c021809b0fee200cae3805b148505260a480d702650526099803d00d6006c021939705ca058c9d685df056a00bc0ab86170c2619a488e88168267426409981d5246d04ce84c801b007a012c0359397056a48e402192352c021fdc40187ff10f60b34045846905ca4834225878f244a07ac03295030c26069c13a911304e6090caca836d0fca440c0af8412807b00f407fc235243100f601e806b272e072401e80a380d64e5c80d403d80d6028c01783690079028e0359397005e028c00b85cf026603fc37741338086026c3ff88f5002e006c8d1920b245604cc91740a388e648340a4923701460d7411b92388293006c91c84730086026c3ff88f5246a4694099c61d2e6d00f60ab85ff27ea00f207fc22100d5035e00b909680d70dec03540a1802e4a1a035ca1f00d608d40504061a57258043fb88030ffe23fc42a8ee500c24ae2035c0d700d6028400b801b02c240642f68017008603fc2e793ac81ff005c85980ff219901ae0358149014200bc0f88073002e07fca0293250cde19ac1748bd517462f6c099871f07724f7a035c06b01af0d9c050406b82c6028400b806b0caa482c00b922b002e035c80c406b85ca0524024802f06d203ccb3897ad032214840a782b52d0a0dd430b806b124218b425784b928b2294c377414f8322052402497ad01e6058c26680a1005e169c0a794c307120af4bbf85770dde08641fe40d78f2a591406b822883ff2bdc90882cd2061053eb3893510a2201240a497ad14da005c17485a72986053c1c683890a760f741958d650bbe433c827811b23bd058e48e8d572041035e23b952881430dec90c8a1f203648c406b923902c618e415a801b0c2e48dc160835d241a0284bdb923282c711cc84c80d7003657243fb880302c648da06bd23101ae48e491a8157056a010c166878d013654a43ff861310f617241b6920d089616aa06bd231247248d43c680d7267254a206bc24f058a4792051d1d5210e06348f340a1a41a0e9422582c91ff60272017c0a3298a02841c180a301ae00b401780a124a2496c0519471003649ac1ae90a900ca13742db902b017220143fc958d052e483206bc0a3005a00bc050801b03fe005c92792630462005c8d9925d0bfa17b46e78c0b1146035c3fc9029055657220ffd1fd0143028ca6280a3005a00bc11880a081ef0f6c63940a1805a0284051802f28e2006c00b821b03fe42dc7e990c7219a010c26a80f7216507fe051801b005a00bca3880a1002e086c11c904d0c1e0bc42fe81fe847351c400b821b09ae08e400b8a6d244e0bc426b80170bda373c4508e3110060b2498f80010c525a9a11cc017251a4aec02180f72501086e06b831117ce425c06fc2f124590286051802d005e0284a3890988143028c06f85b72036028c050921903ab48941bf818c81bf037c051802d005e51c400d80d70622426491b82f117cd037e80d80a3005a00bca389099014600b40178a6d01be1fdc40180a102c70bc4987931f23aa016c3d994e081bf0ebca3e83b68147058c1cb80a3110a00b40ea816301be00b40ea816301465f9400b904b21964ae426b955311461fe4b22921081bf035c06f41d5a46a058e051816304d6028c442802d0436028cbf281d5002e40a492e90a70bda135c27688a30ff211bc9bc809c843747f40eac1d5005a005c10d878d244d086e3d4891d1fe907560b181572d1600b40b180a30f5248343c7844b1b7a22dc13641638146180c051888503aa058c12081d502c60a8405197e5005a07540b182d30082005c85386b524b907568fe816382c600b405197e5110a075410d8fcb201e135c20e86a084370b1c01681d501465f940b18337002e1a840f7c4d71fa5075605188852fca058c01682cd03aa005c8eb908509ae1a820eac041274a005c1e64163849e028c0ab847503e2) (q (ReplayFast.packedGroup 6 0x2920cdc00b23f102b60cd85a28043000c05680210466002c09c81a1002e40a481b80ef181e3f4c178930d00b6571c40188a1044e413a056c0210016068400b9029201640dc71280ef015a3f4a010c0030042072406c84c91205008611981390006073c06c80170042014c13d81a10c3a0b44b9197d483ef002c11a41cf9d5a000a029c34b0017002c00d801700a648aa03fc4ad2c39014e0018053005e00e40058139042e025c00b81f704e601fc0e781ff07a6475a0ffc00300fe014c01780390016085c00b813903ee09cc0e78eeb28fa1fe4451961d0b324ada0e7ce97039d01fe10b800300a600bc09c81f704e6005c03f8885218d07de029838280ff000c029802f027201fc00b800b0036221495c81f72096498426b81ff263107de1c3800280ff000c029802f016a085c04b80e503ee135c03f821f04a902de19481fd016d095600b800300a6497412a8105236509560c380530cc1087e139836683ef000c0298123805e04e2029c0533032087c0fb8139042e002c00d801726fa048a010d007004240c20fbc00304aa002a03fc8850005002e0018885002e489c00194c5002e07dc001800b01a600bc310813924c64b14139807f209909ce166812283ef005c00194c503ed01fe06584c500ce0134599808100fe57cc2a5866b181507de001800b01a61354017813903ee173c98c827283ef000c00580d300ce032c99b81f705c109ce001802f027240a48188f0b2095002e005836684cf47ec90582f12c8d002e00194c5001608ee09c82338006088e9b8802e8017005c9168017044617bc26a800b24c2432cb088201282e228c45092bf226a1fe440194fd263e069c00095472a9a412a005c223001617bcb0888a312722bbc17d84c5002e000c5608b330c265f5408091be8017135400b82230016429c9e78fd2801707c411180e50bde5844450867f09aa002c0af80170bde000c1f382330582048c824400b8bde584445187f909aa005c00593192aca5bf48d9400b802e40a4712900b058e0f9400542338c7e5334b45930d1666150402d84a30a96259cad34223845e088c26a85ef09da228c49c80170006036499b82c1098a2ccc30994e32455088e11184d50006072498c82c10639088e26a85ef09da228c3fc80170466088c8054233a6fa4c62111d22b2aca406210dd105005d048eb2587f9114617bc276849b093a000c026964b030e60ca001c003044503c640183388007000c0e4950b04cd0186170831480075be4001801701e20b3401d809b04ce1ffc3fc88f51146048c03082a709da177c10d80f109824ef428b86130c5618ec044869d0f0a08cc2ce803925ed0186b7c800301e20b3401d809b0ffe23d4133823b00c213049de85170c26550ca734061adf2000c09180f1059a00ec04d87f71006005c3478061274a4b1c9ff90ce84775be400180f1059a00ec04d87ff11ea099c11d84c10a2e568472e423b86ce5be400180f10076005c9d2922e824700ec13381232df2000c07882cd01361fe445187ff11ea005c10d93bd0c2618ac31d869d0d2e1e1424e84ed0466107c30642338982145c2ff80890b3a3a5497b421badf2000c07882cd01361fe4451801704365be400180f1274a4d8c95b421b802e4af4b0f92c28247099cc0c82672df2000c07882cd0076026c3ff8855002e048c10d860d04664774b218451258d08ce04b96f900060c6407882670246086c07480170c1a139c04982cd0076026c3fc88a30ffe215447a8e5d04660bac9988019047658ec24e851f2b5508ee95e91d708a2590a10dc09325fe1ffc47a821b1cba0e6c0e985fd2eb600ec00b823305d65d9400c806f04e6534c11d84a7085a052a139cee7274a3bd211dc0270032573c340862b228908ce01d80171c0a475c9d291de8437005c8ee8e0505d65d9400c821b25761304a48421b8076005c9d292c6824703c4b7c8003059a086c13340f1802e3ddc00b922b01e254fc13340f181e25be4a1e823481e3099c089801b01e221f4b7c8003002e40648d1801726f60c4c91440f184665be400180f105e2005c0918e052345048e9ff88031142135400b90472aa6413a078c017212e5be40018017203200ec133863709aa130c18c84e709020064078813901d22ee4998845d23ad03c626180172346381417580f0821717fc0cf935d0a360534a5a805514c6042c11d94a3006210bc091426d804a016ca548e8684d7006c9164253850a22720e3c6eb27ad047e0bd844d038d02ae0278091032e590405584a7023d093e3a986ff0e161d3c32486728487005c8d142418126056a11ec11d22cd08e63b2855a8437600c10d4237899202441ff82b30bf21a2c4f28a08845b013c06d976084531494260948a800708d4001821f93ea0d9a10dd1211529016602c86330901000e1c18003044501f63ca87a91765000e11a807d0005055e3bf81568433308403a8c7480470f7c3bf8022832323bc34a407d80a601f400b98172a16413c309977080fb135401d8bb900a604e4c0c867f002e00ec02b814d0a3e605c32386132a560b4c8ef822921dd014ea5f807c800708bc11a81910006087c11682190272005c6e0821b060e1bac19e80531fce413c3c697ef118e231447a88a52fbe1274c0186948437005c18384e90dd60cf4029904903ba2bcc0648019046e573c28e850f0dc2) (ReplayFast.packedGroup 6 0x4a5a13dc00325a509ce00192cc84d7000c96c42678006499a130c003231509560018e9e8493000c89142438006440a11dc003227d08de0019140846b000c8784233800644f2117c0032275089e0019142843f000c7a24217800644ba109c003221d08360018f788403000c74c41ff800648c20fcc003244907de001923283df000c8b141e5800642620eac003246d07460018e9c8393000c95941bf80064aba0d4c0031f4d068600191d48337000c822418f80064ab20a7c00324b504e60018ee28263000c95a412380063eca08fc0031ea9046e0018f888223000c8e440df800646d206bc00323d102de00191548163000c8d240a18006478203fc0032019014e00191e68073000c81c4017800640aa007c2ad08e1002e80d8003801e006c117807f0006010c26a823b1772005c0509226800708ec03f80b1002e0284001803901a600bc04b84d50016014c2f7937b07a6471a058c0170006111401c40a180fe08ec05085e9002e00e426a800301624decb8b91a2816301fc11d81f7008602848a98017000600e4069949f2219028601c8093001e006c347887902b6028403f823b002e000c069802f012e135420f937b07a64762050c017000600e40698093001e1a3c43c801b02b6497a03fc00303925bc401cc0d7000600e4050809700fe02b601783d280ff01fc00140a1802e406401c800f0c72000c15a82dd2f4901fe00782ad05b218e437696610492003c31c80030546006ca4c4047976e339a01cc07f008e00e411d801709ae003c00d91dd2576498cb1d88a710aa4a0406f964680ff011c01c823b001e006c03f80a1015a02c4b9a811a8163005c007801b23b902b600b800f0036498a050c07f008e08ec05080ad001e005c26b801b25824a040da84490586037cb2740ad814201fc023823b03e202d4007801b202247c42f481b52c3a2d2405640a180fe011c01c823b09ae003c00d9273205a17a40da84ed23ee22a44199207069a05ec05f911480ff011c01c823b002e135c007801b00fe025c0c785f3258d01fe0238017001e006c4d6904c808f08ec12180470072005c26b96b7016e13b2023c0390476011c121807f0705011e11d84d7001e02841788201008e02c4088920f08920b0cb23964f10aa06ac4538227017e452a088c9ad016308ec050820105e200e405a901f03e2039400b800f003617e4b91904f17ca07442288bf719220e2cb4640478476028410091a9001e00e413d80a105e208ec00b81f1016a006c2fc91bf0892044487780b1008e1a9418884631b11044611d8017023e477a050c0390476028415089ad002e497c05b961c80ff046ca3e82c50ffe1fdc42a880300fd02de453885504cd02868ce80398072005c135800e807307dc11d801709ae02dc01c804501422ee49134039816e07dc11d801709ae00e40218bb923ad02de0fb80a10476005c00182bb245e06fc0bb93ee8143000c00794f3039100e600184a5001d00863c8814e801f005c915800f00062fb401080d6801f003c04b800301420c6401783d30072002c00780a1002e00840d08ecd0006471ca3e87f91146587494480b70b324a3205bd47d0ff2228c00b800b044e4a3a01cc003001600e4050c021002e002c0018111216d0086007802103ee4ebc3fb88030ffe215426b8043261602d404b8319000600bc07282cd027213bcb19805b052a02da03fc2f129fa07f41934039863200bc8af40218706003c0fb8039002e5724bba813909ae008201cc01705aa482a010c7f911465f7c917400f801e000c0fb8bed01ad003e001800f007200bc010813906c606a2023c4c90141003e007804700fe07dc001801717da048c842861d058e134c86393e5219d048e0108003001e07dc5f68017219101fe00780390006066c5f69090808f003c0108039000607242648123008e005c0ea807f17da425a03fc0170016000c098928d216e17a403f41d5839200e40078123008e005c00181d517da0794b0e88a3127253a484241e5800600840e4800f03aa2fb484e41d58006532c0d0c00b212904c60059288808f072401c800f0006084c264800b0006187c852400f8072000c0398047024617a40da982f2c3a005c0078001114622844548939106a22244018899106657141c181f704860b1c09841238246000a0c8c02f22b504c630e96e104c60984a83849f063e04c41d5820c815b4714b87812721ed012e8fb804b240d02862b680ac808f00840d440398072000c06980d68073008400181c901b2011c15d81a903ca04e4c17805b01010086010803903ee03bc1c1801706ce425c001802f0272005c26b8f0b241500e600185510071014e00580a08073000c18c8d1f01a6008400584cd002e079402981ef055a04e40fc8fd31c5217bc9bf973902a2009402d97631c263f9c1fd903103421e5401c867f2c2211dc0c84039800604e42f7801701a600e42c888c5114a07520f7c1e5002e00840fc900b2062000c09c80d3007216ba0f2d371000500e626881ee804308cc01081e5039207dc07780d700720e0c09c809109920ffc345867d0ace139415985f914ee279411b94e70b3e1e140bb801724164404165844903561a6423088f3025e37c20f2c02109ca08cc01c85670006034c0e4804701b258ac0f280030ace0aec37585f9296e0c14be78912804326b401041cf88c6))) (q (ReplayFast.packedGroup 6 0x25c05a80e508c60d645fc402987ca00d418c8dc1004200a414e82bf052e044415582d32aca01941ff87ff0fee1ff4079887b100620c4a5082a304ca15cc15382a103c20942014c0350042025c05a8069005203841a2825105aa0b9c5ec4029ae720c646e0804902a20aec25b824f017213340768029034903b6a3981092986182205cc151009217e428d978b06b501a6010803500d20d14137820d00ba123c0d0860d05a651aa034c0710042010c01a83191b82025c024815105764be49bf824f004e016c0348251014e527c1e3958d0fee200c05c82eb07aa1ea4300830b06a6530c6a882e70a0603dc1a8403587ca03fc01a83191b82011415797932e72139460f81511d5a5a1425b80692ec61c645a287b70dc20c1419782b0806b008407f8251006a0d14137820d05aa0174247946b0c1900d6157979304a2010c0388c1f00aa0c646e081512d0a4be425b802700b65d8c0539459293e0f1cac694930ffe1fdc0d3887b10065bb49ed80b907a228ec17586dd0c020d4c32f827507660b041b681070822154c2068529064e0c3418f80350665029e04b823d079e524a038c0b509ba0892018c1770a022232010c021006200bc9ba4045a7260832018c01b004202d4005804f033a036c54c82510f5200c4195840d03fe0efc1214031809e05340ce9533094e1e5c18c8dc10b4e523ca7a9629071e0e2c1ef81250e1a092c03883d6804303fc00d80310276002c195802100e6045412889ad008a09444d6819701e655342b9813302e6077c4438359081a2ff2010c9ad0042029c11d8397061a0ccc18f81ab0ac205f426e82910af20512053c021014e26b4076810106b2106a080c25102020b2c06f40a78256029c18f412b983e26b4b9c820d02a20ad405384b704760c3419983ab1dfe5d8c095871907a21ea423e40a7935a0944022c0ed06b20f4c20d4021816a065caa6816d03be07641d48021023e0c7c1b1860d016e0e4487284dd0c3a0114280937f18ae09b2010c9ad014e0e5c186833704a215140c48020814f08342b980f3032e05cc02789ad02a251cc084813304a20fe43d3946d081a58cc1ac8cad014e359c0c48c64875355340ec81df016a065c0b684e506de0fec1d4811f06c60f121fdc33907560f1699280a705610ea60cb80b502da0834272836f2a9a07640ef857301e6065c0b989ad02a24c94bb1813304a2029c15887a7081a0ea41ac818919590ac60a8805505624dfc1e295b08617054402490e52b621d943b1860882774e4c09d42f5891e0cca0d1c48f0c1904fe3ca87a919a904ee09f800a824b036409d40aba3861182014c3fb0a421d7c014810e8063006c0f7800b006201cc05581f7065602d41288b77100a2bbc092803f01da0bd4016403f96ee2014027803f0a36068caa782c105ae02c430e830b048504960398127068a581c64440ab816a039c09280ab04790496073933b0156079c0924031803600c20cdc8c910660812018c031001604fc0cd44238c020d4a0cdc32b0c020f543d4825106b2118c2068db8827f154410641258c020f545df4091836a2014a81819a8063002c99d8423022a068ca4e8031009e0544be0851b021a04fcc0a954f012212ecaa8892f0eb212fc09285568847036410642658ace200cbc684e50bf20994489845525cd09963758264883f4dc40f742659006540c0d3979309ca159c2fc85d904ca17543db868b0daa14d420ec7190ebe19e2132c06509ba200c4479503261e069c175826480430e5c18f825108920c340108144883709443d48463081a2aa21f0c02f03dd08f61f0823c882b0c64017820c881b1e3c3ca82fa88134e5c10642e585ca2f7214fc7052edd00162af857b04a2000c14f88c11192206c400809f2ba2001412e8234880f1c14a05440388d2546204ac0950ada0fda099c04f01e604cc0cb936081830c640604135826a090a200c179045d030617280c1179d0ffe124813505550ff6a81821687f313941b743f380765252052c449014903c644d80f087e3039c99d812287df05f40c3837a87c306ac1f0416f832e03cc0b7841b2dbd0fb60d383d101a10a361a388052a6109de30e950705a24cfa0b1c33d051901663aa805881e3138c0784117822e09da060c31902c500ae2d480c0803b00ac00e40f98ade03e21c9c38b07250fae2ba95fa84d300ac13441e183120782190c4e706410466ba0811887d3060404f43e7834e2af408e43e5aeea03fa0bdc0dd016d02960f881ab02f6011c43780a487c306d41194003800612d21acc00306b10f6e00196b886bb000c1ae40ed800603b21e9c00318cd0f3e0018630879b000cb6943c780065b521e0c0031e090ee60018e02876f000c96b43af8006396a1d5c0031e010ea60018ef8874f000c82b43a5800641521cac0031df50e1e00191908707000c74d438180063c0a1bfc0031e3d0df60018ffc86f7000c7f44377800641621bac0031e110dce0018f0686cf000c77e4363800639aa1a5c0030bed0ce60018fb6866f000c8f2433380064ac2195c00324690c9e00192d0863f000c8c7431d800649aa18ac00324c90c4e0019050861b000c96542fb80064b3a177c00325910ba6001905285c3000c96a42d980063ed215fc00325290aae0019284854f000c94842a380064a4a150c00325310a760019180852f000c76842838006) (q (ReplayFast.packedGroup 6 0x2b4038807b08ea00840ea8101031a04ec0c38c8a80e300bc04b80b501ca02b4042949f02a2010c277940d00b602e403880a680630424018810e815b025c056408581fe02d4017809701ca13bc02481510a3e009404280e31371002608980b103ee083400495d3100a1fe4bf08250801300241214153aaea05fcac682be8227002412181f7041a574c40287f901da0944aba832a81db044c128817f2b1a03fa004c1f7041a041427180b50012054c28d83e701da25ac02a88050ff20944a0894b3030a02da0a9c1950ada536458394f5110d00260ff820d001209440f7820d020a062c01d80990fee200c9ff87fd118a1a4c903983d2eea0a820a0c809119e00b42af9682827b551c08d87f68277398c0c6413591ea607a08dc8991006138c08d41338cfe0b5498d412b84be51a2092c1f9292a090a08dc5e50abe06d40af86bb2a49045625884a929a611fc3bc9800820f143cbfe4089898217fc9de85170c2618ac31d80892ac21a6a082c00103a904066f789fc81c30944060c32b05aa002a019c033076d01460de827b2de606fa025c3872e620c7a002c09300a1000600d832b00020084002851f0bfa05341c280570dfa08e4ae785530a72147c02b814d0dfa17f41c2973909ca506cc0b855b094e4f14334842d0f6e15aa01ec02f178a08fa002c0c10096025c01e80010042000c080800505de0f6c12882210bbe053428f8057302e038411c9862800b04040258251007a03041bc825105aa025c117894d00090406c0c802081ef053428f8057005e0374a0289b9281a038e0e1810e81c3009410d82d90076053428f82e104d21e342a985df28450346383802e818327d401040ab8f6e01a61b586eb278a01a4285828a80d30dac37592e7278a19d201ec021307a0002014c1ab007900060f781f900360cac01480690002012c05582cd026902ae10983f3023500a601481ee80d307bc00d832b00d2012c06880c100d2012c0c38001003600841cb80df2aca0b4c3fe88c50156481a068cef7005903060258097000202d40728105004101f62b9979a800307bc02580970042000400d80b5005209441e780c10af6069406880e30656025c2bd81a5079e0384128801b00f9038e199821705aa06ac42180eb02a2293a068c04b000200a41288097079e0344060c0210036030416a809d0fee07e4010880306d63b641d78265045d03461018242818308ec186888506720fcc199406980d20082014c01b06560004128804b0052061c2bd809705aa592c3ff87fd10f620c4060813100360cac0258097004200041288029030e15ec16a87952c960e843ff81a710f603441e8840f03fa600c65e40c1af7e0fb410240ab8be21e34a7b85db1da500a602580010036094405580c1061a048c16a8a950ffe1fdc43d88030052069ca81818e8053094400d830d05aa025c01440c18042130428b932c8157012c010800104a2061404b801b110a063c18682d5013a0e843ff81a710f600a606882fb07a200a2034c88503fd012e010950b001500060f7804b000201a416c803b015608cca4a81be8157000403482d9072a006c19383670096008428f8057016a03cc07682ef030e55243ff887b0156069c128879505aa605c315863b0c265bb465e83d103fa103a055c04b000201a416c80b50042015c28f80ed05de55243fe88c50fee200c00d832726ae126cb1682e080d3000400d83270096008444282ef030e147c4dc8613110a09441ea8cbc8003012c04b801b004206d40008069079e006c128832b09c20de4a08821e80d3147c02b80b501da01a4048c3c704a101a60da84e100d200242af85e5067208841284069a822048a000c04b012e00844428069012200041f7840081230084442801b04760c341018332800300844428073036a11d405585e5284a03043fb882d1182125c104820b123e00041d887930121030640197b907f902ae0da822f0aca00f40c7406980425074253851f137205440258057003602d407981ed021e09440bb81c326fe016ca5088050ff2027416a832a80970084a85804b05d201a418940918a12234a034c37d00360e94128960715de0242025c02129d6002a01ed503100a2074a4a817902c9008607f802103f100a60c297be8043012c01486eb0036008404b802f28fe61440348a6d0086123c1a282112f06048c0dc96010f1a07ac1288477007901a60108097016a00a4375804b005e006ca3f810b008609bc247834504225e0c09196010f1a178c2af87fd03d6231423b8588809700a400d80210dd601a427280210052006c3758069012e02d407280ab01c61ea41ac846317fa030402540e38656010c2478211023e5804a4a87f72f1e087a055c6eb003605440569633281a5dcc37b86650cd619bc05c84cd01ee0acc337866b0cca5ce41b4861101c64fd405540f780361b1c3648bf105c62f345d18bd517be2f6c5eb8bc72e4a3c32071c2b32e72006c1b483f70c221b9420b85c10aae1484ae68719042a0dd2034c097016a039426e806901c60caa076d4a3028239fa071c06504de123c108813d023d01a602481512c6601a4bb986f70cde108a014c01b005100d60a08153295a0c049f5402981fe008404b8029006a02d401780e330a20d1405a87a904a2025c0719379081a0b9201ac029006a0082034c04309de527c02d80a6806b) (ReplayFast.packedGroup 6 0x54a8580fe802b013c54c851b16de003c02e804708d200fc00a400f801e00f428f9609041900f601e800f001a012c09185510629012e007803d09c216a40238001011a02d499d8409024e083406c8191063a084c035867f0aca11a425088cd0095003e01e84e1008e00040068009011a0e9c189837f002e19fca4f800f110a0dec1be80390aca11a425088cd1e1e0dda01ec00d00120c6401e8071062622141bf40718a3e003405a960902460fc41dc82590b42165a01ec03d0632011c000800d00120e9c189837f0072527c017837b00e20df201ec319001a02d401e841507e100f618c800d005e00f40da83e704c100f601e949f00c100f618c802f0b5202d40f38319008e000434780b50dde0c4401e8104814753ac035409d808e000416581d5008e5cb407888ec810f19fc201404580120df400083a7008a0dda038c56506c1012e7879206808b0f241788044808f0214023804b0655018600681fe809700340ff82510002075419a807b00964e5c1618e730419012e0f780bf066a094405a8001062207541ae807b04860b0c052404781620cac042800d1c9a07fa022c809119e202c47f84e30f5a17ac0da97d1276900f61788cf2804315c43bc83f6802b546486f4011918223b4ba58a91206500360428011007a0034708832a8023094400680210f2a011c0228015020a19fc01e800d09c6023411682c103ee157c4a8801111da5ddc06b4047807a003406d8e3701fd011601e87970019005601e800d128211a407f400d84a2011408284e3011a00340c48103063e19fc00a80b7008e0a1c14e40478f2a09dc2bf8010802b00340c48177007a0b5ca8e89e1023e068c14e400d801a07ba008c46910d60182006c105002a00341218011002a011c07981050cfe02b40fb810509c63a1c0d39357101220c403840478f2a00f4023820d01b2166a023c105001a090a00ac045065500460cb8243008a0414195800d801a0044271801500190116027803d020a138c16d8ea704a20bb40bb809c807b00f40258250807b011403d8047007a04140fb832b032e5204178804f09c605342d3838902de069c0a080ba808f00f403d810504a207dc05181ee808b011401e804703ed01160238045004207da022c10500f619fc17884e303de0114121404b80f60414053814903dd011e023810500f602bc4028939010e012c1284087808e01ec2af950b005e021c1954047820a01ec02380af85e24ffca7e9475043e00bc08e404780f6041412880a30b520bc400080b5100a207412181bb0306097407581ef009e00bc0ce814d015e12241609465062226ac023400d8ac219fc271828d073e003441097a8815b581c0af88c08097041400097310096028c01e8326814f00bc082973111da200c9ff89fd0351021e07f810503e60832022c0450022005600a94ba807b0cac05380b1007a07bc0828085000202d41288189010e53cc188807b06ba0b0c22481ce810f00f40f78251031204142718087016a00f47ee8084814f021416e82ed04a252040bb810509c600f404ec1ef010f090c2b081ab052201c6102802c808b06ac1a3835e807b00240058021808a01ec2fe80010042090c12885fd01b600f4bae406185a25a2201ec5fd020a138c01e8045193e15ec046845b00c214040a68797033a08b4708810d0f5254042c0832b0c3a02c2030c1830ac211a411f97830f22163c46088690cfe38441a2402181b6072c0c98c5d004210dc25e4045863200bc022803d81fe01c404284c52a662b040438105007a068473a814e807b00f404381050d1e02d404e80df067e15840308234813b39d403d4087810a50f419540858012002a038c0ff007a0832032c05d05e258c2010c1932b2e15a2004c02100120832014c51f02d500260049393297e03fa004c0090052008419c82f513ea0afa004c021041a04149c98021001200a433f803b01fe17e428d856709824ef49a694e70c2605dc3c2809904a204d43ff405b813a4c14ad4402983fe0084106832b00520084004810500760234536805b0fee090c2b0974103f1016e72882428053041433f803b00ba138c0108009012e07bc0e88201030e55249f094110ffe1fdc3fd8243034e06bc0d9887b10061fd4b718b2b07a20bcc12880e100ca1e542078411088e045c9d180771076095c196402180020754010805b00e200a427180b103fe03fc020959d027a1ffc3fb87fd03ee21ec401881b106227a412180f30ae609441e680848043107c010407181ee07bca5f832b00b607fc28f89b90c260194128402980424dc402d802903fd019616a8eef026500a60f7802900420ab404b8151048603cc12880650ffe1fdc3fe887b023620c40fb857300e202160f0802c80e30b04070834f157501960c380972b1a592c07f94c501c100a602d81ff0ac207e401480d103dd016ea4f8021001e016c0328043024a07ba032c2510042003ca4f88850556092414e8ed9100a1fe4076815280b7016c010800f293e22142718085008201c4032860c80e32214a4f805b010a0104271802100ca085c15d81ab02f204a2032c021001e527c0a88065057612dc0384085804205ec08881a1307608d2038c0b9014d016e0a880870041003e06e800f29690086056802f010a11d40108097016a0394277805b00e206840e4814f1b0251f2038c02f010a)))) (q (q (ReplayFast.packedGroup 6 0x17600a8719168a195c9d8405b802a034c17b4059802a0e341cc81d71139013600a825b006608740ea404b802a075cb7a4045802a4cd444e403f802a09ccbc4818e8073005409c97890a0a0dca014c0150052033c18c8dc106ae4b9c0ed8039018d00f6bc481f8806700cc00a4029802a033c01480398946590201bc199290d00a600a806d03ae030a013c03b19f5008600a81dd0ae60f7c0ba400981260052002c015004e0014014807909ce002401c8779012615c4a2f802128e2083401b800b0076026c3ff88f5065600b4bbb81d48073002407c8751070608c2014c0090ea200142738093005207fc2b3957d0ef21efcafc80190982159c27380932afa0e0c07c851729ce04ac9b78484804300142738093019a1314010803e805300a4a388079042201aa014c1ff0632013400283830481002600285fd285215c41c181d32eb603e403c80090dde00a4013c1f928e20ef2004c00900f201ea004c0050bfa00240e981c9097a51c4106848f28360a0a004c1d30bfa12f4a38820d0012009c14c80450341002600285fb03a617f42eb94290ae212f403c80f90706139c02c8009019a18945da96a501de1ea4ba482a101664d3a004c04b0bf617f4a14857103a6175c07c84bd0706016425c975b00f200242e180390d5a4f0c61c87a30e6201540a6810f004a54e4115805a8073012c2fd85fd285215c40e985d701f212f41c1805909725d6c03c814d0012170c01e853d0d59002607782a700720a8415f878d0011012e2fd85fd03a612f461781770006033471d40278bf6074c2fe85d70a7250a42b8975b00f251c41c184e703e216a40259515004e0f2c1e1805b81fa00b2025cce31a76352c0258d49278634c402e834b11ae24443ad805a80bb1f3402dd6c51a8d012e3e482f911aa0d2a013c253074500161c185fd004e1edc0e9975b00b6012c07c8004804f074cbad805b009650a42b8856f000b0014013405b80362cbc026c0ef01fd012e597801b01de03fc0e985fd2eb60e6c07c8383278a012a01bcd57006d012e0e980f907360e0c2fe975b2e065d94184814b0096139ca6986810906129c25e86570baa5a84123404b8bfa5d6c00f93c50c4e1a02002c06d003200940e985fd2eb6139c0ac804b07060012025c5fd0f760c6c25e8cda804f009c00c93c52b9e451434040498856008a023c1e3250500fe3df81e3007d00462af974100210116a0d938a8087013c03d8e7b0029010602080150996139c1b74041817e07fc0b0807b032e520405880151d66065c26582512c82545c278855d03de11240c480cb041a0bb4160829903ee1794194885110a62bbc418858b054a083a01fc43b018d00f629085110c861c6432786ac801f003c128402f86ca0c8a007c20d001e02c4b8b8014803b27d407f400f841a003c00a80d3049a00f416f400f802a003c28f80ff17da0a24005801501a6019c9bf8295075a01ea000c00105f9003e01e801d002a034c017806700e6003c01f817704a201140ff81a502a20124079810f06da010416480ff03de010cac684490ffe1ff4205885510f620c41e884132fe21e240fb83d108920b240d2815d02ee17941fa820f034e06dc0d896d107b212bc43980c910260bac09b83b506450116007803d003a00541c180ff00162fb40fa8243008a2c6c0fb4045802a034c01781ef062e00b2020c03d001500fe00e80ff007a002c02081ff04a2003c1648043007e027c3ff887b02a204341b680450892104c3c8802c808b005406983e0808300545f6949b01ea03ac593806701260124202803d01a600bc263809303de095400582430086136c0fb84e70ace0b3a007c00f002900fe00a80d3005e024201ed6f1002900de00b891d07490076c1f8885009a007401b9609137211fca4284a309520054069802f17e2184c01e81ff0016010405b8eef007d0106020809b0ffe0cac47a94e303a900fe19b94e300a500f646f804d00ce52bc05e8121008a020201bc01d087a1d4401f801511be4394b8a8014803b0054026806701a60074b04847f290a128c25380c9006e00f4142828f14be011c2ea85470dde19e2023c015003a013423f803700ce128c0649609290a00f41428a5f051e153c0238678807b005406984a300ce03242539749061e10ec25e85dd0a861bbc0168bf105c604b401e4047802a034c3774037802a01340698885003a5824a428bf105c61bbc00a80d3005e18041ea8d6e803b26e400a944701a6006c1718bf100ce4bd4184860b002a019c049804d006e011c97a83092b3e00fc44288df08fe020c253801d2f26161200ec01500ce13a406192f52b3e034c01786690da6268c29785d9003a0f546758d751ae235843e782e0808f005403392f5061213a4acf803f11be013423f848309520af41d180458cd656f201fc885002a034c01780671372051c52f866d3046051c29c8556807b2fc4140401580020792007c0d300f5003610e81c880130b3402d4001801200040fb4009810a26b403040018012005418c800f00e6000400680b5007a09cc99d80e7160e09443c2809c807b011c00a800f0cfe01943d6802c8013003c00a831900e616a4023868f001a002405a803d062651fc0858044807b00340048433062500560428061001e017402380010a362dbc00a80a3063a021c10940158002075412880470cfe) (q (ReplayFast.packedGroup 6 0x184c131836d07aa09e2014c015003200a407f80d3041a00440bc803b01321ff446289f505de5fbc1704021806a006401080290057606407f402980b648a2010c01501a60834008803b035a05e404c87fd106209441a6802c803f005400880d3041a00ec04c87fd10621ffc41c831905a6187415b826326061cbc03a8061040e17ac3f440198dd6005401c83191b820c1c010801902aa4ec432c83208033005418c8dc10072008400f83070036006419082a90526196401484070ce900a600a830700720c646e0802100320c8432c82a90d161a3420e4019802a1a2c34684b90632370401c8021003e00ac18384e700121eecb8181e3004a006448985dd0bf2268c29a85430e3200a433d834907c610fa014c0ff0022184c3a08030803f005400f970302aa0064ae7401f802a0c1c2738321055222741ce806f1306058c00f95ce804300e418c8dc1071a0e243b282b9004200a433c828b0cae00da010c039063237040108029802a0ae4183803306a20b0400880ff2b921ff4462876507120e3418c8dc10072006c069820d00120a2c1a29783091e085c30697ef031e17e407e80290f6e4dba010c0150eca0e241c684e7051618ec01e80212b9e5fe45a2403d87120e343db973900d100de00a942708f61082019c0150022025c00d802b0686038400483cf0712218c15c80d3041a00cc0fd8218806700ac1a1838910c60eec3b28033004a00640874033802a0c1c97a96c10022025c00d80e1001204340d285f9188e00b2015c01500720c646e083070036139c00880970012543c02383932b160c840128355038e0ae416083bb079e0b9c02095d901fe184c44585010de9008e18c81c08043005418386e08023008c0288021065607e40058023005600540048243011e034c10680cf005a604c00281f7098a4d2c00881fe80571bac0ea40238012090c010800b002a008c0278aa103fe0054011819d009e2a84128832b030604fa011c0350656005400480cf04a24b8c0d3802d0486008c99d81fe804707bc0cd97ee80430c64021800a801b07141284009802a2adc01080090dda0032004c0210056008c18c8dc1001200360ea80150042096c01197892e0a0032004c009002a056ca9f806280570054019826a804300543758307004615b4010803d007e13a4370868d00364dbc00a8023060e1bac19e856d004200f401f86dd09d20c646e08059008a00ac0ed8659006d011600a8023007a5a7c02288870b26009427c4045802a008c37580210ada0c1c01e803f008a13a4370868d067a006c18c8dc101fa019c6308d7f01fd011600a86eb060e13a4011856d004200f401f86e10d1a006c7fb403f8f8207a4015403d802a008418c8dc1060e1bac19e84e900b2008c2b6803f007a011425486e127621f0432c865f0056076c01b4045802a0c1c375803f007a0cf427480230632370404a868d0d16011400a83070dd60cf401183191b82150c3af960b00b900fe00a802300ce08a407f403d802a00842748023007e00f404a868d18e65364011404593ca24f201ec01500420c1c37584e9004612a401e86e0807f1bac011934f007b1f04a6c402bad920052010c015060e008c274856d03ba17e4575827112261edc012802080534e1c01487d70fa636ea014cdbd0fb23792011c009002a008c27381dd0ae600d400d83070dd64b8c97a8af3004a00a407f84cd02ae012403380210f7601f42ee87a90a864d3a014c01503ba0c1c97a8019063237042b984e7150601643758107022a1b840aa80aa8047008c01486ed007a00ac0164029804600fc0264023802a00fc01483d50c020c646e084e900360c1c375833d00b209f402286dd0dc21964254806507120eec02587a904a2008caeb8bea80cf016c0984065802a0c646e09335074610acb68817080970e241dd87a904a2008c0254045802a002418c8dc1060e1bac19e84e900364d243e08431066201140b483bb099a09440208343009703042814041802a0c1c375833d06aa0d04173403f802a002401483191b820104067803509d20c1c375833d169a0cec0628059185a09f401287a92ed6094401f87c102d202a40b9403f802a13a41ea86010dc212a40248bea80675e24098402980a200541ea860101a6083401482ef037a0b8401982e9007655240c387fd118a00f400d8327037e1e3479d94f700b6127c28080ff299a4e34509403385360052014c02d007200a41ea860106323704015803301fa4e1c545829f2ad21dc402e83990e761552019c015005600e418c8dc10ebe019c3e080330f7a0f7402e81db0e2603ea019c015138e1f043b2803907aa1804387857700962a7429d8045007e00cc032878d019e3032032c0150066096c18c821d00c9011600a87790632370427493b10f72196402240678c0200ac1ea87a90b5900a600a802905fe0c0c18c8dc100ce5e2409c94ac80cf0054014830703a900a601480518dd600d601a81d4807b014400a4035807a0052014c015007200b4035803500520144033978903a901ae1ea8601270e03f4545801b0f51019e00a825b026200ac006406587aa18041398387076e0e041e0827b04d61e346c68db91b9207242278419090e14ac4258dd504fe199c69f4035802a15342a383eb00720c646e084e90ebe2d1402e86e10f7200d2006c015001a00ca030d8450411) (ReplayFast.packedGroup 4 0x840c08b1280030b4c98182452aca1ffc41c80070446083401d801110aa23d434e9643064a103436884192e8e000200ad8690029000e00192068067382400a4031802a000c0774029a6620052013c00301d1008e00183148043000c133401f8006084a00dc00300f5006600180de802f073400a40138006005a008c7ff15f61fea001c0150026008c001400987b60bbc2b2822e8007000c00494bf065500261f280128007000c23581f880070064004800303f2090c00983e513ea1594008808b0a3e605ca66861301ae014c05098672e95000e00a801300225dd400c80d3041a00ec00482d30006085c0e482ab0cfe5da44fa87f707d2063a001c01500220b4c009977500320024069820d000608dc141856513ea09cc13581810bc6006a001c01500220b4c12680132eea0354069820d0076002433f8003049252d432682a70fee0fa2001c67f0022022c0048003302e27d4309822f044e2b64476974a80070054008801306323704069820d0076025c004864d11da1fdc0448003013d006e3c680268033004c00281f6802707bc00980090485004e009801b0069004e1958035004202c400a801102f2034c106803b01321fdc40d802902ce136c00981ad0ffa20c43ff883905a6007c07f801500ae147c00c80d3041a004401d981713ea))) (q (ReplayFast.packedGroup 3 0xb2004c00100aa001428d85ff029a249413485528003000400480ff0062131c0cf80050a3617fc0a68e3915c6167c00b94c32f9500264fa80018002088c1de40018446083400280150002004c174807f06260a64a5f83a5058e147cc0b814d0c260ddca078a1b11e205dc41b915d021900060028001297e0c341938337001a0512000c08b044608340029817307a184c00480030232088c10680010007006405080d725fe0b340a1400180ae088c10680052aca1ff446280010532008c0018021307a1e342f196cd003d0006ab287fd118a1ffc41c82d30446083401d80050022001c097836d2f5a000400f80230006) (q (ReplayFast.packedGroup 2 0x40f7800f00be00ec00d829928fa1fec3fa8077025e1ffc41c8855058a015c0398097004e506c28f98170946184c003836d021e009401482eb005d002600081ef00120072006c0ff03de0026247800e800b00040f7800f3032604a000c00500560002002c005001200c4019800b04a2006c0ff81f706e2) (ReplayFast.packedGroup 1 0x3f20004a858002800300040064003801600040f7800f30260024002800103de003c00394bf302e0cdc3098002800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40160 : (runProg 6 (evenMask 217) (s40160,get4 s40160 0) p40160).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3951 := (m.poolC true [49] [4, 32] 1 0 (by decide))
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
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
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
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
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
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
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
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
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
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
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
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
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
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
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
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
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
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6251 := (m.poolC false [12, 29] [58] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6413 := (m.poolC false [20, 34] [24] 0 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 45] [58] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6445 := (m.poolC false [20, 63] [24] 0 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6447 := (m.poolC false [20, 63] [58] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h36 h38 h52 h56 h74 h85 h94 h99 h104 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s40160 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3380,Z6944,(R u1 Z3 1)⟩,⟨Z790,Z4222,(R (R Z7573 u21 21) u85 85),Z790⟩,⟨Z1516,(R Z4869 u8 8),Z1516,Z1516⟩,⟨(R (R Z2485 u104 104) u128 128),(R Z5994 u99 99),(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩⟩,⟨⟨(R Z190 u100 100),Z3615,Z7083,(R Z190 u100 100)⟩,⟨(R u27 Z945 27),Z4368,(R (R Z7703 u94 94) u99 99),(R u27 Z945 27)⟩,⟨(R Z1761 u100 100),Z5085,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u37 Z2706 37),(R Z6372 u104 104),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R u74 Z498 74),Z3825,(R (R (R Z7323 u21 21) u85 85) u99 99),(R u74 Z498 74)⟩,⟨Z1181,Z4536,Z1181,Z1181⟩,⟨Z2117,Z5252,Z2117,Z2117⟩,⟨(R u121 Z2931 121),(R Z6620 u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z680,(R Z4048 u8 8),(R Z7445 u104 104),Z680⟩,⟨(R u27 Z1365 27),Z4700,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2341,Z5508,Z2341,Z2341⟩,⟨(R u121 Z3150 121),(R (R Z6816 u21 21) u85 85),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3449,(R (R Z6968 u21 21) u85 85),(R u65 Z23 65)⟩,⟨Z812,Z4256,(R (R Z7595 u21 21) u85 85),Z812⟩,⟨(R u27 Z1565 27),Z4906,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2563 u52 52),Z6063,(R Z2563 u52 52),(R Z2563 u52 52)⟩⟩,⟨⟨Z284,Z3689,(R (R Z7105 u21 21) u85 85),Z284⟩,⟨(R Z1015 u52 52),Z4414,(R Z7758 u128 128),(R Z1015 u52 52)⟩,⟨(R (R u37 Z1888 37) u38 38),Z5129,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2790,(R (R Z6425 u21 21) u85 85),Z2790,Z2790⟩⟩,⟨⟨(R u91 Z546 91),Z3875,(R Z7353 u99 99),(R u91 Z546 91)⟩,⟨Z1212,Z4604,Z1212,Z1212⟩,⟨(R u108 (R u74 Z2159 74) 108),(R Z5309 u56 56),(R u108 (R u74 Z2159 74) 108),(R u108 (R u74 Z2159 74) 108)⟩,⟨(R u57 Z2949 57),Z6725,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z712,Z4088,(R (R Z7491 u21 21) u85 85),Z712⟩,⟨(R u91 Z1392 91),Z4732,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2378,Z5596,Z2378,Z2378⟩,⟨(R (R Z3206 u94 94) u128 128),Z6845,(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3512,Z6999,(R u1 Z41 1)⟩,⟨Z829,Z4292,(R (R (R Z7622 u21 21) u85 85) u128 128),Z829⟩,⟨Z1606,Z4994,Z1606,Z1606⟩,⟨Z2584,Z6130,Z2584,Z2584⟩⟩,⟨⟨Z347,Z3742,Z7135,Z347⟩,⟨Z1095,Z4458,(R Z7789 u99 99),Z1095⟩,⟨(R u101 Z1936 101),Z5173,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R Z2829 u56 56),(R Z6495 u94 94),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u108 (R u74 Z595 74) 108),(R Z3982 u8 8),(R Z7375 u104 104),(R u108 (R u74 Z595 74) 108)⟩,⟨Z1240,Z4638,Z1240,Z1240⟩,⟨(R u108 Z2253 108),Z5403,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z2981 121),Z6769,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z747,Z4126,(R Z7516 u94 94),Z747⟩,⟨(R u91 Z1424 91),(R Z4778 u8 8),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2409,Z5796,Z2409,Z2409⟩,⟨(R Z3260 u128 128),Z6876,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3570,(R Z7026 u128 128),(R u1 Z99 1)⟩,⟨Z906,Z4328,(R Z7657 u99 99),Z906⟩,⟨(R (R Z1655 u94 94) u128 128),Z5060,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u116 Z2677 116),(R (R Z6298 u21 21) u85 85),(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨(R Z401 u104 104),Z3783,(R Z7296 u94 94),(R Z401 u104 104)⟩,⟨(R (R Z1143 u85 85) u94 94),(R Z4500 u56 56),(R (R Z1143 u85 85) u94 94),(R (R Z1143 u85 85) u94 94)⟩,⟨(R u37 Z1973 37),Z5203,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2856,(R (R Z6570 u99 99) u104 104),Z2856,Z2856⟩⟩,⟨⟨Z621,(R Z4018 u8 8),(R (R (R Z7414 u21 21) u85 85) u99 99),Z621⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4668,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u37 Z2285 37),Z5457,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u116 Z3093 116),Z6794,(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z768,Z4178,(R Z7540 u104 104),Z768⟩,⟨(R Z1496 u94 94),(R Z4814 u8 8),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2437,(R Z5859 u56 56),Z2437,Z2437⟩,⟨(R Z3288 u56 56),Z6920,(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3386,Z6949,(R u1 Z7 1)⟩,⟨(R Z799 u8 8),Z4230,(R (R (R Z7578 u21 21) u85 85) u94 94),(R Z799 u8 8)⟩,⟨Z1520,(R Z4883 u8 8),Z1520,Z1520⟩,⟨(R u121 Z2516 121),Z6010,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨Z194,Z3633,Z7089,Z194⟩,⟨(R u91 Z973 91),Z4388,(R Z7736 u99 99),(R u91 Z973 91)⟩,⟨(R u36 Z1775 36),Z5095,(R u36 Z1775 36),(R u36 Z1775 36)⟩,⟨(R u101 Z2734 101),(R Z6400 u128 128),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u74 Z506 74),Z3837,(R (R (R Z7331 u21 21) u85 85) u128 128),(R u74 Z506 74)⟩,⟨Z1193,Z4544,Z1193,Z1193⟩,⟨(R (R Z2141 u10 10) u44 44),Z5256,(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,⟨(R u121 Z2935 121),(R (R Z6628 u104 104) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z687,Z4058,(R (R Z7453 u99 99) u104 104),Z687⟩,⟨(R u91 Z1379 91),Z4708,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2350 u38 38),(R Z5538 u56 56),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3168,(R Z6821 u104 104),Z3168,Z3168⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3465,(R Z6973 u99 99),(R u65 Z27 65)⟩,⟨Z816,Z4264,(R (R (R Z7600 u21 21) u85 85) u99 99),Z816⟩,⟨(R u27 Z1572 27),Z4918,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u116 Z2568 116),(R Z6068 u99 99),(R u116 Z2568 116),(R u116 Z2568 116)⟩⟩,⟨⟨Z293,Z3696,(R Z7110 u104 104),Z293⟩,⟨(R u116 Z1022 116),Z4426,(R Z7767 u128 128),(R u116 Z1022 116)⟩,⟨(R u101 Z1892 101),Z5136,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2797,(R (R Z6438 u21 21) u85 85),Z2797,Z2797⟩⟩,⟨⟨(R u91 Z557 91),Z3882,Z7359,(R u91 Z557 91)⟩,⟨(R (R Z1227 u8 8) u56 56),Z4612,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2170,Z5333,Z2170,Z2170⟩,⟨(R u57 Z2953 57),Z6732,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z725,Z4100,(R (R Z7496 u21 21) u85 85),Z725⟩,⟨(R u27 Z1396 27),(R Z4754 u8 8),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2382,Z5688,Z2382,Z2382⟩,⟨(R (R Z3210 u94 94) u128 128),(R Z6850 u99 99),(R (R Z3210 u94 94) u128 128),(R (R Z3210 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3538,(R Z7004 u99 99),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u65 Z866 65),(R Z4300 u56 56),(R (R (R Z7631 u21 21) u85 85) u128 128),(R u65 Z866 65)⟩,⟨Z1620,Z4999,Z1620,Z1620⟩,⟨Z2592,Z6146,Z2592,Z2592⟩⟩,⟨⟨Z352,Z3749,(R Z7140 u99 99),Z352⟩,⟨Z1109,Z4466,(R Z7803 u104 104),Z1109⟩,⟨(R u101 Z1940 101),Z5178,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2836,(R Z6512 u94 94),Z2836,Z2836⟩⟩,⟨⟨(R u74 Z602 74),(R Z3990 u8 8),(R Z7387 u128 128),(R u74 Z602 74)⟩,⟨Z1244,Z4646,Z1244,Z1244⟩,⟨(R u108 Z2261 108),(R Z5413 u56 56),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6774,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z753,Z4146,(R Z7523 u104 104),Z753⟩,⟨(R u91 Z1428 91),(R Z4787 u8 8),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2416,Z5821,Z2416,Z2416⟩,⟨Z3267,(R Z6883 u128 128),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3577,(R (R Z7055 u21 21) u85 85),(R u65 Z116 65)⟩,⟨Z920,Z4342,(R Z7664 u104 104),Z920⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5067,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u116 Z2684 116),(R Z6318 u104 104),(R u116 Z2684 116),(R u116 Z2684 116)⟩⟩,⟨⟨(R Z405 u104 104),Z3791,Z7308,(R Z405 u104 104)⟩,⟨(R Z1147 u94 94),Z4508,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u101 Z2000 101),Z5211,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2889,(R Z6579 u99 99),Z2889,Z2889⟩⟩,⟨⟨Z647,(R Z4024 u8 8),(R (R Z7420 u21 21) u85 85),Z647⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4676,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2307 101),Z5463,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z3106 57),Z6800,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z773,Z4186,(R (R Z7545 u104 104) u128 128),Z773⟩,⟨Z1503,(R Z4827 u8 8),Z1503,Z1503⟩,⟨Z2444,(R Z5871 u56 56),Z2444,Z2444⟩,⟨Z3331,(R Z6924 u104 104),Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3433,Z6957,(R u1 Z11 1)⟩,⟨Z804,(R Z4240 u56 56),(R (R (R Z7585 u21 21) u85 85) u94 94),Z804⟩,⟨Z1525,(R Z4893 u8 8),Z1525,Z1525⟩,⟨Z2537,Z6030,Z2537,Z2537⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3645,(R (R Z7095 u21 21) u85 85),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u91 Z982 91),Z4398,(R Z7742 u104 104),(R u91 Z982 91)⟩,⟨(R u36 Z1825 36),Z5100,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2762,(R (R Z6412 u21 21) u85 85),Z2762,Z2762⟩⟩,⟨⟨(R u74 Z510 74),Z3860,Z7337,(R u74 Z510 74)⟩,⟨(R Z1197 u85 85),Z4552,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u108 (R u74 Z2147 74) 108),(R Z5294 u56 56),(R u108 (R u74 Z2147 74) 108),(R u108 (R u74 Z2147 74) 108)⟩,⟨(R u121 Z2941 121),Z6713,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u74 Z698 74),Z4066,(R Z7466 u104 104),(R u74 Z698 74)⟩,⟨(R u91 Z1383 91),(R Z4716 u56 56),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2355 u38 38),Z5578,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3174,(R Z6829 u94 94),Z3174,Z3174⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3472,(R (R Z6983 u94 94) u99 99),(R u65 Z31 65)⟩,⟨Z820,Z4272,(R (R (R Z7606 u21 21) u85 85) u104 104),Z820⟩,⟨(R u91 Z1586 91),Z4947,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2574,Z6078,Z2574,Z2574⟩⟩,⟨⟨Z297,Z3712,(R Z7118 u94 94),Z297⟩,⟨Z1029,Z4438,(R (R Z7773 u99 99) u104 104),Z1029⟩,⟨(R u101 Z1896 101),Z5159,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2802,(R (R (R Z6446 u21 21) u85 85) u128 128),Z2802,Z2802⟩⟩,⟨⟨(R Z586 u10 10),Z3888,(R Z7364 u99 99),(R Z586 u10 10)⟩,⟨Z1231,Z4620,Z1231,Z1231⟩,⟨(R Z2194 u44 44),(R Z5348 u56 56),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2973 121),(R Z6740 u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z731,Z4110,Z7502,Z731⟩,⟨(R u27 Z1400 27),(R Z4765 u8 8),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2389,Z5699,Z2389,Z2389⟩,⟨Z3221,(R (R Z6855 u99 99) u128 128),Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3546,(R Z7010 u104 104),(R u65 Z67 65)⟩,⟨Z887,Z4308,(R Z7644 u104 104),Z887⟩,⟨Z1626,Z5042,Z1626,Z1626⟩,⟨(R Z2616 u52 52),(R (R Z6242 u21 21) u85 85),(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨Z384,Z3756,(R Z7147 u104 104),Z384⟩,⟨Z1113,Z4480,(R Z7809 u104 104),Z1113⟩,⟨(R u37 Z1959 37),Z5185,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2840,(R Z6540 u104 104),Z2840,Z2840⟩⟩,⟨⟨(R u108 (R u74 Z606 74) 108),(R Z3998 u8 8),Z7401,(R u108 (R u74 Z606 74) 108)⟩,⟨Z1249,Z4654,Z1249,Z1249⟩,⟨(R u108 (R Z2270 u100 100) 108),Z5432,(R u108 (R Z2270 u100 100) 108),(R u108 (R Z2270 u100 100) 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6783,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z758,Z4158,Z7529,Z758⟩,⟨Z1447,(R Z4804 u8 8),Z1447,Z1447⟩,⟨Z2427,(R Z5843 u56 56),Z2427,Z2427⟩,⟨Z3274,Z6891,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3591,(R Z7059 u99 99),(R Z139 u99 99)⟩,⟨Z930,Z4352,Z7676,Z930⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5071,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u116 (R Z2694 u100 100) 116),Z6355,(R u116 (R Z2694 u100 100) 116),(R u116 (R Z2694 u100 100) 116)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3813,(R Z7312 u104 104),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1158,Z4520,Z1158,Z1158⟩,⟨(R u57 Z2067 57),Z5221,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2915 57),(R Z6592 u99 99),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z668,(R Z4032 u8 8),(R Z7426 u104 104),Z668⟩,⟨(R Z1330 u10 10),Z4684,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u101 Z2316 101),Z5491,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z3132 121),(R (R Z6806 u21 21) u85 85),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z777,Z4194,Z7559,Z777⟩,⟨Z1507,(R Z4842 u8 8),Z1507,Z1507⟩,⟨Z2451,Z5969,Z2451,Z2451⟩,⟨Z3339,(R Z6931 u128 128),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3439,(R (R (R Z6962 u21 21) u85 85) u99 99),(R u65 Z19 65)⟩,⟨Z808,Z4248,(R (R (R Z7589 u21 21) u85 85) u104 104),Z808⟩,⟨(R u27 Z1558 27),(R (R Z4900 u8 8) u56 56),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2558,(R (R Z6052 u21 21) u85 85),Z2558,Z2558⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3661,(R (R (R Z7099 u21 21) u85 85) u104 104),(R (R Z269 u8 8) u38 38)⟩,⟨Z1001,(R Z4406 u56 56),(R (R Z7747 u104 104) u128 128),Z1001⟩,⟨(R (R (R u36 Z1844 36) u44 44) u52 52),Z5119,(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R (R u36 Z1844 36) u44 44) u52 52)⟩,⟨(R (R Z2777 u38 38) u56 56),(R (R (R Z6417 u21 21) u85 85) u104 104),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R u27 Z522 27),Z3864,(R (R Z7344 u94 94) u99 99),(R u27 Z522 27)⟩,⟨Z1201,Z4596,Z1201,Z1201⟩,⟨(R u108 Z2155 108),Z5300,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2945 121),(R Z6720 u94 94),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u74 Z704 74),Z4076,(R Z7482 u128 128),(R u74 Z704 74)⟩,⟨(R u91 Z1388 91),Z4724,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2371,Z5592,Z2371,Z2371⟩,⟨Z3183,(R Z6839 u99 99),Z3183,Z3183⟩⟩⟩,⟨⟨⟨Z35,Z3495,(R Z6993 u104 104),Z35⟩,⟨Z824,Z4284,(R (R (R (R Z7611 u21 21) u85 85) u104 104) u128 128),Z824⟩,⟨(R u91 Z1596 91),Z4983,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u116 Z2580 116),(R Z6098 u128 128),(R u116 Z2580 116),(R u116 Z2580 116)⟩⟩,⟨⟨(R Z323 u8 8),Z3719,(R Z7129 u104 104),(R Z323 u8 8)⟩,⟨(R u116 Z1033 116),Z4448,(R Z7784 u99 99),(R u116 Z1033 116)⟩,⟨(R u101 Z1901 101),(R Z5168 u56 56),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2806,(R Z6460 u99 99),Z2806,Z2806⟩⟩,⟨⟨(R Z590 u44 44),(R Z3974 u8 8),(R (R Z7369 u99 99) u128 128),(R Z590 u44 44)⟩,⟨Z1236,Z4628,Z1236,Z1236⟩,⟨(R u108 Z2203 108),Z5398,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z2977 121),Z6746,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z735,Z4118,Z7509,Z735⟩,⟨(R u27 Z1404 27),(R Z4771 u8 8),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2403,Z5736,Z2403,Z2403⟩,⟨Z3252,Z6869,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3563,(R (R Z7015 u104 104) u128 128),(R u65 Z71 65)⟩,⟨Z899,Z4316,Z7650,Z899⟩,⟨Z1640,Z5049,Z1640,Z1640⟩,⟨(R u116 Z2627 116),(R Z6258 u99 99),(R u116 Z2627 116),(R u116 Z2627 116)⟩⟩,⟨⟨Z391,Z3763,(R Z7162 u128 128),Z391⟩,⟨Z1134,Z4490,(R (R Z7817 u104 104) u128 128),Z1134⟩,⟨(R u37 Z1969 37),Z5190,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2851,Z6558,Z2851,Z2851⟩⟩,⟨⟨(R u108 Z610 108),(R Z4006 u8 8),(R Z7410 u128 128),(R u108 Z610 108)⟩,⟨Z1253,(R Z4660 u56 56),Z1253,Z1253⟩,⟨(R u108 (R Z2274 u100 100) 108),Z5443,(R u108 (R Z2274 u100 100) 108),(R u108 (R Z2274 u100 100) 108)⟩,⟨(R (R Z3073 u44 44) u52 52),Z6790,(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨Z763,Z4168,(R Z7534 u99 99),Z763⟩,⟨(R Z1473 u21 21),(R (R Z4809 u8 8) u56 56),(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2432,(R Z5848 u56 56),Z2432,Z2432⟩,⟨Z3283,Z6896,Z3283,Z3283⟩⟩⟩,⟨⟨⟨Z172,Z3602,(R Z7074 u104 104),Z172⟩,⟨Z934,Z4360,(R Z7694 u94 94),Z934⟩,⟨(R Z1737 u38 38),Z5076,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u116 (R Z2698 u100 100) 116),(R Z6366 u99 99),(R u116 (R Z2698 u100 100) 116),(R u116 (R Z2698 u100 100) 116)⟩⟩,⟨⟨(R u65 Z447 65),Z3818,(R Z7319 u128 128),(R u65 Z447 65)⟩,⟨(R Z1170 u21 21),Z4528,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u121 Z2096 121),Z5241,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2926 57),(R Z6608 u104 104),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z673,(R Z4040 u8 8),(R Z7434 u94 94),Z673⟩,⟨(R u74 Z1353 74),Z4692,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2325,(R Z5504 u56 56),Z2325,Z2325⟩,⟨(R u121 Z3142 121),(R (R (R Z6810 u21 21) u85 85) u104 104),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z783,Z4210,(R (R Z7568 u21 21) u85 85),Z783⟩,⟨Z1511,(R (R Z4855 u8 8) u56 56),Z1511,Z1511⟩,⟨(R u108 Z2462 108),(R (R Z5980 u21 21) u85 85),(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3373,Z6936,Z3373,Z3373⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3382,(R (R Z6946 u21 21) u85 85),(R u1 Z4 1)⟩,⟨Z793,Z4224,(R (R Z7575 u21 21) u85 85),Z793⟩,⟨Z1517,(R (R Z4872 u8 8) u56 56),Z1517,Z1517⟩,⟨Z2488,(R Z5998 u104 104),Z2488,Z2488⟩⟩,⟨⟨(R Z191 u100 100),Z3616,Z7085,(R Z191 u100 100)⟩,⟨(R u27 Z954 27),Z4370,(R Z7721 u94 94),(R u27 Z954 27)⟩,⟨(R Z1762 u100 100),Z5086,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u37 Z2708 37),Z6378,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u74 Z499 74),Z3830,(R (R (R Z7324 u21 21) u85 85) u104 104),(R u74 Z499 74)⟩,⟨Z1182,(R Z4538 u56 56),Z1182,Z1182⟩,⟨(R Z2138 u44 44),Z5253,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 Z2932 121),(R Z6621 u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z681,Z4050,Z7447,Z681⟩,⟨(R u27 Z1374 27),Z4702,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2342,Z5516,Z2342,Z2342⟩,⟨Z3155,(R (R (R Z6817 u21 21) u85 85) u128 128),Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3456,(R (R Z6969 u21 21) u85 85),(R u65 Z24 65)⟩,⟨Z813,Z4258,(R (R (R Z7596 u21 21) u85 85) u128 128),Z813⟩,⟨(R u27 Z1566 27),Z4909,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2564 u52 52),Z6064,(R Z2564 u52 52),(R Z2564 u52 52)⟩⟩,⟨⟨Z285,Z3690,(R (R (R Z7106 u21 21) u85 85) u128 128),Z285⟩,⟨Z1018,Z4416,Z7761,Z1018⟩,⟨(R u101 Z1889 101),Z5132,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2792,(R (R Z6426 u21 21) u85 85),Z2792,Z2792⟩⟩,⟨⟨(R u91 Z550 91),Z3879,(R Z7354 u104 104),(R u91 Z550 91)⟩,⟨(R Z1222 u8 8),(R Z4606 u56 56),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2160,Z5310,Z2160,Z2160⟩,⟨(R u57 Z2950 57),Z6728,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u74 Z715 74),Z4094,(R (R (R Z7492 u21 21) u85 85) u99 99),(R u74 Z715 74)⟩,⟨(R u91 Z1393 91),(R Z4736 u8 8),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2379,(R Z5604 u56 56),Z2379,Z2379⟩,⟨(R (R Z3207 u94 94) u128 128),Z6846,(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3514,(R Z7000 u128 128),(R u1 Z42 1)⟩,⟨Z830,Z4294,(R (R Z7625 u21 21) u85 85),Z830⟩,⟨Z1616,Z4995,Z1616,Z1616⟩,⟨Z2585,(R Z6134 u99 99),Z2585,Z2585⟩⟩,⟨⟨Z348,Z3743,(R Z7136 u128 128),Z348⟩,⟨Z1106,Z4460,(R (R Z7790 u99 99) u128 128),Z1106⟩,⟨(R u101 Z1937 101),(R Z5174 u56 56),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R Z2830 u56 56),(R Z6496 u94 94),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z596,(R Z3984 u8 8),(R (R Z7376 u104 104) u128 128),Z596⟩,⟨Z1241,Z4640,Z1241,Z1241⟩,⟨(R u108 Z2255 108),Z5406,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z2982 121),(R Z6770 u99 99),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z749,Z4128,(R Z7517 u94 94),Z749⟩,⟨(R u91 Z1425 91),(R (R Z4780 u8 8) u56 56),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2411,(R Z5798 u56 56),Z2411,Z2411⟩,⟨(R Z3262 u128 128),(R Z6877 u128 128),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3572,Z7029,(R u1 Z100 1)⟩,⟨Z908,Z4334,(R Z7658 u99 99),Z908⟩,⟨(R (R Z1656 u94 94) u128 128),Z5061,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u116 Z2678 116),(R Z6306 u94 94),(R u116 Z2678 116),(R u116 Z2678 116)⟩⟩,⟨⟨(R Z402 u104 104),Z3784,Z7297,(R Z402 u104 104)⟩,⟨(R Z1144 u85 85),Z4502,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u37 Z1974 37),(R Z5204 u56 56),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2857,(R (R Z6572 u99 99) u104 104),Z2857,Z2857⟩⟩,⟨⟨Z624,(R Z4020 u8 8),(R (R (R Z7415 u21 21) u85 85) u104 104),Z624⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4670,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u37 Z2287 37),(R Z5460 u56 56),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u108 Z3094 108),(R Z6795 u94 94),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z770,Z4180,(R Z7541 u104 104),Z770⟩,⟨(R (R Z1498 u85 85) u94 94),(R Z4815 u8 8),(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨Z2438,Z5866,Z2438,Z2438⟩,⟨(R Z3290 u56 56),(R Z6921 u94 94),(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3388,(R Z6950 u99 99),(R u1 Z8 1)⟩,⟨(R Z801 u8 8),Z4232,(R (R (R (R Z7579 u21 21) u85 85) u94 94) u99 99),(R Z801 u8 8)⟩,⟨Z1521,(R (R Z4885 u8 8) u56 56),Z1521,Z1521⟩,⟨(R u121 Z2523 121),Z6018,(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3635,Z7090,(R u37 (R u1 Z201 1) 37)⟩,⟨(R u91 Z977 91),Z4390,(R Z7738 u99 99),(R u91 Z977 91)⟩,⟨Z1791,Z5096,Z1791,Z1791⟩,⟨(R u101 Z2738 101),(R (R Z6402 u21 21) u85 85),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u74 Z507 74),Z3854,Z7333,(R u74 Z507 74)⟩,⟨Z1194,Z4546,Z1194,Z1194⟩,⟨(R (R Z2143 u10 10) u44 44),(R Z5264 u56 56),(R (R Z2143 u10 10) u44 44),(R (R Z2143 u10 10) u44 44)⟩,⟨(R u121 Z2936 121),Z6654,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z691,Z4060,(R Z7462 u104 104),Z691⟩,⟨(R u91 Z1380 91),(R Z4710 u56 56),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2351 u38 38),(R Z5568 u56 56),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3169,Z6823,Z3169,Z3169⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3467,(R Z6974 u104 104),(R u65 Z28 65)⟩,⟨Z817,Z4266,(R (R (R Z7602 u21 21) u85 85) u99 99),Z817⟩,⟨(R u91 Z1580 91),Z4939,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u116 Z2570 116),(R Z6070 u104 104),(R u116 Z2570 116),(R u116 Z2570 116)⟩⟩,⟨⟨Z294,Z3703,Z7112,Z294⟩,⟨(R u116 Z1025 116),Z4428,(R Z7768 u128 128),(R u116 Z1025 116)⟩,⟨(R u101 Z1893 101),(R Z5144 u56 56),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2799,(R (R Z6440 u21 21) u85 85),Z2799,Z2799⟩⟩,⟨⟨(R u91 Z558 91),Z3883,Z7360,(R u91 Z558 91)⟩,⟨Z1228,Z4614,Z1228,Z1228⟩,⟨Z2188,Z5340,Z2188,Z2188⟩,⟨(R u57 Z2954 57),(R (R Z6735 u21 21) u85 85),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z726,Z4102,(R (R Z7498 u21 21) u85 85),Z726⟩,⟨(R u27 Z1397 27),(R Z4759 u8 8),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2385,(R Z5689 u56 56),Z2385,Z2385⟩,⟨Z3211,(R Z6851 u99 99),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3539,(R Z7006 u99 99),(R u65 Z64 65)⟩,⟨(R Z878 u85 85),Z4302,(R (R (R Z7632 u21 21) u85 85) u128 128),(R Z878 u85 85)⟩,⟨Z1621,Z5000,Z1621,Z1621⟩,⟨Z2594,Z6158,Z2594,Z2594⟩⟩,⟨⟨Z380,Z3750,(R Z7142 u99 99),Z380⟩,⟨Z1110,Z4468,(R Z7805 u104 104),Z1110⟩,⟨(R u101 Z1941 101),(R Z5179 u56 56),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2837,(R Z6534 u99 99),Z2837,Z2837⟩⟩,⟨⟨(R u74 Z603 74),(R Z3992 u8 8),(R Z7391 u128 128),(R u74 Z603 74)⟩,⟨Z1245,Z4648,Z1245,Z1245⟩,⟨(R u108 Z2262 108),(R Z5414 u56 56),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6779,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z754,Z4148,Z7525,Z754⟩,⟨(R u91 Z1429 91),(R (R Z4795 u8 8) u56 56),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2417,Z5829,Z2417,Z2417⟩,⟨Z3268,Z6887,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3578,Z7056,(R u65 Z117 65)⟩,⟨Z922,Z4344,(R Z7665 u104 104),Z922⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5068,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u116 Z2686 116),(R Z6320 u104 104),(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨Z406,Z3792,(R Z7309 u94 94),Z406⟩,⟨Z1148,Z4510,Z1148,Z1148⟩,⟨(R (R Z2009 u99 99) u104 104),Z5214,(R (R Z2009 u99 99) u104 104),(R (R Z2009 u99 99) u104 104)⟩,⟨(R u116 Z2892 116),(R Z6580 u99 99),(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨Z648,(R Z4026 u8 8),(R (R Z7421 u21 21) u85 85),Z648⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z4678 u56 56),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2310 101),Z5481,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z3111 57),Z6803,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z774,Z4188,Z7552,Z774⟩,⟨Z1504,(R Z4831 u8 8),Z1504,Z1504⟩,⟨Z2445,Z5954,Z2445,Z2445⟩,⟨Z3333,Z6926,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3434,(R (R Z6959 u21 21) u85 85),(R u1 Z15 1)⟩,⟨Z805,Z4242,(R (R (R Z7586 u21 21) u85 85) u94 94),Z805⟩,⟨Z1526,(R (R Z4894 u8 8) u56 56),Z1526,Z1526⟩,⟨Z2541,Z6038,Z2541,Z2541⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3656,(R (R (R Z7096 u21 21) u85 85) u94 94),(R u101 (R u65 Z233 65) 101)⟩,⟨Z985,Z4400,(R Z7743 u104 104),Z985⟩,⟨(R u36 Z1831 36),Z5103,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2771,(R (R (R Z6413 u21 21) u85 85) u99 99),Z2771,Z2771⟩⟩,⟨⟨(R u74 Z511 74),Z3861,Z7338,(R u74 Z511 74)⟩,⟨(R Z1198 u85 85),Z4590,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2148,Z5295,Z2148,Z2148⟩,⟨(R u121 Z2942 121),Z6717,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z699,Z4068,(R (R Z7467 u104 104) u128 128),Z699⟩,⟨(R u91 Z1384 91),(R Z4718 u56 56),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2358,Z5579,Z2358,Z2358⟩,⟨Z3175,(R (R Z6830 u94 94) u99 99),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3475,(R Z6986 u94 94),(R u65 Z32 65)⟩,⟨Z821,Z4278,(R (R (R Z7607 u21 21) u85 85) u104 104),Z821⟩,⟨(R u91 Z1590 91),(R Z4962 u56 56),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2577,Z6081,Z2577,Z2577⟩⟩,⟨⟨Z298,Z3713,(R (R Z7119 u94 94) u99 99),Z298⟩,⟨(R u116 Z1030 116),Z4442,(R (R Z7774 u99 99) u104 104),(R u116 Z1030 116)⟩,⟨(R u101 Z1897 101),(R Z5161 u56 56),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2803,(R (R (R Z6447 u21 21) u85 85) u128 128),Z2803,Z2803⟩⟩,⟨⟨(R (R Z587 u10 10) u44 44),Z3890,(R Z7365 u99 99),(R (R Z587 u10 10) u44 44)⟩,⟨Z1232,Z4622,Z1232,Z1232⟩,⟨(R Z2195 u44 44),Z5349,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z2974 121),Z6742,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z732,Z4112,(R Z7503 u99 99),Z732⟩,⟨(R u27 Z1401 27),(R Z4766 u8 8),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2392,Z5700,Z2392,Z2392⟩,⟨Z3234,(R Z6857 u104 104),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3548,(R Z7011 u104 104),(R u65 Z68 65)⟩,⟨Z894,Z4310,Z7646,Z894⟩,⟨Z1627,Z5044,Z1627,Z1627⟩,⟨(R Z2618 u52 52),(R Z6250 u94 94),(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨Z385,Z3757,(R (R Z7151 u104 104) u128 128),Z385⟩,⟨Z1114,Z4484,(R Z7810 u104 104),Z1114⟩,⟨(R u37 Z1960 37),(R Z5187 u56 56),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2841,Z6546,Z2841,Z2841⟩⟩,⟨⟨(R u108 (R u74 Z607 74) 108),(R Z4000 u8 8),(R Z7402 u99 99),(R u108 (R u74 Z607 74) 108)⟩,⟨Z1250,Z4656,Z1250,Z1250⟩,⟨(R u108 (R Z2271 u100 100) 108),Z5436,(R u108 (R Z2271 u100 100) 108),(R u108 (R Z2271 u100 100) 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z6784 u99 99),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z759,Z4162,(R Z7530 u128 128),Z759⟩,⟨(R Z1468 u21 21),(R Z4806 u8 8),(R Z1468 u21 21),(R Z1468 u21 21)⟩,⟨Z2429,Z5844,Z2429,Z2429⟩,⟨Z3276,(R Z6892 u99 99),Z3276,Z3276⟩⟩⟩,⟨⟨⟨Z141,Z3593,(R (R Z7069 u21 21) u85 85),Z141⟩,⟨Z931,(R Z4354 u56 56),Z7680,Z931⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5072,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u116 Z2695 116),(R Z6358 u94 94),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3814,Z7314,(R u74 (R u65 Z437 65) 74)⟩,⟨Z1167,Z4522,Z1167,Z1167⟩,⟨(R u57 Z2083 57),(R Z5231 u56 56),(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨(R u57 Z2916 57),(R Z6594 u99 99),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z669,(R (R Z4034 u8 8) u56 56),Z7428,Z669⟩,⟨(R Z1331 u10 10),Z4686,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u101 Z2317 101),Z5492,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z3136 121),(R (R (R Z6807 u21 21) u85 85) u94 94),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z778,Z4196,(R Z7560 u128 128),Z778⟩,⟨Z1508,(R (R Z4845 u8 8) u56 56),Z1508,Z1508⟩,⟨Z2455,Z5970,Z2455,Z2455⟩,⟨Z3341,(R (R Z6933 u21 21) u85 85),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3441,(R (R (R Z6963 u21 21) u85 85) u104 104),(R u65 Z20 65)⟩,⟨Z809,Z4250,(R (R Z7591 u21 21) u85 85),Z809⟩,⟨(R u27 Z1559 27),(R Z4901 u8 8),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2559,(R Z6058 u94 94),Z2559,Z2559⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3663,(R (R Z7101 u21 21) u85 85),(R (R Z270 u8 8) u38 38)⟩,⟨(R Z1011 u52 52),(R Z4408 u56 56),Z7754,(R Z1011 u52 52)⟩,⟨(R u37 Z1879 37),Z5122,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2778 u38 38),(R (R (R Z6418 u21 21) u85 85) u104 104),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u27 Z531 27),Z3866,(R Z7347 u94 94),(R u27 Z531 27)⟩,⟨Z1202,Z4598,Z1202,Z1202⟩,⟨(R u108 (R u74 Z2156 74) 108),Z5304,(R u108 (R u74 Z2156 74) 108),(R u108 (R u74 Z2156 74) 108)⟩,⟨Z2946,Z6721,Z2946,Z2946⟩⟩,⟨⟨Z706,Z4078,Z7486,Z706⟩,⟨(R u91 Z1389 91),Z4726,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2374,Z5593,Z2374,Z2374⟩,⟨Z3192,(R Z6840 u104 104),Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3508,Z6995,(R u1 Z36 1)⟩,⟨Z825,Z4286,(R (R Z7618 u21 21) u85 85),Z825⟩,⟨(R u91 Z1597 91),Z4985,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u116 Z2581 116),Z6106,(R u116 Z2581 116),(R u116 Z2581 116)⟩⟩,⟨⟨(R Z324 u8 8),Z3721,Z7131,(R Z324 u8 8)⟩,⟨(R u116 Z1034 116),Z4450,(R Z7785 u99 99),(R u116 Z1034 116)⟩,⟨(R u101 Z1902 101),Z5170,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2821,(R Z6464 u104 104),Z2821,Z2821⟩⟩,⟨⟨(R (R Z591 u10 10) u44 44),(R Z3976 u8 8),(R Z7371 u104 104),(R (R Z591 u10 10) u44 44)⟩,⟨Z1237,Z4630,Z1237,Z1237⟩,⟨(R Z2222 u99 99),(R Z5399 u56 56),(R Z2222 u99 99),(R Z2222 u99 99)⟩,⟨(R u121 Z2978 121),Z6764,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z739,Z4120,Z7510,Z739⟩,⟨(R u91 Z1421 91),(R Z4772 u8 8),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2404,(R Z5747 u56 56),Z2404,Z2404⟩,⟨Z3257,Z6871,Z3257,Z3257⟩⟩⟩,⟨⟨⟨Z88,Z3564,Z7022,Z88⟩,⟨Z901,Z4320,(R (R Z7652 u99 99) u104 104),Z901⟩,⟨Z1649,(R Z5053 u56 56),Z1649,Z1649⟩,⟨(R Z2646 u99 99),(R Z6264 u104 104),(R Z2646 u99 99),(R Z2646 u99 99)⟩⟩,⟨⟨Z393,Z3775,Z7165,Z393⟩,⟨Z1137,Z4492,Z7835,Z1137⟩,⟨(R u37 Z1970 37),Z5192,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2853,Z6560,Z2853,Z2853⟩⟩,⟨⟨(R u108 Z611 108),(R Z4008 u8 8),(R (R Z7411 u21 21) u85 85),(R u108 Z611 108)⟩,⟨Z1254,Z4662,Z1254,Z1254⟩,⟨(R u108 (R Z2275 u100 100) 108),Z5447,(R u108 (R Z2275 u100 100) 108),(R u108 (R Z2275 u100 100) 108)⟩,⟨(R Z3074 u52 52),Z6791,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z764,Z4170,(R Z7536 u99 99),Z764⟩,⟨Z1489,(R Z4810 u8 8),Z1489,Z1489⟩,⟨Z2433,(R Z5849 u56 56),Z2433,Z2433⟩,⟨(R Z3285 u56 56),Z6899,(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩⟩,⟨⟨⟨Z184,Z3603,Z7076,Z184⟩,⟨Z935,Z4362,(R Z7695 u94 94),Z935⟩,⟨Z1755,Z5081,Z1755,Z1755⟩,⟨(R u116 (R Z2699 u100 100) 116),(R Z6369 u104 104),(R u116 (R Z2699 u100 100) 116),(R u116 (R Z2699 u100 100) 116)⟩⟩,⟨⟨(R u65 Z450 65),Z3820,(R (R Z7320 u21 21) u85 85),(R u65 Z450 65)⟩,⟨Z1173,Z4530,Z1173,Z1173⟩,⟨(R u121 Z2106 121),Z5242,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2928 57),(R Z6610 u104 104),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z674,(R Z4042 u8 8),(R Z7438 u94 94),Z674⟩,⟨(R Z1355 u94 94),(R Z4694 u56 56),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2329,(R Z5505 u56 56),Z2329,Z2329⟩,⟨(R u121 Z3143 121),(R (R Z6812 u21 21) u85 85),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z784,Z4212,(R (R (R Z7569 u21 21) u85 85) u99 99),Z784⟩,⟨Z1512,(R Z4856 u8 8),Z1512,Z1512⟩,⟨Z2465,Z5982,Z2465,Z2465⟩,⟨Z3375,(R Z6937 u99 99),Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3384,Z6947,(R u1 Z5 1)⟩,⟨Z796,Z4226,(R (R Z7576 u21 21) u85 85),Z796⟩,⟨Z1518,(R Z4876 u8 8),Z1518,Z1518⟩,⟨(R u57 Z2490 57),Z6006,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R Z192 u100 100),Z3619,(R Z7086 u99 99),(R Z192 u100 100)⟩,⟨(R u91 Z967 91),Z4378,(R (R Z7733 u99 99) u104 104),(R u91 Z967 91)⟩,⟨Z1763,Z5088,Z1763,Z1763⟩,⟨(R u101 Z2729 101),Z6392,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u74 Z501 74),Z3833,(R (R Z7326 u21 21) u85 85),(R u74 Z501 74)⟩,⟨Z1183,(R Z4540 u56 56),Z1183,Z1183⟩,⟨(R (R Z2139 u10 10) u44 44),(R Z5254 u56 56),(R (R Z2139 u10 10) u44 44),(R (R Z2139 u10 10) u44 44)⟩,⟨(R u121 Z2933 121),(R Z6623 u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z685,Z4052,Z7448,Z685⟩,⟨(R u27 Z1377 27),Z4704,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2345,Z5526,Z2345,Z2345⟩,⟨Z3158,Z6819,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3460,(R (R (R Z6970 u21 21) u85 85) u128 128),(R u65 Z25 65)⟩,⟨Z814,Z4260,(R (R (R (R Z7597 u21 21) u85 85) u99 99) u104 104),Z814⟩,⟨(R u27 Z1570 27),Z4915,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2565 u52 52),(R Z6065 u99 99),(R Z2565 u52 52),(R Z2565 u52 52)⟩⟩,⟨⟨Z287,Z3692,Z7108,Z287⟩,⟨(R u116 Z1019 116),Z4420,(R Z7762 u128 128),(R u116 Z1019 116)⟩,⟨(R u101 Z1890 101),(R Z5134 u56 56),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2794,(R (R Z6428 u21 21) u85 85),Z2794,Z2794⟩⟩,⟨⟨(R u91 Z554 91),Z3880,Z7356,(R u91 Z554 91)⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z4608 u56 56),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u74 Z2161 74),Z5327,(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨(R u57 Z2951 57),Z6729,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z721 u94 94),Z4096,(R (R (R Z7493 u21 21) u85 85) u104 104),(R Z721 u94 94)⟩,⟨Z1394,(R Z4752 u8 8),Z1394,Z1394⟩,⟨Z2380,Z5644,Z2380,Z2380⟩,⟨(R (R Z3208 u94 94) u128 128),(R Z6847 u128 128),(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3515,(R (R Z7001 u99 99) u104 104),(R u1 Z45 1)⟩,⟨(R u1 Z833 1),Z4296,(R (R (R Z7626 u21 21) u85 85) u128 128),(R u1 Z833 1)⟩,⟨Z1617,Z4996,Z1617,Z1617⟩,⟨Z2586,(R Z6136 u99 99),Z2586,Z2586⟩⟩,⟨⟨Z349,Z3746,(R (R Z7137 u99 99) u104 104),Z349⟩,⟨Z1107,Z4462,(R Z7794 u99 99),Z1107⟩,⟨(R u101 Z1938 101),Z5176,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R Z2831 u56 56),(R (R Z6498 u94 94) u99 99),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u108 Z598 108),(R Z3986 u8 8),Z7383,(R u108 Z598 108)⟩,⟨Z1242,Z4642,Z1242,Z1242⟩,⟨(R u108 Z2256 108),Z5409,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨Z2998,(R Z6771 u104 104),Z2998,Z2998⟩⟩,⟨⟨Z751,Z4140,(R Z7520 u94 94),Z751⟩,⟨(R u91 Z1426 91),(R Z4782 u8 8),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2414,Z5805,Z2414,Z2414⟩,⟨Z3263,Z6881,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3574,Z7034,(R u1 Z101 1)⟩,⟨Z909,Z4336,(R Z7661 u104 104),Z909⟩,⟨(R Z1657 u128 128),Z5065,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u116 Z2680 116),(R Z6314 u99 99),(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨(R Z403 u104 104),Z3786,(R Z7299 u104 104),(R Z403 u104 104)⟩,⟨(R (R Z1145 u85 85) u94 94),Z4504,(R (R Z1145 u85 85) u94 94),(R (R Z1145 u85 85) u94 94)⟩,⟨(R u101 Z1998 101),Z5205,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2858,(R Z6577 u99 99),Z2858,Z2858⟩⟩,⟨⟨Z640,(R Z4022 u8 8),(R (R Z7417 u21 21) u85 85),Z640⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4672,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u37 Z2291 37),Z5461,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u116 (R u108 Z3098 108) 116),Z6796,(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨Z771,Z4182,(R Z7543 u104 104),Z771⟩,⟨Z1501,(R Z4819 u8 8),Z1501,Z1501⟩,⟨Z2439,(R Z5869 u56 56),Z2439,Z2439⟩,⟨Z3317,Z6922,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3390,(R Z6951 u104 104),(R u1 Z9 1)⟩,⟨(R Z802 u8 8),Z4234,(R (R (R (R Z7580 u21 21) u85 85) u94 94) u104 104),(R Z802 u8 8)⟩,⟨Z1522,(R Z4887 u8 8),Z1522,Z1522⟩,⟨(R u121 Z2529 121),Z6022,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3641,Z7092,(R u37 (R u1 Z207 1) 37)⟩,⟨(R u91 Z979 91),Z4394,(R Z7739 u99 99),(R u91 Z979 91)⟩,⟨(R u36 Z1819 36),(R Z5098 u56 56),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u101 Z2740 101),(R (R (R Z6406 u21 21) u85 85) u94 94),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u74 Z508 74),Z3858,(R Z7334 u99 99),(R u74 Z508 74)⟩,⟨(R Z1195 u85 85),Z4548,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u108 Z2144 108),Z5292,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2939 121),Z6666,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z694 u10 10),Z4062,(R Z7463 u104 104),(R Z694 u10 10)⟩,⟨(R u91 Z1381 91),(R Z4712 u56 56),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2353 u38 38),Z5570,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3172,Z6826,Z3172,Z3172⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3469,Z6980,(R u65 Z29 65)⟩,⟨Z818,Z4268,(R (R (R Z7603 u21 21) u85 85) u99 99),Z818⟩,⟨(R u91 Z1584 91),Z4940,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u116 Z2571 116),(R Z6072 u104 104),(R u116 Z2571 116),(R u116 Z2571 116)⟩⟩,⟨⟨Z295,Z3707,Z7113,Z295⟩,⟨Z1027,Z4434,(R (R Z7770 u99 99) u104 104),Z1027⟩,⟨(R u101 Z1894 101),Z5146,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2800,(R (R Z6442 u21 21) u85 85),Z2800,Z2800⟩⟩,⟨⟨Z560,Z3884,(R Z7361 u128 128),Z560⟩,⟨Z1229,Z4616,Z1229,Z1229⟩,⟨(R Z2191 u44 44),Z5341,(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨(R u57 Z2955 57),Z6736,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z728,(R Z4106 u56 56),(R (R Z7499 u21 21) u85 85),Z728⟩,⟨(R u27 Z1398 27),(R Z4762 u8 8),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2386,Z5693,Z2386,Z2386⟩,⟨Z3219,(R Z6853 u99 99),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3540,(R Z7007 u99 99),(R u65 Z65 65)⟩,⟨Z883,Z4304,(R Z7633 u94 94),Z883⟩,⟨Z1622,Z5036,Z1622,Z1622⟩,⟨Z2613,(R Z6166 u128 128),Z2613,Z2613⟩⟩,⟨⟨Z381,Z3752,(R Z7143 u99 99),Z381⟩,⟨Z1111,Z4470,(R Z7806 u104 104),Z1111⟩,⟨(R Z1957 u104 104),Z5181,(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨Z2838,(R Z6536 u99 99),Z2838,Z2838⟩⟩,⟨⟨(R u108 (R u74 Z604 74) 108),(R Z3994 u8 8),(R (R Z7398 u21 21) u85 85),(R u108 (R u74 Z604 74) 108)⟩,⟨Z1246,Z4650,Z1246,Z1246⟩,⟨(R u108 Z2265 108),Z5420,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z6780 u21 21) u85 85),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z755,Z4154,Z7526,Z755⟩,⟨(R u91 Z1430 91),(R Z4799 u8 8),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2418,(R Z5833 u56 56),Z2418,Z2418⟩,⟨Z3270,(R (R Z6888 u21 21) u85 85),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3579,(R Z7057 u94 94),(R u65 Z125 65)⟩,⟨Z924,Z4346,Z7673,Z924⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z5069 u56 56),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u116 Z2688 116),Z6340,(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨(R u1 Z417 1),Z3810,Z7310,(R u1 Z417 1)⟩,⟨Z1154,Z4512,Z1154,Z1154⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z5215,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u116 Z2898 116),(R Z6582 u99 99),(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨Z665,(R Z4028 u8 8),(R (R (R Z7422 u21 21) u85 85) u128 128),Z665⟩,⟨Z1307,(R Z4680 u56 56),Z1307,Z1307⟩,⟨(R u101 Z2311 101),Z5487,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z3112 57),Z6804,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z775,Z4190,Z7554,Z775⟩,⟨Z1505,(R Z4838 u8 8),Z1505,Z1505⟩,⟨Z2449,Z5958,Z2449,Z2449⟩,⟨Z3335,Z6927,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3436,(R (R (R Z6960 u21 21) u85 85) u94 94),(R u1 Z16 1)⟩,⟨Z806,Z4244,(R (R (R (R Z7587 u21 21) u85 85) u94 94) u128 128),Z806⟩,⟨Z1553,(R (R Z4898 u8 8) u56 56),Z1553,Z1553⟩,⟨Z2547,Z6046,Z2547,Z2547⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3658,(R (R Z7097 u21 21) u85 85),(R u101 (R u65 Z238 65) 101)⟩,⟨Z989,Z4402,(R Z7745 u104 104),Z989⟩,⟨(R (R (R u36 Z1839 36) u44 44) u52 52),Z5104,(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R (R u36 Z1839 36) u44 44) u52 52)⟩,⟨(R (R Z2774 u38 38) u56 56),(R (R (R Z6414 u21 21) u85 85) u99 99),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨Z512,Z3862,Z7341,Z512⟩,⟨Z1199,Z4592,Z1199,Z1199⟩,⟨(R u74 Z2150 74),Z5296,(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u121 Z2943 121),(R (R Z6718 u21 21) u85 85),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z701,Z4070,Z7474,Z701⟩,⟨(R u91 Z1385 91),(R Z4720 u56 56),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2367,(R Z5582 u56 56),Z2367,Z2367⟩,⟨Z3178,(R Z6833 u94 94),Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3489,(R Z6990 u94 94),(R u65 Z33 65)⟩,⟨Z822,Z4280,(R (R (R Z7609 u21 21) u85 85) u104 104),Z822⟩,⟨(R u91 Z1591 91),Z4967,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u116 Z2578 116),Z6082,(R u116 Z2578 116),(R u116 Z2578 116)⟩⟩,⟨⟨Z300,Z3715,(R Z7126 u94 94),Z300⟩,⟨(R u116 Z1031 116),Z4444,(R (R (R Z7775 u99 99) u104 104) u128 128),(R u116 Z1031 116)⟩,⟨(R u101 Z1898 101),Z5163,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2804,Z6454,Z2804,Z2804⟩⟩,⟨⟨(R (R Z588 u10 10) u44 44),Z3891,(R Z7367 u99 99),(R (R Z588 u10 10) u44 44)⟩,⟨Z1234,Z4624,Z1234,Z1234⟩,⟨(R u108 Z2197 108),Z5358,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2975 121),Z6743,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z733,Z4114,(R Z7504 u104 104),Z733⟩,⟨(R u27 Z1402 27),(R Z4769 u8 8),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2398,(R Z5703 u56 56),Z2398,Z2398⟩,⟨Z3237,(R Z6858 u104 104),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3550,(R Z7013 u104 104),(R u74 (R u65 Z69 65) 74)⟩,⟨Z896,Z4312,Z7647,Z896⟩,⟨Z1628,Z5045,Z1628,Z1628⟩,⟨(R Z2619 u52 52),(R Z6251 u94 94),(R Z2619 u52 52),(R Z2619 u52 52)⟩⟩,⟨⟨Z387,Z3758,Z7158,Z387⟩,⟨Z1115,Z4486,(R (R Z7811 u104 104) u128 128),Z1115⟩,⟨(R u37 Z1961 37),(R Z5188 u56 56),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2843,Z6550,Z2843,Z2843⟩⟩,⟨⟨Z608,(R Z4002 u8 8),(R Z7403 u104 104),Z608⟩,⟨Z1251,(R Z4658 u56 56),Z1251,Z1251⟩,⟨(R u108 Z2272 108),(R Z5439 u56 56),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z6785 u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z760,Z4164,(R (R Z7531 u99 99) u104 104),Z760⟩,⟨(R Z1469 u21 21),(R Z4807 u8 8),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2430,Z5845,Z2430,Z2430⟩,⟨Z3277,(R Z6893 u104 104),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3594,Z7070,(R u36 Z161 36)⟩,⟨Z932,(R Z4356 u56 56),(R (R Z7688 u94 94) u99 99),Z932⟩,⟨Z1712,Z5073,Z1712,Z1712⟩,⟨(R u116 (R Z2696 u100 100) 116),Z6362,(R u116 (R Z2696 u100 100) 116),(R u116 (R Z2696 u100 100) 116)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3816,Z7317,(R u74 (R u65 Z441 65) 74)⟩,⟨Z1168,Z4524,Z1168,Z1168⟩,⟨Z2086,Z5235,Z2086,Z2086⟩,⟨(R u57 Z2917 57),(R (R Z6598 u99 99) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z670,(R (R Z4036 u8 8) u56 56),Z7431,Z670⟩,⟨(R u74 Z1347 74),Z4688,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u101 Z2320 101),Z5493,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z3137 121),(R (R Z6808 u21 21) u85 85),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z780,Z4198,(R Z7565 u128 128),Z780⟩,⟨Z1509,(R Z4846 u8 8),Z1509,Z1509⟩,⟨(R Z2458 u44 44),Z5974,(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨Z3353,Z6934,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3443,(R (R Z6965 u21 21) u85 85),(R u65 Z21 65)⟩,⟨Z810,Z4252,(R (R Z7592 u21 21) u85 85),Z810⟩,⟨(R u27 Z1560 27),(R Z4902 u8 8),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2560,Z6061,Z2560,Z2560⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3668,(R (R Z7102 u21 21) u85 85),(R (R Z271 u8 8) u38 38)⟩,⟨(R Z1013 u52 52),Z4410,Z7756,(R Z1013 u52 52)⟩,⟨(R u37 Z1880 37),(R Z5123 u56 56),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R (R Z2779 u38 38) u56 56),(R (R (R Z6419 u21 21) u85 85) u104 104),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R u91 Z541 91),Z3868,(R Z7348 u94 94),(R u91 Z541 91)⟩,⟨Z1203,Z4600,Z1203,Z1203⟩,⟨(R u108 Z2157 108),Z5305,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u57 Z2947 57),(R Z6722 u99 99),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u74 Z708 74),Z4080,(R (R Z7489 u21 21) u85 85),(R u74 Z708 74)⟩,⟨(R u91 Z1390 91),Z4728,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2376,(R Z5594 u56 56),Z2376,Z2376⟩,⟨Z3201,Z6842,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3509,Z6996,(R u1 Z38 1)⟩,⟨Z826,Z4288,(R (R Z7620 u21 21) u85 85),Z826⟩,⟨(R u91 Z1598 91),Z4986,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u116 Z2582 116),Z6110,(R u116 Z2582 116),(R u116 Z2582 116)⟩⟩,⟨⟨Z334,Z3722,Z7132,Z334⟩,⟨(R u116 Z1035 116),(R Z4454 u56 56),(R (R Z7786 u99 99) u128 128),(R u116 Z1035 116)⟩,⟨(R u101 Z1903 101),Z5171,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2824,(R Z6493 u94 94),Z2824,Z2824⟩⟩,⟨⟨(R u74 Z592 74),(R Z3978 u8 8),(R Z7372 u104 104),(R u74 Z592 74)⟩,⟨Z1238,(R Z4634 u56 56),Z1238,Z1238⟩,⟨(R u108 Z2250 108),Z5400,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z2979 121),Z6765,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z742,Z4122,(R Z7512 u94 94),Z742⟩,⟨(R u91 Z1422 91),(R Z4773 u8 8),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2406,(R Z5748 u56 56),Z2406,Z2406⟩,⟨(R Z3258 u128 128),Z6872,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3568,Z7024,(R u1 Z89 1)⟩,⟨Z904,Z4324,(R Z7654 u99 99),Z904⟩,⟨(R Z1653 u94 94),Z5057,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u116 Z2674 116),Z6270,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z396,Z3776,(R Z7171 u128 128),Z396⟩,⟨Z1140,Z4496,(R Z7836 u128 128),Z1140⟩,⟨(R u37 Z1971 37),Z5195,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2854,Z6564,Z2854,Z2854⟩⟩,⟨⟨Z618,(R Z4014 u8 8),(R (R (R Z7412 u21 21) u85 85) u94 94),Z618⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4664,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2276,(R Z5450 u56 56),Z2276,Z2276⟩,⟨(R (R Z3076 u44 44) u52 52),(R Z6792 u128 128),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨Z765,(R Z4174 u56 56),(R Z7537 u99 99),Z765⟩,⟨(R (R Z1494 u85 85) u94 94),(R Z4811 u8 8),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨Z2434,Z5854,Z2434,Z2434⟩,⟨(R Z3286 u56 56),Z6917,(R Z3286 u56 56),(R Z3286 u56 56)⟩⟩⟩,⟨⟨⟨Z188,Z3613,Z7079,Z188⟩,⟨Z936,Z4364,(R (R Z7696 u94 94) u128 128),Z936⟩,⟨(R Z1759 u100 100),Z5082,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2700,(R Z6370 u104 104),Z2700,Z2700⟩⟩,⟨⟨(R u74 Z488 74),Z3823,(R (R (R Z7321 u21 21) u85 85) u94 94),(R u74 Z488 74)⟩,⟨(R Z1174 u21 21),Z4532,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u121 Z2109 121),Z5244,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z2929 57),(R Z6612 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z675,(R Z4044 u8 8),(R Z7439 u94 94),Z675⟩,⟨(R u27 Z1362 27),(R Z4696 u56 56),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2332,Z5506,Z2332,Z2332⟩,⟨(R u121 Z3144 121),(R (R Z6813 u21 21) u85 85),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z787,Z4218,(R (R (R Z7570 u21 21) u85 85) u104 104),Z787⟩,⟨Z1513,(R Z4857 u8 8),Z1513,Z1513⟩,⟨(R u108 Z2468 108),Z5990,(R u108 Z2468 108),(R u108 Z2468 108)⟩,⟨Z3376,(R Z6938 u104 104),Z3376,Z3376⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3385,(R Z6948 u94 94),(R u1 Z6 1)⟩,⟨(R Z798 u8 8),Z4228,(R (R (R Z7577 u21 21) u85 85) u128 128),(R Z798 u8 8)⟩,⟨Z1519,(R (R Z4879 u8 8) u56 56),Z1519,Z1519⟩,⟨(R u57 Z2499 57),Z6008,(R u57 Z2499 57),(R u57 Z2499 57)⟩⟩,⟨⟨(R Z193 u100 100),Z3620,(R Z7087 u104 104),(R Z193 u100 100)⟩,⟨(R u91 Z971 91),Z4380,(R Z7735 u99 99),(R u91 Z971 91)⟩,⟨(R u36 Z1773 36),Z5093,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u101 Z2732 101),(R Z6398 u128 128),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u74 Z504 74),Z3835,(R (R Z7327 u21 21) u85 85),(R u74 Z504 74)⟩,⟨Z1184,Z4542,Z1184,Z1184⟩,⟨(R (R Z2140 u10 10) u44 44),Z5255,(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,⟨(R u121 Z2934 121),(R Z6624 u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z686,Z4054,Z7451,Z686⟩,⟨(R u91 Z1378 91),Z4706,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2348,Z5529,Z2348,Z2348⟩,⟨Z3160,(R Z6820 u99 99),Z3160,Z3160⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3463,Z6972,(R u65 Z26 65)⟩,⟨Z815,Z4262,(R (R (R Z7599 u21 21) u85 85) u99 99),Z815⟩,⟨(R u27 Z1571 27),Z4916,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2567 u52 52),(R Z6066 u99 99),(R Z2567 u52 52),(R Z2567 u52 52)⟩⟩,⟨⟨Z289,Z3694,(R Z7109 u99 99),Z289⟩,⟨Z1021,Z4424,Z7766,Z1021⟩,⟨(R u101 Z1891 101),Z5135,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2795,(R (R Z6430 u21 21) u85 85),Z2795,Z2795⟩⟩,⟨⟨(R u91 Z555 91),Z3881,Z7357,(R u91 Z555 91)⟩,⟨(R (R Z1225 u8 8) u56 56),Z4610,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u74 Z2162 74),Z5328,(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u57 Z2952 57),(R Z6730 u128 128),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z724,Z4098,(R (R Z7495 u21 21) u85 85),Z724⟩,⟨(R u27 Z1395 27),(R Z4753 u8 8),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2381,(R Z5659 u56 56),Z2381,Z2381⟩,⟨(R Z3209 u94 94),(R (R Z6848 u99 99) u104 104),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3536,(R Z7003 u99 99),(R u65 Z62 65)⟩,⟨(R u65 Z859 65),(R Z4298 u56 56),(R (R Z7630 u21 21) u85 85),(R u65 Z859 65)⟩,⟨Z1618,Z4997,Z1618,Z1618⟩,⟨Z2587,(R Z6140 u104 104),Z2587,Z2587⟩⟩,⟨⟨Z350,Z3747,(R Z7139 u99 99),Z350⟩,⟨Z1108,Z4464,(R (R Z7796 u99 99) u128 128),Z1108⟩,⟨(R u101 Z1939 101),Z5177,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2834,(R Z6510 u94 94),Z2834,Z2834⟩⟩,⟨⟨(R u108 Z600 108),(R Z3988 u8 8),Z7386,(R u108 Z600 108)⟩,⟨Z1243,Z4644,Z1243,Z1243⟩,⟨(R u108 Z2259 108),(R Z5412 u56 56),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6773,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z752,Z4144,(R Z7522 u99 99),Z752⟩,⟨(R u91 Z1427 91),(R Z4784 u8 8),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2415,(R Z5819 u56 56),Z2415,Z2415⟩,⟨Z3265,(R Z6882 u128 128),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3575,Z7054,(R u65 Z115 65)⟩,⟨Z914,Z4338,(R Z7662 u104 104),Z914⟩,⟨(R (R Z1658 u94 94) u128 128),Z5066,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u116 Z2682 116),(R Z6316 u99 99),(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨(R Z404 u104 104),Z3789,Z7301,(R Z404 u104 104)⟩,⟨(R (R Z1146 u85 85) u94 94),Z4506,(R (R Z1146 u85 85) u94 94),(R (R Z1146 u85 85) u94 94)⟩,⟨(R u101 Z1999 101),Z5208,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u116 Z2886 116),(R Z6578 u99 99),(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨Z642,(R Z4023 u8 8),(R (R Z7418 u21 21) u85 85),Z642⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4674,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2304 101),Z5462,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3105,(R Z6797 u99 99),Z3105,Z3105⟩⟩,⟨⟨Z772,Z4184,(R Z7544 u104 104),Z772⟩,⟨Z1502,(R (R Z4822 u8 8) u56 56),Z1502,Z1502⟩,⟨Z2443,(R Z5870 u56 56),Z2443,Z2443⟩,⟨Z3319,(R Z6923 u99 99),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3432,Z6953,(R u1 Z10 1)⟩,⟨(R Z803 u8 8),(R Z4238 u56 56),(R (R (R Z7583 u21 21) u85 85) u94 94),(R Z803 u8 8)⟩,⟨Z1524,(R Z4888 u8 8),Z1524,Z1524⟩,⟨(R u121 Z2532 121),Z6024,(R u121 Z2532 121),(R u121 Z2532 121)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3642,(R Z7094 u128 128),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u91 Z980 91),Z4396,(R (R Z7740 u99 99) u128 128),(R u91 Z980 91)⟩,⟨(R u36 Z1822 36),Z5099,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2753,(R (R Z6410 u21 21) u85 85),Z2753,Z2753⟩⟩,⟨⟨(R u74 Z509 74),Z3859,(R Z7335 u104 104),(R u74 Z509 74)⟩,⟨(R Z1196 u85 85),Z4550,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u108 Z2145 108),Z5293,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2940 121),(R Z6670 u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z697 u10 10),Z4064,(R Z7465 u104 104),(R Z697 u10 10)⟩,⟨(R u91 Z1382 91),(R Z4714 u56 56),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2354 u38 38),Z5572,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3173,Z6827,Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3470,(R Z6982 u94 94),(R u65 Z30 65)⟩,⟨Z819,Z4270,(R (R (R (R Z7604 u21 21) u85 85) u99 99) u128 128),Z819⟩,⟨(R u91 Z1585 91),Z4945,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2573,Z6077,Z2573,Z2573⟩⟩,⟨⟨Z296,Z3708,Z7116,Z296⟩,⟨(R u116 Z1028 116),Z4436,(R (R Z7771 u99 99) u104 104),(R u116 Z1028 116)⟩,⟨(R u101 Z1895 101),Z5147,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2801,(R (R (R Z6445 u21 21) u85 85) u128 128),Z2801,Z2801⟩⟩,⟨⟨Z565,Z3885,(R (R Z7362 u99 99) u104 104),Z565⟩,⟨Z1230,Z4618,Z1230,Z1230⟩,⟨(R Z2193 u44 44),Z5347,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 Z2956 57),(R Z6737 u94 94),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z729,(R Z4108 u56 56),(R (R (R Z7500 u21 21) u85 85) u128 128),Z729⟩,⟨(R u27 Z1399 27),(R (R Z4764 u8 8) u56 56),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2388,Z5695,Z2388,Z2388⟩,⟨Z3220,(R Z6854 u99 99),Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3545,(R (R Z7008 u99 99) u128 128),(R u74 (R u65 Z66 65) 74)⟩,⟨Z885,Z4306,(R Z7643 u99 99),Z885⟩,⟨Z1625,(R Z5038 u56 56),Z1625,Z1625⟩,⟨(R Z2615 u52 52),Z6238,(R Z2615 u52 52),(R Z2615 u52 52)⟩⟩,⟨⟨Z382,Z3754,(R (R Z7144 u99 99) u128 128),Z382⟩,⟨Z1112,Z4472,(R (R Z7807 u104 104) u128 128),Z1112⟩,⟨Z1958,Z5184,Z1958,Z1958⟩,⟨Z2839,(R Z6538 u104 104),Z2839,Z2839⟩⟩,⟨⟨(R u74 Z605 74),(R Z3996 u8 8),Z7399,(R u74 Z605 74)⟩,⟨Z1247,Z4652,Z1247,Z1247⟩,⟨(R u108 Z2268 108),Z5431,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6781,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z757,Z4156,Z7528,Z757⟩,⟨Z1446,(R Z4802 u8 8),Z1446,Z1446⟩,⟨Z2420,Z5841,Z2420,Z2420⟩,⟨Z3271,Z6889,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3589,Z7058,(R u65 Z126 65)⟩,⟨Z927,Z4348,Z7675,Z927⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5070,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u116 Z2691 116),(R (R Z6350 u21 21) u85 85),(R u116 Z2691 116),(R u116 Z2691 116)⟩⟩,⟨⟨(R u1 Z424 1),Z3811,(R Z7311 u99 99),(R u1 Z424 1)⟩,⟨Z1156,Z4518,Z1156,Z1156⟩,⟨Z2064,(R Z5218 u56 56),Z2064,Z2064⟩,⟨(R (R Z2909 u104 104) u128 128),(R Z6590 u99 99),(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨Z666,(R Z4030 u8 8),Z7424,Z666⟩,⟨Z1329,Z4682,Z1329,Z1329⟩,⟨(R u101 Z2313 101),(R Z5490 u56 56),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z3117 57),(R Z6805 u128 128),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z776,Z4192,Z7558,Z776⟩,⟨Z1506,(R Z4840 u8 8),Z1506,Z1506⟩,⟨Z2450,Z5966,Z2450,Z2450⟩,⟨Z3337,Z6930,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3437,(R (R Z6961 u21 21) u85 85),(R u1 Z18 1)⟩,⟨Z807,Z4246,(R (R (R Z7588 u21 21) u85 85) u99 99),Z807⟩,⟨(R u27 Z1554 27),(R (R Z4899 u8 8) u56 56),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2548,(R (R Z6050 u21 21) u85 85),Z2548,Z2548⟩⟩,⟨⟨Z247,Z3660,(R (R (R Z7098 u21 21) u85 85) u99 99),Z247⟩,⟨Z1000,Z4404,(R Z7746 u104 104),Z1000⟩,⟨(R (R (R u36 Z1843 36) u44 44) u52 52),Z5110,(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R (R u36 Z1843 36) u44 44) u52 52)⟩,⟨(R (R Z2776 u38 38) u56 56),(R (R (R Z6416 u21 21) u85 85) u99 99),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R u27 Z518 27),Z3863,(R Z7343 u94 94),(R u27 Z518 27)⟩,⟨(R Z1200 u85 85),Z4594,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u108 Z2154 108),Z5298,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u121 Z2944 121),Z6719,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u74 Z702 74),Z4074,(R Z7478 u128 128),(R u74 Z702 74)⟩,⟨(R u91 Z1387 91),Z4722,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2368,(R Z5583 u56 56),Z2368,Z2368⟩,⟨Z3181,(R Z6837 u94 94),Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3491,(R Z6992 u99 99),(R u65 Z34 65)⟩,⟨Z823,Z4282,(R (R (R Z7610 u21 21) u85 85) u104 104),Z823⟩,⟨(R u91 Z1592 91),Z4979,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u116 Z2579 116),Z6090,(R u116 Z2579 116),(R u116 Z2579 116)⟩⟩,⟨⟨(R Z322 u8 8),Z3716,(R Z7128 u99 99),(R Z322 u8 8)⟩,⟨Z1032,Z4446,(R Z7782 u99 99),Z1032⟩,⟨(R u101 Z1899 101),Z5165,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2805,Z6456,Z2805,Z2805⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z3951,(R Z7368 u99 99),(R (R Z589 u10 10) u44 44)⟩,⟨Z1235,Z4626,Z1235,Z1235⟩,⟨(R u108 Z2200 108),Z5360,(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R u121 Z2976 121),Z6745,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z734,Z4116,Z7506,Z734⟩,⟨(R u27 Z1403 27),(R Z4770 u8 8),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2401,(R Z5734 u56 56),Z2401,Z2401⟩,⟨Z3251,(R Z6860 u104 104),Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3551,(R Z7014 u104 104),(R u74 (R u65 Z70 65) 74)⟩,⟨Z898,Z4314,Z7649,Z898⟩,⟨Z1629,Z5048,Z1629,Z1629⟩,⟨(R u116 Z2621 116),Z6254,(R u116 Z2621 116),(R u116 Z2621 116)⟩⟩,⟨⟨Z390,Z3760,Z7160,Z390⟩,⟨Z1133,Z4488,(R Z7815 u104 104),Z1133⟩,⟨(R u37 Z1962 37),(R Z5189 u56 56),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2850,Z6552,Z2850,Z2850⟩⟩,⟨⟨(R u108 Z609 108),(R Z4004 u8 8),Z7405,(R u108 Z609 108)⟩,⟨Z1252,(R Z4659 u56 56),Z1252,Z1252⟩,⟨(R u108 (R Z2273 u100 100) 108),Z5441,(R u108 (R Z2273 u100 100) 108),(R u108 (R Z2273 u100 100) 108)⟩,⟨Z3052,Z6787,Z3052,Z3052⟩⟩,⟨⟨Z761,Z4166,(R Z7533 u99 99),Z761⟩,⟨Z1470,(R Z4808 u8 8),Z1470,Z1470⟩,⟨Z2431,(R Z5847 u56 56),Z2431,Z2431⟩,⟨Z3280,Z6895,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3595,Z7072,(R Z162 u8 8)⟩,⟨Z933,Z4358,(R Z7691 u94 94),Z933⟩,⟨(R u36 Z1726 36),Z5075,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u116 (R Z2697 u100 100) 116),Z6364,(R u116 (R Z2697 u100 100) 116),(R u116 (R Z2697 u100 100) 116)⟩⟩,⟨⟨(R u65 Z443 65),Z3817,Z7318,(R u65 Z443 65)⟩,⟨(R Z1169 u21 21),Z4526,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u121 Z2093 121),Z5240,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2923 57),(R (R Z6600 u99 99) u128 128),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z671,(R Z4038 u8 8),Z7432,Z671⟩,⟨Z1348,Z4690,Z1348,Z1348⟩,⟨(R u101 Z2322 101),(R Z5503 u56 56),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z3138 121),(R (R (R Z6809 u21 21) u85 85) u99 99),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z781,Z4202,(R (R (R Z7567 u21 21) u85 85) u94 94),Z781⟩,⟨Z1510,(R Z4852 u8 8),Z1510,Z1510⟩,⟨(R Z2460 u44 44),(R (R Z5978 u21 21) u85 85),(R Z2460 u44 44),(R Z2460 u44 44)⟩,⟨Z3372,(R Z6935 u94 94),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3446,(R (R Z6966 u21 21) u85 85),(R u65 Z22 65)⟩,⟨Z811,Z4254,(R (R Z7594 u21 21) u85 85),Z811⟩,⟨(R u27 Z1564 27),(R Z4903 u8 8),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2562 u52 52),Z6062,(R Z2562 u52 52),(R Z2562 u52 52)⟩⟩,⟨⟨(R Z272 u38 38),Z3670,(R (R Z7104 u21 21) u85 85),(R Z272 u38 38)⟩,⟨(R Z1014 u52 52),Z4412,Z7757,(R Z1014 u52 52)⟩,⟨(R u37 Z1885 37),Z5125,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2781,(R (R (R Z6420 u21 21) u85 85) u104 104),Z2781,Z2781⟩⟩,⟨⟨(R u91 Z544 91),Z3873,(R Z7351 u94 94),(R u91 Z544 91)⟩,⟨Z1206,Z4602,Z1206,Z1206⟩,⟨(R u108 (R u74 Z2158 74) 108),(R Z5308 u56 56),(R u108 (R u74 Z2158 74) 108),(R u108 (R u74 Z2158 74) 108)⟩,⟨(R u57 Z2948 57),(R Z6723 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u74 Z710 74),Z4086,(R (R (R Z7490 u21 21) u85 85) u94 94),(R u74 Z710 74)⟩,⟨(R u91 Z1391 91),Z4730,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2377,Z5595,Z2377,Z2377⟩,⟨(R Z3205 u128 128),Z6843,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3510,Z6998,(R u1 Z39 1)⟩,⟨Z828,Z4290,(R (R Z7621 u21 21) u85 85),Z828⟩,⟨Z1603,Z4988,Z1603,Z1603⟩,⟨(R u116 Z2583 116),(R (R Z6118 u21 21) u85 85),(R u116 Z2583 116),(R u116 Z2583 116)⟩⟩,⟨⟨Z335,Z3724,Z7134,Z335⟩,⟨Z1036,(R Z4456 u56 56),(R Z7788 u99 99),Z1036⟩,⟨(R u101 Z1904 101),Z5172,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R Z2827 u56 56),(R Z6494 u94 94),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u74 Z593 74),(R Z3980 u8 8),(R Z7374 u104 104),(R u74 Z593 74)⟩,⟨Z1239,(R Z4636 u56 56),Z1239,Z1239⟩,⟨(R u108 Z2252 108),Z5401,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z2980 121),(R (R Z6766 u21 21) u85 85),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z744,Z4124,(R (R Z7513 u94 94) u99 99),Z744⟩,⟨(R u91 Z1423 91),(R Z4777 u8 8),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2407,(R Z5749 u56 56),Z2407,Z2407⟩,⟨(R Z3259 u128 128),(R Z6873 u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3569,Z7025,(R u1 Z92 1)⟩,⟨Z905,Z4326,(R Z7655 u99 99),Z905⟩,⟨(R (R Z1654 u94 94) u128 128),Z5059,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u116 Z2675 116),Z6282,(R u116 Z2675 116),(R u116 Z2675 116)⟩⟩,⟨⟨Z400,Z3780,(R (R Z7294 u21 21) u85 85),Z400⟩,⟨(R (R Z1142 u85 85) u94 94),(R Z4498 u56 56),Z7840,(R (R Z1142 u85 85) u94 94)⟩,⟨(R u37 Z1972 37),Z5196,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2855,(R Z6566 u128 128),Z2855,Z2855⟩⟩,⟨⟨Z619,(R Z4016 u8 8),(R (R Z7413 u21 21) u85 85),Z619⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4666,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z2278 37),Z5452,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u116 (R u108 Z3092 108) 116),(R (R Z6793 u21 21) u85 85),(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨Z766,(R Z4176 u56 56),(R (R Z7538 u99 99) u128 128),Z766⟩,⟨(R (R Z1495 u85 85) u94 94),(R Z4812 u8 8),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2435,(R Z5857 u56 56),Z2435,Z2435⟩,⟨Z3287,(R (R Z6919 u21 21) u85 85),Z3287,Z3287⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3614,(R (R Z7082 u21 21) u85 85),(R Z189 u100 100)⟩,⟨(R u27 Z941 27),Z4366,(R (R Z7699 u94 94) u99 99),(R u27 Z941 27)⟩,⟨(R Z1760 u100 100),Z5083,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u37 Z2703 37),(R Z6371 u104 104),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u74 Z497 74),Z3824,(R (R Z7322 u21 21) u85 85),(R u74 Z497 74)⟩,⟨Z1180,Z4534,Z1180,Z1180⟩,⟨Z2112,Z5245,Z2112,Z2112⟩,⟨(R u121 Z2930 121),(R Z6618 u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z679,(R Z4046 u8 8),(R Z7444 u99 99),Z679⟩,⟨(R u27 Z1364 27),Z4698,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2336,Z5507,Z2336,Z2336⟩,⟨(R u121 Z3149 121),(R (R Z6815 u21 21) u85 85),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z789,Z4220,(R (R Z7572 u21 21) u85 85),Z789⟩,⟨Z1514,(R Z4858 u8 8),Z1514,Z1514⟩,⟨(R u108 Z2474 108),(R Z5993 u99 99),(R u108 Z2474 108),(R u108 Z2474 108)⟩,⟨Z3378,Z6940,Z3378,Z3378⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40160 ok40160)
