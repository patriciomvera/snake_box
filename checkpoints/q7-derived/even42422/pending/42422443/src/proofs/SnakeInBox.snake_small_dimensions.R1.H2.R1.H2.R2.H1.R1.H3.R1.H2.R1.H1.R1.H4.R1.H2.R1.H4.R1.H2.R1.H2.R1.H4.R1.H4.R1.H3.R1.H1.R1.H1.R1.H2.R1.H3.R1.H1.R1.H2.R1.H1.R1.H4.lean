import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s19288 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 900825490133614636) (lf 57349) (lf 57349)) (node (lf 97318121824393) (lf 8707655913298387664908) (lf 97318121824393) (lf 97318121824393)) (node (lf 141302345474209) (lf 1062970465587003452) (lf 141302345474209) (lf 141302345474209)) (lf 3227975)) (node (node (lf 10470137988) (lf 9150666050922397696102) (lf 10470137988) (lf 10470137988)) (node (lf 33538661720085) (lf 5369282574) (lf 33538661720085) (lf 33538661720085)) (lf 7584194641) (lf 13423050780)) (node (node (lf 85232590831888008332066826) (lf 16576659526) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4362592315) (lf 90170288537626) (lf 4362592315) (lf 4362592315)) (lf 70926889492573) (lf 126456722931776)) (node (node (lf 10625756967207516225564) (lf 1062924286098374664) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 12618104422856248672278) (lf 8707854082677108604960) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3318163) (lf 7896071240443822080028))) (node (node (node (lf 1409359877) (lf 8855446057362144362542) (lf 1409359877) (lf 1409359877)) (node (lf 59926672416781) (lf 9445795892225754628108) (lf 59926672416781) (lf 59926672416781)) (node (lf 130307497681061) (lf 1062970465587019868) (lf 130307497681061) (lf 130307497681061)) (lf 3178845)) (node (node (lf 46731190509587) (lf 135799081844748) (lf 46731190509587) (lf 46731190509587)) (node (lf 1564851) (lf 693635711173345300) (lf 1564851) (lf 1564851)) (lf 2056437) (lf 131951999451166)) (node (node (lf 33537051025421) (lf 738665108095483912) (lf 33537051025421) (lf 33537051025421)) (node (lf 35738221944865) (lf 8117360110635189665818) (lf 35738221944865) (lf 35738221944865)) (lf 2089087) (lf 125359358771296)) (node (node (lf 15235063971) (lf 990868890009583628) (lf 15235063971) (lf 15235063971)) (node (lf 1008923978503880856) (lf 1062939679261163556) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 3211535) (lf 9371909845535072895004))) (node (node (node (lf 1006706695) (lf 9298167925027583557696) (lf 1006706695) (lf 1006706695)) (node (lf 12819243183) (lf 84667093172238) (lf 12819243183) (lf 12819243183)) (lf 8121016361) (lf 3285391)) (node (node (lf 7822230220957885309060) (lf 12013699092) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12416622761) (lf 738671709057744916) (lf 12416622761) (lf 12416622761)) (lf 8389566517) (lf 95669054717996)) (node (node (lf 86322065875085) (lf 8707529810309797806088) (lf 86322065875085) (lf 86322065875085)) (node (lf 1153027619828400288) (lf 6493992592248802672672) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 70926889590897) (lf 139654889193596)) (node (node (lf 99517413499013) (lf 6051225687487578062860) (lf 99517413499013) (lf 99517413499013)) (node (lf 12839492374438441861148) (lf 129754184122416) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 3277089) (lf 9298167906335885885470))) (node (node (node (lf 110512261243017) (lf 1117024662405972080) (lf 110512261243017) (lf 110512261243017)) (node (lf 132503030833321) (lf 990882084149297166) (lf 132503030833321) (lf 132503030833321)) (lf 139104396091621) (lf 3539325)) (node (node (lf 10330428900450345582600) (lf 1466448) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 35738222026781) (lf 1062930883168141332) (lf 35738222026781) (lf 35738222026781)) (lf 2089207) (lf 123157382692916)) (node (node (lf 34636831121423) (lf 8117306057544056471560) (lf 34636831121423) (lf 34636831121423)) (node (lf 184725470445649) (lf 792721500045443104) (lf 184725470445649) (lf 184725470445649)) (lf 141304224751841) (lf 8855193845887406506012)) (node (node (lf 11342766215) (lf 9445453618654073847820) (lf 11342766215) (lf 11342766215)) (node (lf 12913153249393756520478) (lf 14764720220) (lf 12913153249393756520478) (lf 12913153249393756520478)) (lf 3473719) (lf 1144024267790204968)))) (node (node (node (node (lf 286727) (lf 9150449846254446313516) (lf 286727) (lf 286727)) (node (lf 101716705222793) (lf 990868890010042380) (lf 101716705222793) (lf 101716705222793)) (node (lf 6913024035) (lf 129749620490310) (lf 6913024035) (lf 6913024035)) (lf 3178833)) (node (node (lf 1215988393071165446) (lf 806241099449761800) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 134702322458773) (lf 120952453726222) (lf 134702322458773) (lf 134702322458773)) (lf 62129722499121) (lf 125354795368476)) (node (node (lf 86871888846994) (lf 630578715562180616) (lf 86871888846994) (lf 86871888846994)) (node (lf 8523341871) (lf 8117306067439661121562) (lf 8523341871) (lf 8523341871)) (lf 114852675792889672658419772) (lf 139650862661696)) (node (node (lf 123708011454623) (lf 74773099577352) (lf 123708011454623) (lf 123708011454623)) (node (lf 16711950551) (lf 96768029491236) (lf 16711950551) (lf 16711950551)) (lf 3383707) (lf 954873082634993692))) (node (node (node (lf 2483134469) (lf 8855301948771138011194) (lf 2483134469) (lf 2483134469)) (node (lf 59927477723149) (lf 9932275726) (lf 59927477723149) (lf 59927477723149)) (lf 134155788370084) (lf 3318163)) (node (node (lf 83417800140907063963435012) (lf 135799082041356) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1564823) (lf 6051252713483388846100) (lf 1564823) (lf 1564823)) (lf 2056439) (lf 94569274638376)) (node (node (lf 33537319477269) (lf 74772159512584) (lf 33537319477269) (lf 33537319477269)) (node (lf 96718788228421268288241696) (lf 1062934181703024666) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 17249067199) (lf 139653010145376)) (node (node (lf 88255274414894044227608580) (lf 5682263784414951669772) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1117015867118911640) (lf 90166262366244) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 3195157) (lf 9371954881531346681884))) (node (node (node (lf 10134560903) (lf 9372026958916594040896) (lf 10134560903) (lf 10134560903)) (node (lf 35737416622125) (lf 1062934181702746126) (lf 35737416622125) (lf 35737416622125)) (lf 8121098281) (lf 3506547)) (node (node (lf 10671562903) (lf 12013797408) (lf 10671562903) (lf 10671562903)) (node (lf 12953526425) (lf 9932603412) (lf 12953526425) (lf 12953526425)) (lf 16712114405) (lf 13423181868)) (node (node (lf 121506840682645) (lf 693629115714191368) (lf 121506840682645) (lf 121506840682645)) (node (lf 178127595274244) (lf 8117306070738196004896) (lf 178127595274244) (lf 178127595274244)) (lf 70926889525313) (lf 7895918118056491204636)) (node (node (lf 8412526040113757855906) (lf 693631313126834188) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 138553499295956) (lf 14764703804) (lf 138553499295956) (lf 138553499295956)) (lf 3195173) (lf 8486276985408123666472))) (node (node (node (lf 900812294652502150) (lf 9150666047623862812768) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 8855301943827497320616) (lf 11811553294) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 138554573168868) (lf 3506559)) (node (node (lf 10268893321) (lf 1466462) (lf 10268893321) (lf 10268893321)) (node (lf 68723570860085) (lf 990873288056635412) (lf 68723570860085) (lf 68723570860085)) (lf 13872528070710259515448) (lf 139650057355316)) (node (node (lf 52231030431759) (lf 9127297032) (lf 52231030431759) (lf 52231030431759)) (node (lf 1744981) (lf 8707655924293503942688) (lf 1744981) (lf 1744981)) (lf 141304224555201) (lf 900814493943431196)) (node (node (lf 15503581351) (lf 738667311011233804) (lf 15503581351) (lf 15503581351)) (node (lf 53332690051105) (lf 140753327095916) (lf 53332690051105) (lf 53332690051105)) (lf 3522875) (lf 9150611973642008690728)))) (node (node (node (node (lf 1204357) (lf 1035937877001551916) (lf 1204357) (lf 1204357)) (node (lf 828755251310133384) (lf 990868890010124300) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1876069) (lf 140746079060038) (lf 1876069) (lf 1876069)) (lf 3293521)) (node (node (lf 1812111379) (lf 806225706555179020) (lf 1812111379) (lf 1812111379)) (node (lf 516153) (lf 1062970465587003406) (lf 516153) (lf 516153)) (lf 70926083956785) (lf 138548935098396)) (node (node (lf 1286173) (lf 6493884492663606050824) (lf 1286173) (lf 1286173)) (node (lf 12953575583) (lf 96767358402586) (lf 12953575583) (lf 12953575583)) (lf 141304224719085) (lf 16107765872)) (node (node (lf 864779649745649816) (lf 1062924286098653192) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 15101239497) (lf 120957285662756) (lf 15101239497) (lf 15101239497)) (lf 3326217) (lf 1080973872201596956))) (node (node (node (lf 303109) (lf 8486529196882861523002) (lf 303109) (lf 303109)) (node (lf 130304007577741) (lf 81369229328398) (lf 130304007577741) (lf 130304007577741)) (lf 6913024071) (lf 3490145)) (node (node (lf 99516339626131) (lf 84665818103822) (lf 99516339626131) (lf 99516339626131)) (node (lf 4362543157) (lf 720657309608706068) (lf 4362543157) (lf 4362543157)) (lf 1859763) (lf 105564391079976)) (node (node (lf 51131384602653) (lf 1152996279987585032) (lf 51131384602653) (lf 51131384602653)) (node (lf 106115288670369) (lf 990876586591518746) (lf 106115288670369) (lf 106115288670369)) (lf 70927023841377) (lf 139653278580836)) (node (node (lf 99517413499043) (lf 6493920523659648335884) (lf 99517413499043) (lf 99517413499043)) (node (lf 1810525) (lf 8707854084876131860516) (lf 1810525) (lf 1810525)) (lf 3408153) (lf 9298185919634883772444))) (node (node (node (lf 1188963496369373188) (lf 1117009269243183188) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 62126769446959) (lf 87964957016078) (lf 62126769446959) (lf 62126769446959)) (lf 8255283307) (lf 3449251)) (node (node (lf 14429642887) (lf 12013830180) (lf 14429642887) (lf 14429642887)) (node (lf 16711622809) (lf 9932881940) (lf 16711622809) (lf 16711622809)) (lf 16980549813) (lf 136350985551916)) (node (node (lf 990879889489084564) (lf 6493974564656153624584) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1468229559387742214) (lf 96767761055776) (lf 1468229559387742214) (lf 1468229559387742214)) (lf 70926084087873) (lf 9371657643955939688476)) (node (node (lf 8412526040113757855876) (lf 9445426597056309575692) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 138553297895580) (lf 655430) (lf 138553297895580) (lf 138553297895580)) (lf 3359023) (lf 9297996775047603634216))) (node (node (node (lf 221195) (lf 9372063005305799114848) (lf 221195) (lf 221195)) (node (lf 434227) (lf 14764703758) (lf 434227) (lf 434227)) (lf 138554371768492) (lf 123155503644696)) (node (node (lf 101715094446217) (lf 990890336124108848) (lf 101715094446217) (lf 101715094446217)) (node (lf 35738221977645) (lf 8707854076080038838292) (lf 35738221977645) (lf 35738221977645)) (lf 8389615723) (lf 125356808634426)) (node (node (lf 104464343359642) (lf 9127575560) (lf 104464343359642) (lf 104464343359642)) (node (lf 6241820693) (lf 990879885126320160) (lf 6241820693) (lf 6241820693)) (lf 9482770506747171700960) (lf 8486276978811053899804)) (node (node (lf 26940786647049) (lf 9395814412) (lf 26940786647049) (lf 26940786647049)) (node (lf 70925010313297) (lf 1062946276331012144) (lf 70925010313297) (lf 70925010313297)) (lf 3178821) (lf 9371981909726180720680)))) (node (node (node (node (lf 1335443) (lf 8486529189186280128556) (lf 1335443) (lf 1335443)) (node (lf 33538393350181) (lf 990868890144440332) (lf 33538393350181) (lf 33538393350181)) (node (lf 958565) (lf 1153042459476590672) (lf 958565) (lf 958565)) (lf 3359063)) (node (node (lf 14161207443) (lf 9396215820) (lf 14161207443) (lf 14161207443)) (node (lf 1564857) (lf 6051225691885624573972) (lf 1564857) (lf 1564857)) (lf 141303419347121) (lf 105563719991326)) (node (node (lf 51129505521691) (lf 630578720930889736) (lf 51129505521691) (lf 51129505521691)) (node (lf 17114325179) (lf 10335535130) (lf 17114325179) (lf 17114325179)) (lf 1153060609606975708) (lf 123159530176596)) (node (node (lf 1008911880453079192) (lf 9395355660) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 15101141145) (lf 8117360116132747804708) (lf 15101141145) (lf 15101141145)) (lf 3260685) (lf 9150539909450900865052))) (node (node (node (lf 10000375941) (lf 9298194943326812946490) (lf 10000375941) (lf 10000375941)) (node (lf 1433647) (lf 738675003700232206) (lf 1433647) (lf 1433647)) (lf 8121016421) (lf 3539307)) (node (node (lf 6641530511650192507012) (lf 7986610190) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8120705081) (lf 6493992585651732906004) (lf 8120705081) (lf 8120705081)) (lf 8389599349) (lf 126455112319016)) (node (node (lf 51131384569869) (lf 6493920521460625080328) (lf 51131384569869) (lf 51131384569869)) (node (lf 869299194036617376) (lf 8707854079378573721626) (lf 869299194036617376) (lf 869299194036617376)) (lf 70927023808577) (lf 138554572243056)) (node (node (lf 125905692598437) (lf 8117234002149041668108) (lf 125905692598437) (lf 125905692598437)) (node (lf 68725987057693) (lf 11811733552) (lf 68725987057693) (lf 68725987057693)) (lf 3195163) (lf 9298275991627431346204))) (node (node (node (lf 92919001325703) (lf 1080989268317175908) (lf 92919001325703) (lf 92919001325703)) (node (lf 11216124835161333661736) (lf 1062937480237678606) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 13429788193594314408036) (lf 3375485)) (node (node (lf 10330320810210796666888) (lf 12013928496) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 137451705688242) (lf 792714903646765076) (lf 137451705688242) (lf 137451705688242)) (lf 1040503) (lf 102266661453876)) (node (node (lf 1302559) (lf 90169080578056) (lf 1302559) (lf 1302559)) (node (lf 184725470445649) (lf 120957017227296) (lf 184725470445649) (lf 184725470445649)) (lf 141304359002305) (lf 7895963154052764991516)) (node (node (lf 6912532515) (lf 720652910220017676) (lf 6912532515) (lf 6912532515)) (node (lf 53332690001951) (lf 14764703824) (lf 53332690001951) (lf 53332690001951)) (lf 3309873) (lf 1035937876733116456))) (node (node (node (lf 1206988890263601156) (lf 9371981942711529554020) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1482931) (lf 96763331870734) (lf 1482931) (lf 1482931)) (lf 2089135) (lf 94568469331996)) (node (node (lf 12416393353) (lf 135804450734140) (lf 12416393353) (lf 12416393353)) (node (lf 33538661785629) (lf 720660606801412122) (lf 33538661785629) (lf 33538661785629)) (lf 17114833147) (lf 139650460008506)) (node (node (lf 18144022470681) (lf 792708307516522504) (lf 18144022470681) (lf 18144022470681)) (node (lf 16443482325) (lf 87967239110688) (lf 16443482325) (lf 16443482325)) (lf 3162371) (lf 8412499009715336232988)) (node (node (lf 3288670217) (lf 129751768203276) (lf 3288670217) (lf 3288670217)) (node (lf 12987084341976450695200) (lf 990888681353740336) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3293509) (lf 900818893063749676))))) (node (node (node (node (node (lf 90117) (lf 8265006130714777223212) (lf 90117) (lf 90117)) (node (lf 101716705222821) (lf 76970512056332) (lf 101716705222821) (lf 101716705222821)) (node (lf 17248821409) (lf 129749620604988) (lf 17248821409) (lf 17248821409)) (lf 3162443)) (node (node (lf 11543879812) (lf 806221308240166920) (lf 11543879812) (lf 11543879812)) (node (lf 93091568025198314593337380) (lf 120952453644302) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 7584194609) (lf 116558702215196)) (node (node (lf 85232590957989897477251082) (lf 120952453726259) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4362592287) (lf 738675005310926874) (lf 4362592287) (lf 4362592287)) (lf 70926889492541) (lf 131954281152576)) (node (node (lf 10625756967207516209176) (lf 990866690986786824) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 12618104419007622332438) (lf 9445723845626832846880) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3326211) (lf 8265006121918684200988))) (node (node (node (lf 2483101701) (lf 7084387492795500675124) (lf 2483101701) (lf 2483101701)) (node (lf 33538124849165) (lf 693635708220506126) (lf 33538124849165) (lf 33538124849165)) (node (lf 134706081079461) (lf 1153042459476607068) (lf 134706081079461) (lf 134706081079461)) (lf 3195229)) (node (node (lf 29139004497941) (lf 135799081926668) (lf 29139004497941) (lf 29139004497941)) (node (lf 1466535) (lf 693635711844433940) (lf 1466535) (lf 1466535)) (lf 2007267) (lf 136350046027806)) (node (node (lf 51129237069837) (lf 9126920200) (lf 51129237069837) (lf 51129237069837)) (node (lf 70922862567473) (lf 792718203121172506) (lf 70922862567473) (lf 70922862567473)) (lf 14093889002893577470014) (lf 131956428636256)) (node (node (lf 1351717) (lf 76972122292236) (lf 1351717) (lf 1351717)) (node (lf 1117015867253227672) (lf 90165322760228) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 3244303) (lf 8412724189696705167388))) (node (node (node (lf 4764803079) (lf 9371954901322555981888) (lf 4764803079) (lf 4764803079)) (node (lf 104465417232550) (lf 84667764260878) (lf 104465417232550) (lf 104465417232550)) (lf 8121098341) (lf 3482023)) (node (node (lf 2080579607) (lf 806241100255068180) (lf 2080579607) (lf 2080579607)) (node (lf 12416622745) (lf 8707601874500905631764) (lf 12416622745) (lf 12416622745)) (lf 7852564565) (lf 98967589650476)) (node (node (lf 121506572230805) (lf 84671522357256) (lf 121506572230805) (lf 121506572230805)) (node (lf 21744091220) (lf 738678303845810208) (lf 21744091220) (lf 21744091220)) (lf 70926889590881) (lf 8855401009271242670104)) (node (node (lf 125906229502117) (lf 84671790792716) (lf 125906229502117) (lf 125906229502117)) (node (lf 12839492372788973043740) (lf 140749300564016) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 3326241) (lf 7084324435803647606824))) (node (node (node (lf 756688309476966532) (lf 1135039060915486832) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 132504104607917) (lf 90166262005774) (lf 132504104607917) (lf 132504104607917)) (lf 132507057823917) (lf 3359103)) (node (node (lf 84122774184073) (lf 974928) (lf 84122774184073) (lf 84122774184073)) (node (lf 68723839311931) (lf 990873288056553492) (lf 68723839311931) (lf 68723839311931)) (lf 2023655) (lf 125356405981236)) (node (node (lf 52229017165839) (lf 8707601867903835865096) (lf 52229017165839) (lf 52229017165839)) (node (lf 5839167571) (lf 792721500716531744) (lf 5839167571) (lf 5839167571)) (lf 141304224751809) (lf 9150341751067296202780)) (node (node (lf 15503532199) (lf 90169349013516) (lf 15503532199) (lf 15503532199)) (node (lf 1843297) (lf 129757136912476) (lf 1843297) (lf 1843297)) (lf 3506487) (lf 8855446054063609479208)))) (node (node (node (node (lf 286739) (lf 9371810775139363586092) (lf 286739) (lf 286739)) (node (lf 6789194545579406164104) (lf 76972122750988) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 7181459491) (lf 140746078945350) (lf 7181459491) (lf 7181459491)) (lf 3211601)) (node (node (lf 1215997189164187654) (lf 98415417982984) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 828761849185206420) (lf 6308888590) (lf 828761849185206420) (lf 828761849185206420)) (lf 8657969233) (lf 126454307012636)) (node (node (lf 102265185861787) (lf 5460866824533992112136) (lf 102265185861787) (lf 102265185861787)) (node (lf 8523341855) (lf 738675007592628250) (lf 8523341855) (lf 8523341855)) (lf 114852675792889672658288700) (lf 15034024032)) (node (node (lf 106113677893785) (lf 1062924286098538504) (lf 106113677893785) (lf 106113677893785)) (node (lf 16711868617) (lf 11006345252) (lf 16711868617) (lf 16711868617)) (lf 3178761) (lf 1008916278163537948))) (node (node (node (lf 106501) (lf 8412670162993851039802) (lf 106501) (lf 106501)) (node (lf 11068532865974057410596) (lf 792714901499052046) (lf 11068532865974057410596) (lf 11068532865974057410596)) (lf 1099008066820260004) (lf 3342687)) (node (node (lf 83418980732527781374738436) (lf 1112518859728715788) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 2023615) (lf 87970862596116) (lf 2023615) (lf 2023615)) (lf 2023651) (lf 95668786282536)) (node (node (lf 51129505521685) (lf 990866690986328072) (lf 51129505521685) (lf 51129505521685)) (node (lf 106115691323553) (lf 84667764621338) (lf 106115691323553) (lf 106115691323553)) (lf 1153061709118619838) (lf 131956697071716)) (node (node (lf 95119098552483) (lf 5903624713299868942348) (lf 95119098552483) (lf 95119098552483)) (node (lf 6376104027) (lf 1062939679261327396) (lf 6376104027) (lf 6376104027)) (lf 3277077) (lf 8486529180390187106332))) (node (node (node (lf 11208302727) (lf 9372062987713613070400) (lf 11208302727) (lf 11208302727)) (node (lf 62125695688749) (lf 738678302235164686) (lf 62125695688749) (lf 62125695688749)) (lf 1621361844068073572) (lf 3252619)) (node (node (lf 10671546515) (lf 135800423940128) (lf 10671546515) (lf 10671546515)) (node (lf 16711688377) (lf 9932685332) (lf 16711688377) (lf 16711688377)) (lf 16712114389) (lf 123156845821996)) (node (node (lf 121506840682637) (lf 8707556831907562078216) (lf 121506840682637) (lf 121506840682637)) (node (lf 178127595274244) (lf 738678306127511584) (lf 178127595274244) (lf 178127595274244)) (lf 70926621089889) (lf 8264852999531353325596)) (node (node (lf 8412490009117514285188) (lf 693631313797922828) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 123160135106716) (lf 770108) (lf 123160135106716) (lf 123160135106716)) (lf 3309861) (lf 900815594260381736))) (node (node (node (lf 900812294652502148) (lf 9298240000213807661152) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1080961229026328744) (lf 491534) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 1135039063399366828) (lf 3309953)) (node (node (lf 88520954912905) (lf 15839158380) (lf 88520954912905) (lf 88520954912905)) (node (lf 33539064438813) (lf 81370169344020) (lf 33539064438813) (lf 33539064438813)) (lf 17249018041) (lf 105565599039546)) (node (node (lf 88521357615255) (lf 9127378952) (lf 88521357615255) (lf 88521357615255)) (node (lf 6241820755) (lf 990879885126238240) (lf 6241820755) (lf 6241820755)) (lf 141303956250817) (lf 7822194192156302082076)) (node (node (lf 15503515783) (lf 8707601870102859120652) (lf 15503515783) (lf 15503515783)) (node (lf 70925010329681) (lf 96762392526896) (lf 70925010329681) (lf 70925010329681)) (lf 3350935) (lf 8855473075661373751336)))) (node (node (node (node (lf 1335429) (lf 1080973873275338796) (lf 1335429) (lf 1335429)) (node (lf 828759099802173576) (lf 76972122832908) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 827491) (lf 1153051255569743942) (lf 827491) (lf 827491)) (lf 3342673)) (node (node (lf 10134659219) (lf 1112477078286237708) (lf 10134659219) (lf 10134659219)) (node (lf 466967) (lf 129749620604942) (lf 466967) (lf 466967)) (lf 17248952557) (lf 139648446742556)) (node (node (lf 18143888236565) (lf 630578719320277000) (lf 18143888236565) (lf 18143888236565)) (node (lf 17114341567) (lf 10335256602) (lf 17114341567) (lf 17114341567)) (lf 141304224653533) (lf 16644636792)) (node (node (lf 1008894837821505688) (lf 1152996279988240392) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 16711950549) (lf 11006623780) (lf 16711950549) (lf 16711950549)) (lf 3178765) (lf 1117002669220626460))) (node (node (node (lf 9463472261) (lf 8855464078357723643962) (lf 9463472261) (lf 9463472261)) (node (lf 130303739076749) (lf 990873288056143886) (lf 130303739076749) (lf 130303739076749)) (lf 6912794663) (lf 3514795)) (node (node (lf 99516339658901) (lf 1466382) (lf 99516339658901) (lf 99516339658901)) (node (lf 3825639449) (lf 8117288049742616723476) (lf 3825639449) (lf 3825639449)) (lf 1728691) (lf 13423149096)) (node (node (lf 33537050976269) (lf 5682263782215928414216) (lf 33537050976269) (lf 33537050976269)) (node (lf 141300197695665) (lf 84668704227354) (lf 141300197695665) (lf 141300197695665)) (lf 70927023841345) (lf 131956831289446)) (node (node (lf 125906229436579) (lf 666609714691473420) (lf 125906229436579) (lf 125906229436579)) (node (lf 68725718605909) (lf 9445723847825856102436) (lf 68725718605909) (lf 68725718605909)) (lf 3424537) (lf 8855473069064303984668))) (node (node (node (lf 1188972292462395396) (lf 1026943873765376096) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 35737416605737) (lf 87966299193358) (lf 35737416605737) (lf 35737416605737)) (lf 1630370142566047842) (lf 3506553)) (node (node (lf 1253401) (lf 806241101328810020) (lf 1253401) (lf 1253401)) (node (lf 67624059232283) (lf 129752305074196) (lf 67624059232283) (lf 67624059232283)) (lf 16443547829) (lf 138550008840236)) (node (node (lf 990879889489084556) (lf 720650711867850760) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1646728) (lf 10737909792) (lf 1646728) (lf 1646728)) (lf 116061638510497148659695712) (lf 6862945485923151052828)) (node (node (lf 3154452519) (lf 6051252709085342334988) (lf 3154452519) (lf 3154452519)) (node (lf 53332690034775) (lf 14764703814) (lf 53332690034775) (lf 53332690034775)) (lf 3408175) (lf 954873083440300072))) (node (node (node (lf 1155085) (lf 8855473108646722584676) (lf 1155085) (lf 1155085)) (node (lf 483379) (lf 770062) (lf 483379) (lf 483379)) (lf 17114734823) (lf 131951596797976)) (node (node (lf 10268876937) (lf 1153019922709741616) (lf 10268876937) (lf 10268876937)) (node (lf 35738221977629) (lf 1062930883168419860) (lf 35738221977629) (lf 35738221977629)) (lf 8389615675) (lf 131953878499386)) (node (node (lf 104464343359638) (lf 129751499767816) (lf 104464343359638) (lf 104464343359638)) (node (lf 12544308438262509879316) (lf 1062937480237989920) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 9482770506747171700928) (lf 9150359765465805717532)) (node (node (lf 3288670245) (lf 9395896332) (lf 3288670245) (lf 3288670245)) (node (lf 53332555735073) (lf 990888681219424304) (lf 53332555735073) (lf 53332555735073)) (lf 3195205) (lf 9150666016837537234984)))) (node (node (node (node (lf 89070240841860) (lf 9150611975841031946284) (lf 89070240841860) (lf 89070240841860)) (node (lf 26941055082509) (lf 8707854071681992327180) (lf 26941055082509) (lf 26941055082509)) (node (lf 827429) (lf 129749620605008) (lf 827429) (lf 827429)) (lf 3408215)) (node (node (lf 14161240211) (lf 16577036300) (lf 14161240211) (lf 14161240211)) (node (lf 1515687) (lf 84672327663636) (lf 1515687) (lf 1515687)) (lf 140753663525040) (lf 117658348077086)) (node (node (lf 15944730714125) (lf 8707493781512778776584) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819226783) (lf 129752707727386) (lf 12819226783) (lf 12819226783)) (lf 1153060609606910172) (lf 138552693194836)) (node (node (lf 1008911880453062808) (lf 792710503452491788) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 16711950489) (lf 792723700679311396) (lf 16711950489) (lf 16711950489)) (lf 3293453) (lf 8265105201110486532124))) (node (node (node (lf 11074117765) (lf 954873085050912832) (lf 11074117765) (lf 11074117765)) (node (lf 26941189316623) (lf 10334978062) (lf 26941189316623) (lf 26941189316623)) (lf 6913040425) (lf 3195245)) (node (node (lf 7822122132367603810436) (lf 129749620252686) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3825541145) (lf 738671707447132180) (lf 3825541145) (lf 3825541145)) (lf 8121131109) (lf 131952670539816)) (node (node (lf 88521223397525) (lf 666607517010395144) (lf 88521223397525) (lf 88521223397525)) (node (lf 1153027620231119024) (lf 1062934181703303194) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 70927023743073) (lf 139654083887216)) (node (node (lf 99517145063557) (lf 8707529812508821061644) (lf 99517145063557) (lf 99517145063557)) (node (lf 68725718556701) (lf 11811815472) (lf 68725718556701) (lf 68725718556701)) (lf 3277083) (lf 7822176178857304195102))) (node (node (node (lf 110511187370119) (lf 1117018065336205412) (lf 110511187370119) (lf 110511187370119)) (node (lf 106114751783081) (lf 11006148622) (lf 106114751783081) (lf 106114751783081)) (lf 13429788193594314407980) (lf 3391869)) (node (node (lf 10330428900450345598996) (lf 1466428) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 137451504287898) (lf 792714904586289172) (lf 137451504287898) (lf 137451504287898)) (lf 974951) (lf 105565196386356)) (node (node (lf 18144022454287) (lf 6493992579054663139336) (lf 18144022454287) (lf 18144022454287)) (node (lf 22549364817) (lf 10738188320) (lf 22549364817) (lf 22549364817)) (lf 141304358969537) (lf 8264898035527627112476)) (node (node (lf 6912598055) (lf 720652911562194956) (lf 6912598055) (lf 6912598055)) (node (lf 69825498701855) (lf 770128) (lf 69825498701855) (lf 69825498701855)) (lf 3391797) (lf 1080973873006903336))) (node (node (node (lf 1206988891270258698) (lf 9150666049822886068324) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 1532083) (lf 1062946276330831886) (lf 1532083) (lf 1532083)) (lf 139654084739246) (lf 98966515908636)) (node (node (lf 6789122479188201341064) (lf 12013142086) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 68723570810925) (lf 720660608143589402) (lf 68723570810925) (lf 68723570810925)) (lf 16980598971) (lf 13423345728)) (node (node (lf 53328528793629) (lf 8707655911099364409352) (lf 53328528793629) (lf 53328528793629)) (node (lf 14832803989) (lf 1062937480238071840) (lf 14832803989) (lf 14832803989)) (lf 3195139) (lf 900822190524940316)) (node (node (lf 89462576903014139050622984) (lf 140746884644876) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 12987084341976316379168) (lf 8707854091473201627184) (lf 12987084341976316379168) (lf 12987084341976316379168)) (lf 3342661) (lf 7084387488397454164012))))) (node (node (node (node (node (lf 155653) (lf 8486367059599694495788) (lf 155653) (lf 155653)) (node (lf 97318121808009) (lf 990868890009960460) (lf 97318121808009) (lf 97318121808009)) (node (lf 140752589652128) (lf 120952453726278) (lf 140752589652128) (lf 140752589652128)) (lf 3195211)) (node (node (lf 11544002701) (lf 1112466082901360648) (lf 11544002701) (lf 11544002701)) (node (lf 93091568007182266614972436) (lf 6308806670) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 70926084186193) (lf 117658213859356)) (node (node (lf 85232590957988797898440714) (lf 120954265763920) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 4228341791) (lf 738675005982015514) (lf 4228341791) (lf 4228341791)) (lf 70926889361469) (lf 136352327729216)) (node (node (lf 106113677910173) (lf 1152996279988043784) (lf 106113677910173) (lf 106113677910173)) (node (lf 135254360342678) (lf 1062937480238186528) (lf 135254360342678) (lf 135254360342678)) (lf 3514795) (lf 8855301932278463594524))) (node (node (node (lf 73733) (lf 8855301945472603127860) (lf 73733) (lf 73733)) (node (lf 59927477723173) (lf 720657306387382286) (lf 59927477723173) (lf 59927477723173)) (lf 134156258156770) (lf 3277149)) (node (node (lf 46731190542357) (lf 990890333708189708) (lf 46731190542357) (lf 46731190542357)) (node (lf 1466519) (lf 8117261028144852451348) (lf 1466519) (lf 1466519)) (lf 2007251) (lf 138549069316126)) (node (node (lf 51131384569883) (lf 792708304429236232) (lf 51131384569883) (lf 51131384569883)) (node (lf 70922862567457) (lf 8707655920994969059354) (lf 70922862567457) (lf 70922862567457)) (lf 115457138711704186634616894) (lf 136354475212896)) (node (node (lf 88255274378863047984037892) (lf 1062926485121253388) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1117010369560772760) (lf 1062939679261245476) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 3260687) (lf 8855446047466539712540))) (node (node (node (lf 1543626759) (lf 8855464081656258527296) (lf 1543626759) (lf 1543626759)) (node (lf 1450033) (lf 990876586591076366) (lf 1450033) (lf 1450033)) (lf 7584129065) (lf 3391859)) (node (node (lf 5838675991) (lf 135799618797588) (lf 5838675991) (lf 5838675991)) (node (lf 16711622837) (lf 9445471637450629873684) (lf 16711622837) (lf 16711622837)) (lf 7852433461) (lf 102266124582956)) (node (node (lf 121506572230797) (lf 6493947543058389352456) (lf 121506572230797) (lf 121506572230797)) (node (lf 21743960068) (lf 738678304516898848) (lf 21743960068) (lf 21743960068)) (lf 70926889590849) (lf 9372026936926361485336)) (node (node (lf 125906229436549) (lf 6493947545257412608012) (lf 125906229436549) (lf 125906229436549)) (node (lf 139103322218709) (lf 573500) (lf 139103322218709) (lf 139103322218709)) (lf 3359011) (lf 900814494748737576))) (node (node (node (lf 900803497552822404) (lf 1135043458961997944) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 132504104607913) (lf 1062939679260966926) (lf 132504104607913) (lf 132504104607913)) (lf 139104396091565) (lf 3383707)) (node (node (lf 10268893333) (lf 2023504) (lf 10268893333) (lf 10268893333)) (node (lf 33539064504365) (lf 81370169262100) (lf 33539064504365) (lf 33539064504365)) (lf 2023639) (lf 131953475846196)) (node (node (lf 52228882915343) (lf 9445471630853560107016) (lf 52228882915343) (lf 52228882915343)) (node (lf 14430134419) (lf 8117360113933724549152) (lf 14430134419) (lf 14430134419)) (lf 141304224686305) (lf 9297915703657241051164)) (node (node (lf 15503515811) (lf 738667308729532428) (lf 15503515811) (lf 15503515811)) (node (lf 53332690051153) (lf 140752253354076) (lf 53332690051153) (lf 53332690051153)) (lf 3522871) (lf 8486529186987256873000)))) (node (node (node (node (lf 9518673074317735018500) (lf 954873083708735532) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 828759099802173604) (lf 1062926485121712140) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 15504023779) (lf 1062970465587003462) (lf 15504023779) (lf 15504023779)) (lf 3244369)) (node (node (lf 9961448981879698046982) (lf 98415686041612) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1098979476296319140) (lf 140746078945294) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 8657969201) (lf 131951865233436)) (node (node (lf 102265051635858) (lf 5682227753418909384712) (lf 102265051635858) (lf 102265051635858)) (node (lf 12953575611) (lf 8707601877799440515098) (lf 12953575611) (lf 12953575611)) (lf 141304224768237) (lf 15302459492)) (node (node (lf 123708011454621) (lf 990866691121184776) (lf 123708011454621) (lf 123708011454621)) (node (lf 14430052505) (lf 11006427172) (lf 14430052505) (lf 14430052505)) (lf 3211529) (lf 1026930676673052700))) (node (node (node (lf 2483200005) (lf 8486457139288823463994) (lf 2483200005) (lf 2483200005)) (node (lf 97318390243469) (lf 81367887151118) (lf 97318390243469) (lf 97318390243469)) (lf 134156258156708) (lf 3375457)) (node (node (lf 83418980840616371454885892) (lf 1153019920293822476) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1368215) (lf 720657308266528788) (lf 1368215) (lf 1368215)) (lf 2056419) (lf 98967321215016)) (node (node (lf 33537319477261) (lf 74773099036680) (lf 33537319477261) (lf 33537319477261)) (node (lf 141300197744817) (lf 84668704145434) (lf 141300197744817) (lf 141300197744817)) (lf 2105473) (lf 136354743648356)) (node (node (lf 99517145063587) (lf 6051198665889813790732) (lf 99517145063587) (lf 99517145063587)) (node (lf 6241869851) (lf 1153011673150914596) (lf 6241869851) (lf 6241869851)) (lf 3326229) (lf 8855464061865049227292))) (node (node (node (lf 91269532549255) (lf 1035944475950366804) (lf 91269532549255) (lf 91269532549255)) (node (lf 35737416622121) (lf 10737680398) (lf 35737416622121) (lf 35737416622121)) (lf 1621361844068073512) (lf 3375481)) (node (node (lf 14429642899) (lf 135800424022048) (lf 14429642899) (lf 14429642899)) (node (lf 12416524441) (lf 9932767252) (lf 12416524441) (lf 12416524441)) (lf 16712114357) (lf 125355869110316)) (node (node (lf 121506572181645) (lf 6051252706886319079432) (lf 121506572181645) (lf 121506572181645)) (node (lf 179226167271430) (lf 8707601881097975398432) (lf 179226167271430) (lf 179226167271430)) (lf 70926621089857) (lf 8412426952121298173980)) (node (node (lf 8412526037914533249156) (lf 8117261023746805940236) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1135030266232471708) (lf 15838576700) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 3506473) (lf 8412526037910170271784))) (node (node (node (lf 106507) (lf 9372026976508780085344) (lf 106507) (lf 106507)) (node (lf 1080969475564880040) (lf 573454) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 131957302001836) (lf 85772107743256)) (node (node (lf 101715631349909) (lf 98418102337584) (lf 101715631349909) (lf 101715631349909)) (node (lf 68723570860077) (lf 1062930883168305172) (lf 68723570860077) (lf 68723570860077)) (lf 1153058410315284664) (lf 13423296570)) (node (node (lf 105014166282395) (lf 9127460872) (lf 105014166282395) (lf 105014166282395)) (node (lf 5704933397) (lf 1062937480237908000) (lf 5704933397) (lf 5704933397)) (lf 141303956119745) (lf 8264916049926136627228)) (node (node (lf 1384489) (lf 96766418878476) (lf 1384489) (lf 1384489)) (node (lf 53332689952801) (lf 990888681219342384) (lf 53332689952801) (lf 53332689952801)) (lf 3522881) (lf 9150620980841263448104)))) (node (node (node (node (lf 1204359) (lf 1117002670294368300) (lf 1204359) (lf 1204359)) (node (lf 828759099802157192) (lf 1062926485121794060) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 893029) (lf 120952588042320) (lf 893029) (lf 893029)) (lf 3391829)) (node (node (lf 10403094675) (lf 9395658764) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730989123072213014) (lf 140746079059982) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 16175177905) (lf 92369580261406)) (node (node (lf 18143888236557) (lf 630578719991365640) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819325103) (lf 10335420442) (lf 12819325103) (lf 12819325103)) (lf 139104664527069) (lf 16913072252)) (node (node (lf 8265006124671624773784) (lf 666609712007069708) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 16711852233) (lf 129753378816036) (lf 16711852233) (lf 16711852233)) (lf 3195149) (lf 1135017067730141212))) (node (node (node (lf 10000343173) (lf 9150611983537613340730) (lf 10000343173) (lf 10000343173)) (node (lf 129754184655012) (lf 81370168852494) (lf 129754184655012) (lf 129754184655012)) (lf 135255434215590) (lf 3309929)) (node (node (lf 99516071190661) (lf 12012978190) (lf 99516071190661) (lf 99516071190661)) (node (lf 8120639541) (lf 8707583860102396117012) (lf 8120639541) (lf 8120639541)) (lf 9224480056518695862450) (lf 123156577386536)) (node (node (lf 51129237020685) (lf 6051198663690790535176) (lf 51129237020685) (lf 51129237020685)) (node (lf 141300197695649) (lf 1062934181703188506) (lf 141300197695649) (lf 141300197695649)) (lf 70927023808625) (lf 136354877866086)) (node (node (lf 99517413531813) (lf 666609715362562060) (lf 99517413531813) (lf 99517413531813)) (node (lf 68725987057749) (lf 1062939679261442084) (lf 68725987057749) (lf 68725987057749)) (lf 3490073) (lf 9150620974244193681436))) (node (node (node (lf 1188972293469052934) (lf 1117015866312949856) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 62125695672361) (lf 990879885126008846) (lf 62125695672361) (lf 62125695672361)) (lf 1941613) (lf 3187075)) (node (node (lf 18143619751945) (lf 1062947929356861476) (lf 18143619751945) (lf 18143619751945)) (node (lf 94905178124558541550665754) (lf 140747421515796) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 16443416757) (lf 139649520484396)) (node (node (lf 990878240020267148) (lf 720650712538939400) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 876635) (lf 10737991712) (lf 876635) (lf 876635)) (lf 116061638501487749844697152) (lf 900812294920142876)) (node (node (lf 6912548903) (lf 87970325725196) (lf 6912548903) (lf 6912548903)) (node (lf 53332690034719) (lf 770118) (lf 53332690034719) (lf 53332690034719)) (lf 3457327) (lf 1008916278968844328))) (node (node (node (lf 24740957888517) (lf 9150621013826612281444) (lf 24740957888517) (lf 24740957888517)) (node (lf 417827) (lf 15838576654) (lf 417827) (lf 417827)) (lf 2089201) (lf 138548666662936)) (node (node (lf 101715631349897) (lf 7986528316) (lf 101715631349897) (lf 101715631349897)) (node (lf 68723839311925) (lf 1153002877058007060) (lf 68723839311925) (lf 68723839311925)) (lf 8523833403) (lf 136351925076026)) (node (node (lf 104464276209814) (lf 792708306576998408) (lf 104464276209814) (lf 104464276209814)) (node (lf 14832804051) (lf 1153009474127577120) (lf 14832804051) (lf 14832804051)) (lf 9482770506746634698944) (lf 9297933718055750565916)) (node (node (lf 2751766537) (lf 120955675049996) (lf 2751766537) (lf 2751766537)) (node (lf 70925010313249) (lf 96763332132912) (lf 70925010313249) (lf 70925010313249)) (lf 3227973) (lf 6862999537914772619308)))) (node (node (node (node (lf 1089541) (lf 9298276000423524368428) (lf 1089541) (lf 1089541)) (node (lf 33538393350157) (lf 1062926485121908748) (lf 33538393350157) (lf 33538393350157)) (node (lf 7315693605) (lf 140746079060048) (lf 7315693605) (lf 7315693605)) (lf 3473751)) (node (node (lf 7748434236364146507923) (lf 806241099718197260) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515671) (lf 6493947549655459119124) (lf 1515671) (lf 1515671)) (lf 111830139851395718072385586) (lf 123155906297886)) (node (node (lf 33537051025429) (lf 9445363544462503018504) (lf 33537051025429) (lf 33537051025429)) (node (lf 17114325167) (lf 792718201510559770) (lf 17114325167) (lf 17114325167)) (lf 1139548161054703836) (lf 123159664394326)) (node (node (lf 10699552943005363372067) (lf 76970511679500) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 16711753881) (lf 8707655926492527198244) (lf 16711753881) (lf 16711753881)) (lf 3326221) (lf 8412679153700431380508))) (node (node (node (lf 11074183301) (lf 8855446067257749012544) (lf 11074183301) (lf 11074183301)) (node (lf 1360121175547961382) (lf 792718200033984526) (lf 1360121175547961382) (lf 1360121175547961382)) (lf 8121098343) (lf 3244397)) (node (node (lf 7822230220957885309074) (lf 129750358917134) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 8120639529) (lf 738671708118220820) (lf 8120639529) (lf 8120639529)) (lf 8121131093) (lf 136350717116456)) (node (node (lf 88521223397517) (lf 8117233999950018412552) (lf 88521223397517) (lf 88521223397517)) (node (lf 1153027620231119008) (lf 1153006175592890394) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 70927023743041) (lf 138555109113976)) (node (node (lf 125906229469349) (lf 9445399575458545303564) (lf 125906229469349) (lf 125906229469349)) (node (lf 12839492374438441861204) (lf 120958090969136) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 3178785) (lf 8855301933377975222302))) (node (node (node (lf 110512261111943) (lf 1080990367828803686) (lf 110512261111943) (lf 110512261111943)) (node (lf 132504104607919) (lf 792723697592205326) (lf 132504104607919) (lf 132504104607919)) (lf 13429788191944845590572) (lf 3416479)) (node (node (lf 10330428896601853558792) (lf 1466438) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35738222026805) (lf 8707655917696434176020) (lf 35738222026805) (lf 35738222026805)) (lf 974935) (lf 13423247412)) (node (node (lf 52229017165851) (lf 738665109706276872) (lf 52229017165851) (lf 52229017165851)) (node (lf 22549495889) (lf 129753110380576) (lf 22549495889) (lf 22549495889)) (lf 141304358904033) (lf 8412471988117571960860)) (node (node (lf 11342766243) (lf 8117288045344570212364) (lf 11342766243) (lf 11342766243)) (node (lf 52232909938719) (lf 15838576720) (lf 52232909938719) (lf 52232909938719)) (lf 3522869) (lf 1117002670025932840))) (node (node (node (lf 9887652997285959254020) (lf 9298276031209849946212) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1466531) (lf 4698112014) (lf 1466531) (lf 1466531)) (lf 1974385) (lf 102265050841116)) (node (node (lf 1269787) (lf 16576544838) (lf 1269787) (lf 1269787)) (node (lf 68723570810909) (lf 8117288053041151606810) (lf 68723570810909) (lf 68723570810909)) (lf 17114816699) (lf 123158187999296)) (node (node (lf 53328528777241) (lf 74771488800776) (lf 53328528777241) (lf 53328528777241)) (node (lf 1098999269653364884) (lf 1153009474127659040) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3227907) (lf 8412553052910864777244)) (node (node (lf 97318121824421) (lf 792710504929165324) (lf 97318121824421) (lf 97318121824421)) (node (lf 17248821469) (lf 1062946276331208752) (lf 17248821469) (lf 17248821469)) (lf 3162439) (lf 900822191598682156))))) (node (node (node (node (node (lf 155655) (lf 8855301941074556616748) (lf 155655) (lf 155655)) (node (lf 101716168319113) (lf 76971183226892) (lf 101716168319113) (lf 101716168319113)) (node (lf 7181492323) (lf 6308888646) (lf 7181492323) (lf 7181492323)) (lf 3342667)) (node (node (lf 94568470126724) (lf 12013600776) (lf 94568470126724) (lf 94568470126724)) (node (lf 101716973625493) (lf 140746078863374) (lf 101716973625493) (lf 101716973625493)) (lf 70926084186161) (lf 123155772080156)) (node (node (lf 837756402579759250) (lf 135805524607056) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 4228243487) (lf 738675006653104154) (lf 4228243487) (lf 4228243487)) (lf 68726792364093) (lf 138551351017536)) (node (node (lf 106113677910169) (lf 990866690986868744) (lf 106113677910169) (lf 106113677910169)) (node (lf 15101255881) (lf 1153009474127773728) (lf 15101255881) (lf 15101255881)) (lf 3547567) (lf 9371810766343270563868))) (node (node (node (lf 1409392645) (lf 954873084245606452) (lf 1409392645) (lf 1409392645)) (node (lf 59926403915789) (lf 738671705165299726) (lf 59926403915789) (lf 59926403915789)) (lf 129757741858980) (lf 3342685)) (node (node (lf 46732801155093) (lf 1112510063635562508) (lf 46732801155093) (lf 46732801155093)) (node (lf 1564839) (lf 8707556838504631844884) (lf 1564839) (lf 1564839)) (lf 2007219) (lf 139648580960286)) (node (node (lf 18143888187405) (lf 74770817335304) (lf 18143888187405) (lf 18143888187405)) (node (lf 70922862469153) (lf 990876586591354906) (lf 70922862469153) (lf 70922862469153)) (lf 17249067259) (lf 138553498501216)) (node (node (lf 88255274414891845003001860) (lf 1152998479010840588) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1117015867253129368) (lf 990882084149657636) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 3326223) (lf 9150593952646429409308))) (node (node (node (lf 4764852231) (lf 9298239982621621616704) (lf 4764852231) (lf 4764852231)) (node (lf 26941189365801) (lf 84668703784974) (lf 26941189365801) (lf 26941189365801)) (lf 8120999977) (lf 3424627)) (node (node (lf 5838725143) (lf 12013748250) (lf 5838725143) (lf 5838725143)) (node (lf 12953526441) (lf 96766955749396) (lf 12953526441) (lf 12953526441)) (lf 16980582645) (lf 105564659515436)) (node (node (lf 88521223348365) (lf 693629114774667272) (lf 88521223348365) (lf 88521223348365)) (node (lf 21744091140) (lf 738678305187987488) (lf 21744091140) (lf 21744091140)) (lf 70926889525345) (lf 6198817663272125448220)) (node (node (lf 6641602578041397330052) (lf 693631312455745548) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 139103322218653) (lf 655420) (lf 139103322218653) (lf 139103322218653)) (lf 3457315) (lf 8412490009113151242280))) (node (node (node (lf 900812293645844612) (lf 1144050658216755320) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 864788446912544936) (lf 1153011673150554126) (lf 864788446912544936) (lf 864788446912544936)) (lf 139104127590573) (lf 3408255)) (node (node (lf 88520954929289) (lf 14765416540) (lf 88520954929289) (lf 88520954929289)) (node (lf 33539064504349) (lf 1062930883168223252) (lf 33539064504349) (lf 33539064504349)) (lf 2039929) (lf 138550545711156)) (node (node (lf 52228882882575) (lf 96766150443016) (lf 52228882882575) (lf 52228882882575)) (node (lf 117661972979858) (lf 792721501656055840) (lf 117661972979858) (lf 117661972979858)) (lf 141304224686273) (lf 6862963500321660567580)) (node (node (lf 11745419399) (lf 738667310071709708) (lf 11745419399) (lf 11745419399)) (node (lf 70925010329693) (lf 15838576734) (lf 70925010329693) (lf 70925010329693)) (lf 3359035) (lf 8855464068462118993960)))) (node (node (node (node (lf 1106053) (lf 1026930677746794540) (lf 1106053) (lf 1106053)) (node (lf 792726454291169416) (lf 1152998479011299340) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 15504007331) (lf 1153042459476590662) (lf 15504007331) (lf 15504007331)) (lf 3260753)) (node (node (lf 1204243) (lf 135799081385996) (lf 1204243) (lf 1204243)) (node (lf 1098979476296319124) (lf 120952588042254) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 7583965233) (lf 136349911810076)) (node (node (lf 102265185853586) (lf 76974940848136) (lf 102265185853586) (lf 102265185853586)) (node (lf 12953575599) (lf 9445471640749164757018) (lf 12953575599) (lf 12953575599)) (lf 139105067180253) (lf 15436677222)) (node (node (lf 123708011454617) (lf 8707854069482969071624) (lf 123708011454617) (lf 123708011454617)) (node (lf 16711868569) (lf 11006509092) (lf 16711868569) (lf 16711868569)) (lf 3227913) (lf 1035937875927810076))) (node (node (node (lf 172037) (lf 9150539925943575281722) (lf 172037) (lf 172037)) (node (lf 130304007577765) (lf 81368558239758) (lf 130304007577765) (lf 130304007577765)) (lf 1892455) (lf 3440993)) (node (node (lf 99516071190675) (lf 1153057303689166860) (lf 99516071190675) (lf 99516071190675)) (node (lf 9076653869361316282518) (lf 720657308937617428) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 1859795) (lf 102265856147496)) (node (node (lf 51129505521677) (lf 1062924286097997832) (lf 51129505521677) (lf 51129505521677)) (node (lf 141300197744801) (lf 1062934181703106586) (lf 141300197744801) (lf 141300197744801)) (lf 70927023841401) (lf 138553766936676)) (node (node (lf 125905424130211) (lf 81373255860236) (lf 125905424130211) (lf 125905424130211)) (node (lf 6376087579) (lf 990882084283973668) (lf 6376087579) (lf 6376087579)) (lf 3375385) (lf 9150611967044938924060))) (node (node (node (lf 1122313) (lf 1080980472224153684) (lf 1122313) (lf 1122313)) (node (lf 62125695688745) (lf 792721498568917006) (lf 62125695688745) (lf 62125695688745)) (lf 7315742819) (lf 3424633)) (node (node (lf 10671546503) (lf 1112510064977739808) (lf 10671546503) (lf 10671546503)) (node (lf 16711622825) (lf 120956211920916) (lf 16711622825) (lf 16711622825)) (lf 16980549861) (lf 131952938975276)) (node (node (lf 720662262378037388) (lf 87970057289736) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 179227241013254) (lf 9445471644047699640352) (lf 179227241013254) (lf 179227241013254)) (lf 70926620958785) (lf 9150296715071022415900)) (node (node (lf 8412526040113556504708) (lf 8707556834106585333772) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 138553499295900) (lf 17180917820) (lf 138553499295900) (lf 138553499295900)) (lf 3375405) (lf 7822257249148155150376))) (node (node (node (lf 122891) (lf 9298276029010826690656) (lf 122891) (lf 122891)) (node (lf 1080969475564863656) (lf 655374) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 138554573168812) (lf 86871619387416)) (node (node (lf 10805780629) (lf 135801497763888) (lf 10805780629) (lf 10805780629)) (node (lf 68723570860061) (lf 990873288190951444) (lf 68723570860061) (lf 68723570860061)) (lf 8523849851) (lf 123157785346106)) (node (node (lf 87971601793174) (lf 120955406614536) (lf 87971601793174) (lf 87971601793174)) (node (lf 7852499029) (lf 87966299504672) (lf 7852499029) (lf 7852499029)) (lf 141303419248833) (lf 8412490002516081475612)) (node (node (lf 3288670247) (lf 9395732492) (lf 3288670247) (lf 3288670247)) (node (lf 70925010329633) (lf 96763332050992) (lf 70925010329633) (lf 70925010329633)) (lf 3547567) (lf 9298194933431208296488)))) (node (node (node (node (lf 1335431) (lf 8855446056262632734764) (lf 1335431) (lf 1335431)) (node (lf 1417261) (lf 1152998479011381260) (lf 1417261) (lf 1417261)) (node (lf 7315693605) (lf 1062970465587003472) (lf 7315693605) (lf 7315693605)) (lf 3490133)) (node (node (lf 14161191059) (lf 12013633548) (lf 14161191059) (lf 14161191059)) (node (lf 1515699) (lf 1153051255569743886) (lf 1515699) (lf 1515699)) (lf 17248952497) (lf 102265185058846)) (node (node (lf 33537319477275) (lf 8117197971152999383048) (lf 33537319477275) (lf 33537319477275)) (node (lf 12819325087) (lf 120956614574106) (lf 12819325087) (lf 12819325087)) (lf 1153060609606975724) (lf 17047289982)) (node (node (lf 1008911880453079196) (lf 738667307118739468) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 16711950537) (lf 792723699739787300) (lf 16711950537) (lf 16711950537)) (lf 3244301) (lf 8412670146501176623132))) (node (node (node (lf 11074084997) (lf 9298185936127558189114) (lf 11074084997) (lf 11074084997)) (node (lf 129754184654988) (lf 1062930883167813646) (lf 129754184654988) (lf 129754184654988)) (lf 7584145509) (lf 3441003)) (node (node (lf 117110136316053) (lf 5369126926) (lf 117110136316053) (lf 117110136316053)) (node (lf 4362543129) (lf 90169885884436) (lf 4362543129) (lf 4362543129)) (lf 2007157) (lf 125355600674856)) (node (node (lf 51131384569877) (lf 81372987424776) (lf 51131384569877) (lf 51131384569877)) (node (lf 141300197630113) (lf 990876586725834778) (lf 141300197630113) (lf 141300197630113)) (lf 70927023808609) (lf 136355548954736)) (node (node (lf 95119098552453) (lf 666609716033650700) (lf 95119098552453) (lf 95119098552453)) (node (lf 53332555767837) (lf 11811651632) (lf 53332555767837) (lf 53332555767837)) (lf 3162395) (lf 9150666010240467468316))) (node (node (node (lf 1188972293469052932) (lf 1035953272043389028) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 11216124835161333678124) (lf 87967238717454) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 68727060930667) (lf 3219847)) (node (node (lf 31337759285257) (lf 1112518861339328548) (lf 31337759285257) (lf 31337759285257)) (node (lf 104466155454618) (lf 792714902975676436) (lf 104466155454618) (lf 104466155454618)) (lf 991351) (lf 131953073193006)) (node (node (lf 990879889489035404) (lf 8707583853505326350344) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 181426532859914) (lf 10738073632) (lf 181426532859914) (lf 181426532859914)) (lf 141304359002361) (lf 7822176177757792567324)) (node (node (lf 3154436131) (lf 6493974566855176880140) (lf 3154436131) (lf 3154436131)) (node (lf 69825498701911) (lf 15838576710) (lf 69825498701911) (lf 69825498701911)) (lf 3211569) (lf 1026930677478359080))) (node (node (node (lf 1206980094170578948) (lf 9298194966416557129828) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 417811) (lf 990888681219162126) (lf 417811) (lf 417811)) (lf 2089191) (lf 92369446043676)) (node (node (lf 10805780617) (lf 16576462908) (lf 10805780617) (lf 10805780617)) (node (lf 35738221912093) (lf 87971265249306) (lf 35738221912093) (lf 35738221912093)) (lf 8255266875) (lf 138550948364346)) (node (node (lf 1318945) (lf 8117360100739585015816) (lf 1318945) (lf 1318945)) (node (lf 121510330785941) (lf 990879885126402080) (lf 121510330785941) (lf 121510330785941)) (lf 9482770504547611443392) (lf 900815593455075356)) (node (node (lf 3825606697) (lf 9396011020) (lf 3825606697) (lf 3825606697)) (node (lf 70925010214945) (lf 1062946276331094064) (lf 70925010214945) (lf 70925010214945)) (lf 3260741) (lf 7084360466799689891884)))) (node (node (node (node (lf 872488965) (lf 1117002670428586030) (lf 872488965) (lf 872488965)) (node (lf 59927477755949) (lf 1152998479011495948) (lf 59927477755949) (lf 59927477755949)) (node (lf 7852564517) (lf 1153051255569743952) (lf 7852564517) (lf 7852564517)) (lf 3490135)) (node (node (lf 1220629) (lf 135799081762828) (lf 1220629) (lf 1220629)) (node (lf 2023609) (lf 693635710502256660) (lf 2023609) (lf 2023609)) (lf 2023669) (lf 125354929586206)) (node (node (lf 51129237069845) (lf 666607512983814152) (lf 51129237069845) (lf 51129237069845)) (node (lf 1581121) (lf 792718202181648410) (lf 1581121) (lf 1581121)) (lf 1153060609204256988) (lf 139652339056726)) (node (node (lf 11208532131) (lf 76971182768140) (lf 11208532131) (lf 11208532131)) (node (lf 1117015867253227720) (lf 990882084149493796) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 3162383) (lf 9150548916650155622428))) (node (node (node (lf 1105927) (lf 9150593972437638709312) (lf 1105927) (lf 1105927)) (node (lf 11879702695) (lf 84666422083598) (lf 11879702695) (lf 11879702695)) (lf 7584145449) (lf 3309933)) (node (node (lf 7822230218758660702340) (lf 135805524606990) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12953526453) (lf 8117306064141126238228) (lf 12953526453) (lf 12953526453)) (lf 8389566549) (lf 138549740404776)) (node (node (lf 121506840682651) (lf 666607517949919240) (lf 121506840682651) (lf 121506840682651)) (node (lf 1153027620231053472) (lf 90170691190816) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 70927023611969) (lf 139654620758136)) (node (node (lf 125905424130181) (lf 5903651734897633214476) (lf 125905424130181) (lf 125905424130181)) (node (lf 12839366271999406669852) (lf 11811930160) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3211553) (lf 9150539910550412492830))) (node (node (node (lf 92919001325701) (lf 1117019164847833190) (lf 92919001325701) (lf 92919001325701)) (node (lf 106114751766697) (lf 90165322481678) (lf 106114751766697) (lf 106114751766697)) (lf 13429788193594314358828) (lf 3441021)) (node (node (lf 10330428900450345598984) (lf 655411) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 35738222026797) (lf 990873288056471572) (lf 35738222026797) (lf 35738222026797)) (lf 2040055) (lf 116560312827956)) (node (node (lf 18144022421519) (lf 738665111048454152) (lf 18144022421519) (lf 18144022421519)) (node (lf 184725470445649) (lf 140748226822176) (lf 184725470445649) (lf 184725470445649)) (lf 141304358904001) (lf 8486258964412544385052)) (node (node (lf 11745435815) (lf 8707583855704349605900) (lf 11745435815) (lf 11745435815)) (node (lf 69825364418591) (lf 17180917840) (lf 69825364418591) (lf 69825364418591)) (lf 3359031) (lf 1135017068535447592))) (node (node (node (lf 94568470126724) (lf 9372081021903331885156) (lf 94568470126724) (lf 94568470126724)) (node (lf 1466515) (lf 120952453562382) (lf 1466515) (lf 1466515)) (lf 8657969261) (lf 105563585773596)) (node (node (lf 32437673631771) (lf 135804450734150) (lf 32437673631771) (lf 32437673631771)) (node (lf 68723570745373) (lf 8707583863400931000346) (lf 68723570745373) (lf 68723570745373)) (lf 2072701) (lf 125357211287616)) (node (node (lf 10625756950164884652056) (lf 990866690986704904) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1761367) (lf 990879885260718112) (lf 1761367) (lf 1761367)) (lf 3252619) (lf 9150422815860589019164)) (node (node (lf 92919941079177) (lf 792710506539778060) (lf 92919941079177) (lf 92919941079177)) (node (lf 15101304993) (lf 120952453644348) (lf 15101304993) (lf 15101304993)) (lf 3211591) (lf 9150422824656682041388))))))
set_option maxRecDepth 524288 in
private def p19288 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x192602080888c8f341c03145c58082022a27ec095017506760ce85c4863313f418c82d88c8b05942928643800e0222100c20104120aba31cc06d190118de0158c488c67009c64245ef843e33b2292c07119190e0626e838089d3137444044d789ae13a21c1c4dd0705136626c85248a471364291410580e20412081c071020517ae21c8c24820301c4080428384e20a0a142c27105090236037808c811301bc044407780da01da03dc06d00f501f6036807c89f709ec27d45e98bde17a22f1c6510bc5160e2f585828b5b17ac2d645a78bd6169a1abc65706ad003632b800c8b93195c2e4461f8c66187a30bc6330c2d0676321819c8c53197432246058cba196a2bdc6650af5174633285d08c0718a4335457d8c9615f2300c64b0c01171e32a85c68af319542bc449d8c9212722f1c6470939114e31c84528bc318dc22943578c0a0d5a2e3c60306ad0a562f182948b8b178414a419d8b8e06722bdc5c5033900362bd800c8b07160c006457d8afa00322bcc579001930c60378c3083c7138c0f1409d84fe0272147c279051d10d62718434870b13941c24d0b86d20f2a642c06d02360244642807c9a1317cc2c64cfd81d633f2683c33119fd34160158227083a3122681c159032533fe0248cfe9a030cac120826c99ef01b467b4cff80960aba67ec0bb002a018a67dc14b19f300cc040406b805601aa67bc01f00d516462f5859080d70d74305859500ed01a6034800f00d533d628383c083a3010c65941c983a2004c0e44cf3858202e266dc1530cf12bee57d812d19b52bee4ed812115f5179614a85ef0bc916e632b85b898d331a4092813115f531a65bb81171661188e634862299e3121c5ee4cef95f227644e3811914092be657c8115025e2c9a57ccb6b02462be2676c22113dd33ae2c685958cae1652674c1b9041d33861108bcc8c83007c67046258c4a19042fb4ce7809a006a66ac03500c52bf616489cd99aa03ea4dfc9bf025a045c09889cc937f2bf409c8125137d2bf64ee812115f9339638486fd0a6e1c12671c0f7033133860fc8c3a8c8b191424e4cdf802e072a66ec017038d336e08b89ca99b300141a34cd780561054624463b9982182a2d4c63b0cae182a02bc6570b51015602b800100a9335615483388b6f16dc32a85f085b309ec16c4cd38b6e19542de4cd187fa0f3a667c6130b8717ac2e14ccd8a0a3032665c321030102a604880a88a3b128c256851c89f713ec16c4cc985920ce2663c3e707813316163833a922707e4489459d8bd61672661c0250689170632085c09983195c3114cbf988a0f0265ec131078132ee04a81089973052c0404cb7803e01e265ac36104b217643084cb3803e014a2ddc6410b7532c61978335055d32be0fc86b28bb318a42ec4cad8c260d6a640c02b190132ae0088086995301b4013812700ed18fe1f983608bbf18a431f452b89c20c642ef42d789c214aa146c27b051e0a3416b803d0362329e04a801a994b0b3c1094ca384f202cc161828e992f09ec64b459f80a2167c32a858a99430a7414c81748c0f181c1ab4c9f8be6182a64ec02b193701e41ad8c998b3a17ac3094c97862e0b5a64ac3130675163e325858e9927195c31d4c9186220ce216ac27301fe0b52647c27305a9198e3328662991b0ebc0b281009917063419f4c8998fa01e2643c5a10be7195c2f94c858202320e6148592990301dc63fc34518fb16742f585fa98f7180432585a28bdb17b42f786608bcf19942f341e383c610d263cc30f03be096c12145b589be16d263bc0f703290dd61ba84b498eb077c121439f874e0e7c079837c98e7137c16785b48bb7133c2ed4c71854e0a6410944ed89be0b3c2764c6f89be13b22eec13713990cf6164833c8b0f161c2ee4c6d895a109230ac65d0c2931ae13c82bf09a20a3a62ec4e318b9193e328864e82e309e415f828e82df05bc154817098d3195c2df4a9f953e048c56f4c6789a21462632c40d084916ce32885b298c7137c2648c5d053613b2630c4df099a0b142764c5f8b5e036a2d5c5ab0b5d176e23085168b63176c2d84c5d881a10d22edc65d0bb5177e27e852a8b1316242ef8294986f036c14a8c370b5d16d626384ec8b0b16142da4c5b84f20a3230cc229176d16ae33286188a3f0ffc07781490335146e32085aa851709e4145442d8a3e128428d42db84f613ec16d442784f60b5a1a0c427094610b219fc34105320cfa436c84310da153443842cd859a084a62cc14718af00e4040463586660cb415745818b0218d262ac2330076020a31ec63d0beb192c2fa4c53858e084c628c2a70675313e01c814d0101313611680828bab190c2ea421584fe032c3f9420f841e0a6c10a45d78b2a195c2eb4c4b882a00941a34c4980f215fe2cb857f0bea0d1a623c2bf067916662cc8c458c821892621c41d00620d1a620c02303ea014a61fc0eb017130f62fc85cb8c52172a03cc06d00f107c601881f11877010c029408b80de022a0d2c03103e6106c0d24c398702127430d865d0c8917f632a85fc986f19942ef4c35847211f41354c33840a019a618c047011530be117846c985b164c615c6550b3d039e07382ae985319542db4c278b72195c2d046318c6618c2440c36307011fce27181e3055d1fb63f98881088a1fb23f9c43708761fca612c43710c106de0d581b70035) (ReplayFast.packedGroup 6 0x108425a444b89ce3184226844b03da10440e44e4587ca0d7a721c1630fe930ee012860b0c1218342f985fd0b1e30ec1a34e418222199a1b0c48f06c138fe6e58e0a9c7b0c8412c4e3b875a04640804cf582620fa41d58cf49c7300ac1a24e37808234ba71ac043069d38ce11080789a17044468542938222354a06dc2b301b5038606384e881b3038414980d89c53007c7144e31828a0f2a717c2ad042538b6099812716d938ae090860e9c5301046dacdb500a1389e20d86669c4b006400980be86e70d8c1b94e23822a3752710c0c70701387e24583609c3b1a3c34484470ced35ce0078d729ad304346b481089a2f00c468b4d8f806a363c0314e1785be1b6a42fc1650c91208e0998076901f10e438747f7897a135a372c41b082a299217cc6e50e060b7437942f385ee0be4175882285cf0bcc17082e70fed1f761148e168fb3217c3ee843d0fb11fee117846e8feb01046d880528ecf204c407844310290bce3b387f505e61fea70dc21d0c322f0270cc9810242252a70bc223172938560128e1399da384601280509c1f00ac03c459f8082167c04546458d6e1124395460f985230ac32245bb8b76183a706c5950c160d720d4c1f3050206a2705c415068d3746249846e9ab30d1c61e81a88ccf00ac6ac40cd819a006a302c4ef1ba2142c3028666811b011c0464e09843a3802703c02f068938161ae802f1bb1161e2c386608f6711043d94e038bce196242fc449087e217a700c02b19120d126ffc04100a537f6090807a9bf700f405c4df9985630c2613cc270a491f5e3eb8df910b2111c4304df9888a112442d47d78fb61f7422187d69bef123c1ae4df589120d7a686c0411a1a164a6f9c643020137c60ac81989bdf368c6f6c60b0be634726f5c33701ee066a6f4c5970b2a17d4305834506b60da41f183cc9bcf011c1a74db7805636da6f2c0331af1378e09f81089bc3011c1a640ad8cba02b417483c29bbf141c1e14d11875a3442198c625078503b60768331033537761a28625077d0806075803506560cc469e8cff01260802013c027026a01da6edc0430699376664f83449baf048c6eac02b00ed374e63081c68a470c242914dd189de148a6e7c4d11945036e05380da9b9b37343ee87d908721f5a6e6cdcd088e110442b4dcd90be10ec42d4dcb8bea18341ae4dc986ba36a40454dc789f20b5a663c3ab198d181e0378165075e181c0444dc59b5230c26e1cda106b9370627f846e989b00ec6264d7b9af632ea6dfc13f079536f601c814d010d355e0108d569b77050465d4db99b72326664c8da29b73007c6dbc12f00ed36d66cf835a9b67052c6a74db19a1a162a113c227179915f62be85969b5f0cdc1374dad9a1a18226d5c15b1b4b36941ad4da98b4e184a6d3c5c70c1136963048c2b0c91368e1f9835a9b3f16443094c3b98760d3a67bcd9f19ed36760218615803e18526cdc437069d34fe00f8d9b1a7e36726d0c6010c193676021858d0bfe36726cfc04300ee164c2cb85fd0b1e36761a7843f03a1366e00f8d9986ba326403c4d97804e01e261dc43b187536566158d8a8c0f169c3034d93804a192464383469b0b134c6c24d918b22014a6c7c015017d3636018841d0695362e02380889b1316842f98c4a9b0f31841d14d858386316a6b0c10d1ac204226c1c145010136061b88d1d0c4a03d2003c0ab000e01426bfc0910c3535f6020802f1aae342468e4d7b862e043268ec02f1a3935e611880828c4f03d46b685a70c4d03a607c80e9055d35de161828e8aff15fc03e40f587d203d26bac1431a4f02540864cd38b1a165432841b38366006a30dc15d075e040230bc3fd079118560938d271aad127630b849c87030d8c1c083730c2a186a0bfccd302fd35ce00b81cc9ae317042d244fd828613f26b7c15b011135b60b180889ad7025401a837b01e602ea6b4c31705b1359e0938d5a9acb011c0ad81151ac7022461680769ac30c5c27d4d5f83ea30ea6aec04100a1356e01584151ab315fc03b4d5781aa01426aac3e70779354e1198d518076021a6a7c2310109353663e866a8c6705943194d4b9a8230c26a4c0171a75351e05c84d50175351620083ce9a8700ac10d8c49883631226a0c5a11a7f165403c4d3d817202ec26a8c5a9a77071c0e58423051d34e600b80629a6f10441a34d3588760d3a699c09706cd34c610786b2818300640e540bd8182004405e4d2f803e07d468b8d091965348e21184211a4534b628784b49a5700f40e58019017534a6217834e9a470f3c1e5850f06e9190669186409a4f33ac03b4d25845e346a691cceb196d348609a83710c71178e0b280888bc3178c2f042018402018a68fc51308d134761b8834481cf08bc0734d1b892a11b268cc41108d9160e02185830bf60d12323c0f700c504161d6810481cf00dc24a820504d63404137823f01ce191a07ac3ab077d039e07a80e69a2f106c1a34d158bfe165403b4d13807608b403f4d118122047c0804d0f8196033c00d4d0d98560222032c01500c9199633285f09a0f027400d4ced9a120d1a66accff00c5323619b8198990b11140294c81827632ea136c337092e09b2612c135004e01f222dc45b06aa0f02440c13b09f919ae1b8834a8ccb0eb42e3465d875a196e04881048caf00dc10280628cab0cac6834651803e01da325c0eb19a9)) (q (ReplayFast.packedGroup 6 0x393467e417d84522d720bdce7d068d05e6015817906b605ec0be8cde9e5b35741ad808901a60f8c0ca4c35808237fc1ae808b03da30d2795c22914e936560ac8d949e53058c6c54f279e4a09ac137830f0c6a0cf2770c42f1dc134ae1a3834508220da46954af995f22f1a785c27f1e153c9613c827d038d2e9e5d38d2115790e060628380857f09e415f4d3782f20d7266bc5f31a6d05e630586090c1a1654615858f0ca219240bc8d5c8a7f148467285390a7e1c92598c13902422cc222ec41d08b90d661f583588ccb199468e42298452335a63ec205001e31f2114c02b045210541a385f50c1a35dc5e34f238caa195a66ec03d01d6081466e865699bf010466f4f2187560ef278fca43023628c278ec1491a5518f6077814906f618f47884f1b8a061ce274ac0111d293c660a48cfc9db3107476c8c429e2f137c27085769e2b37641ae4d0b848214a423d419582b206521bcc5950be6342a1bac37906e931fe01583c9079e0da40888c7e9cdb0fa47364f13827e042a6efc3710756377a788c3ff06f60f32787c0ef07fe05241e681951cba02f2049c09307093bb6077837b1dd93c360d0801a9e1709e405f4f09886e162c2fe8e34857f0afc1574f078c1637da782c02b1c7d3c0e0158df70c16165403c821d17993c0608a8b5c9dff03bc77ec14701713bee0a3807e9df3347431283be9de3310c20e82251de10efe1d68371023e0efa77bc3410e553bd610f8ef38a0e117a778c5071db13bbe0da80bc9ddb052405d4eeb8be60d0a774c0b7051e13441e645a98b52117a773c30f067518f672d80bc8153045c06a8281015111761a3863d08b92df61918b7c9dcb13fc1e64c39966a056473f436f8c3e03821b5c36f06d630e2771c56f067d372e6e58c429dc308e423d4edf8086035470a449d9dba16321b9c363093a0dca76ec5f31a2d116e10f85070262116a693c1411a4d37ee0218dfa9db7009471f4dfb98760d72078c0f11bf53b662fc85df08bd3b5e73e8c429dab10543954ed384f209f40e64ed187e62fe2767c02f1c7d3b361fe87229d97105422f4ec986ba182c2f9802f1c153b1e22387369d8b1cdc399c4410e653b0e75f8b949d8300d4071809301753afe2478ebd86ba327e64f8d169d77081c0ff82ae9bf70a1c6fd4eb382ba3aca75cc02f068d3ade0188e3e9997170c6654eb5805e3a72759c11719953ac619383ef03013abe0a283d09d5b177c22e40f5825603d2755c095028202ea07ac37101e9171e03885c69d530c9c12c462382620fa467a862319953a9e192818095f304b40998ab0836707140d940c1802203024dfc073137e2be2752c12d02722dda2ccc223171d01f62cc807c955b3a9409c813515593a965b58133156531fe63f807c9a2334742db8d10984b309468e4ea3805636625b8caaf1a3a2dc25c3c3e507e22e1a750cb5f07d62d6a74fc04318753a767438e62928f24ec4a38d7f1311171e1d785c69cd3165c2c785930bfa39a40e84e9b875a0eac5994e9987e60fb45f04e9784fe09ec08640cb819603246fd4c2387da0fdc6114e9589f604326f4c1111bd13a4e103806286bf0fb41af4db79b6e1654305863e993332646db4e91861a13ea747c4d318b53a3625084ad0851160e0158e8a83530d1c64f8e72805b00b40d444e7804a160a179c12309cd0ae62a282b885cf0bcc1734633875e18ca67bc01f19ed32ce2478cb2904700bc4114dfd845237f230cc2210c3115ee13a857a8cd700bc3354cef862233ba723c0371c8d197608f865c8e831cfc38485450e813a2e743835c9d1319540cd4e87993e0d1a742c1431ad53a0e10b8e81882211c26a6c13f079d220609d816d0bda0c340ca4273806a03ac440410584ee09cc082457d84ee09d4015857d1ba9320e01b8c82832f05b41958196804f00ac6a680269c7f120471f4d0b9c72342c6ea4e7f828632ea708c0431c2139f664f83589b0304ac6c04c7d81d6195a619c0371865309663e8c249cf700d467e4e799cc616ec6bf4e77815e006a73acc8506b939ce1f2835a9ce311146694e6f808235b2736c3ab078139ae1108cd69cd310ec71a4d9183f236446254d7f822635fa656c23308e116b61f9802506e203540958cad0b2216b40034e6787560f0a732c1f50046394a051c5f10bf617d461585910c1a022c029824f06b9015605180549cc70fb41ad43e182c60fa41d583e09cc334dc2364d919b2217ea72fc3ab0b8d35de240835c99df061c19e45ed812a041a285c4f30a1513564df8cee816f135405b8d768653193c26b42b9857212e417184f3065217b42844e5d857e396e2688c5a844f2e2c11389ee9cb302cc0a74c83840a072a26cc4ef09b1139e1d684e7190601ea669c01f0082334c02947fb892a1fea64ac4110ccd2736162828e8baf0b142668c5a8ab70b2c2ad8c9485930b240c589cc8b4f09642eb807a89db132427643e18b4e0f826e2cdc506b9395e0a28086996701040fc8cb29ca3050462b4db1808639426d3c4390d790a2e161828a9abf18ec1e0415f9b4e0d62022c04502be022266fcdb100a1003e0078cde8c57008c6af45a78c56169c0444e5581a60f8c0cc4e53808239461ae8d9f00a532ce1ae8d9f1965393e01980829c9b0e440344e4b828a33e2724c1311995391e0ff819f038d139e0918100896b0814137444d8846) (ReplayFast.packedGroup 6 0x10a446188d3083629443e6828111d92bb6247888895c309e413f80391df926062fd859d130201e255ac27904fe00e477f4aa584fa09e401e81cc94a307d452848878542221a46ec27d04f200ec11981c6910f23746fd8886916723b410e88d8913704fc74b42a191362364150848f11663a8a44dc64319f6316446c88e71e0e17cc44d46e18dde1b841748726953f04f467c46b9887a112435c4a5183e622224c0c8d904362342474c5f31c0d232601586671bd201e2459c2a1043a236a44dcd1d1181190e46488dd1166011c3218c2b0c12398c474464384f609fc04486431135241e01088d7891e07e46d846db8db61bac1748706913702240ad88c690c312c4253827d04f208b401d8425039d21766168dd4903730ac3048d76903330ac30485a1198201bc1f98119075a18fc1e0845706ad185611786148c8705640874615840a1852152c22311b50a8615182a1052e0a9432147f587ee387a3eec6ef0dc20b7437e47db85863ba2028c01f00a233ac6cb47d9882211a23e3c14719f11a2e72289f48c87226c44b82ae8c2b00dc79245cf90321f1c220881a8b97046c593459f81ee100c646457d89ca0e8a2bdca9f024204e455244ab805617cc64a444b85b2043a1fac4450e210efe1f98c2286ef0fd460a436f825e2ba2101ca5114aa04b453f420186ee025c05d41d58fb2218442e84410fb505e62d085a3185617cc2c786091cea0d1a004c2031e560024114802b00f2164c2cb85fd0bea0d1c68b81d502f20dbc1df8d99086e379c100844b16e1080607b8657007e08021dfcc17184a2bb2100c02b00f21654305835b07c608020bcc0091e56080c114802b00f2165c2fa83470b2617f46158179077e12ac60480471ada306a255c02b00f2165c2fa83470b2617f42be8d9882f300ac03c85970bea0d1c2088593185608a407b83ff02f200dc10286571da600fc1008907181219546f88d8a840300ac03c85970bea0d1c2c985fd185608a46cc848b011210dc0ac8de7191a304a0eac02b00f2165c2fa83470b2617f4114820103aa0efc5ee844b8056165c2fa83470b2617f46cc8c99086e379c60641d5845200ac03c85970bea345c1a385950c16164c2fe8e0106d203ac0ea82051b1e2f5c6f38439086e10ec35e86bb092e3182100c02b00f2165c2fa83471a2e165430585930bfa30ac7008369045208041df8bd7172a30e21dfcb7b16e6235c6cc420187623a240a482050401080e795800904050dbe5618c251761080e1148973005601e42cb85f5068e163c2c985fd1bfe10ec6f3822917ad075e1a986c882f308a401580790b26165c2fe85f5068e345c5d58ba51b3100260bc822900563cac00481d70cce01dc2c985950bfa182c3218bdc83ab2e845d540098012085c0ea8667082203dc740841b0fb907560bc836f026602861148bcc801305e411480091e56028410181d5005601dc2c985fd0cce08a40208cd30876379c573861516e508ae22583a8840705e40048f2b0142075e11481a79c5a2ad40968ae0814308a405081a703ab340c4c541a78056028403b85950c16165c2c7866704520104642835d17b9028611480a1128204cc4c040a181420dbc0998bc68143068c1148ad3022208a4015806d048a04cc05085f5052a183419b81a186ba122c5e740a1868e0d142098041014202942cf8d5d0b1a00340eb822b0af6173a02ac20303fa0aba004c17904520efc0158a37125e299437281f51a2e34bc33385f90bf600242e5859100aa069a0bcc4ab1a6e00f410b822902f208140ea86670822320c00781c90342067c0318435016619dc21d868a8c8708a41ae857d886e379c5eb41d58afa04443fa8f011ad62ca20bccf2b013e08a40bc81d512e5145e0ad86431c75075601580770b2e163c2c985fd1856075431c4179895608a428b81790feb1fd4096813917011fd65b6812f1801145e4ab812d130105e611484ab1e02044469b8f2b042e05e428b457d825a2d7228bcbc7025a2dea0bcc041005605e457f8e7f02b21fd466f808903da034c72685a0895734dc01e82170a2e081463e8cdd1e4a10441448667084a04442558cfc83ab08a403680411aba15f40ea8bd68a2f3cac69b851704522f7228bc03d045200ac68181110a2e34ac0918139165203bc04a80bb18060da46ec8e729a5708a45f14d03845200ac33380770b2e16542c7860b06ba11146ff89728a2f085c01e8229005603bc1bd84fd1c320dec0a480ef017a3c4426883ff1a063c746958425052a12b419b85169a0707b468187f49a6f08a46cd87dc974b10dc6f38ba482f300ac69b81791ce2199a6cdc22317992e865d28b9586ba235e0238d9a91ab106c5d8420191ae23545d882010a3d1f7611487dd17410efe1148973045238dc5ca40ab9a3a17dc622851b06e2344404883bf02b239540554e81840a003c32b4c959d020d1a2ccc599178d13762358c95079d0dbe1148ad2852b01042f885fb0bea30ac2c8860d1e5907560158dff057601046f08e351b1630c426e80c503aa0c1c61b82951ada0dba61bc2bb0082171404481d3186d2946097813914a101f6015813900fa141466343179aea39fc18b84fb08d135960758f23040130e66b28c391b153a2601a8f18986f030c1838c36992b044464a4e7d812a04ec05c4e4d8be634aa67ec0eb006a018c74480eb006a))) (q (q (ReplayFast.packedGroup 6 0x18d4271849f0f36328c24c85671a260f343a8875305fe028444f45dd894a175c4d481251371175e08e85dc894b04cc2bd422784220cac20882c3044e098c077828f093e0afc0cf8c8306a6105e38984470d6509963aa84470f25089e0c5818706561044108842705861e6c27182bf03d2067c0f5826b03821db400d810b013b0a3c252809c84230b0c62d84a3093e0a2c0598e5d0bae3a3c2138279044e0afc31a8313082e084421a82650bd620c43d5887510ee21e4175852f179d17ae3be872c84cb0bfc5e782650876369a132c735088e1fbc29787f084230b0c62d84a30bae3a3c1328211086a01842f5885b10ae10f442c45eb8bd61c3a20bc2c30bae3a3c20b826504be08440308766882f0a2c05980af0622041c1618c5b094602d472e85d71d1e10d4195879b04c601fc2e78605082e11c45e647538ee610e43b84417882e1fa44f28b03022a19e2113c2c3051602cc05780b51cba175c7478427016e0a9c0ee876d0f36098c03f8753044e1dac2e74227844e0bfc3b747538ea61e6a3b5c79b04c61dac302c77f0872111c302477f903a1dcc17787fe8ed703bc131833d0ade12641e68bcd082e1fa45cf89e5025e1daa3a9c0ef09320cf217fc7a905da0bfc3a984470efd1ea63d482eb0eca111c3dc47a9907210ec3e8476f8ede0bfc17588368efb110435b476f8f621df4176876e8edb07943b647a181de0cf23cdc7e50fda21ec3f388748edb07ac0f0445d82620894283845c884f0c343b68bab084d1dd628387ea8c0b1d7c3e482ff0fdd0c263ba870f08821e4c40f886710a2215440a886507720c2425f86048eeb1af43e587d50eaa1f7c3f087c50fa60c241db84b90c0b0bfc302476d8eda328a3a8c7511126229c098889e8ea31d4447c812d119d1d4609781391195109e3ba830d1976109a3a5c30d05b11d263a4874b0f360f7c3d4474b87b60f643d047498e961d241eb87508eeb0b0c186828f0edb128416c476b8eda1dd41da876a98030b0c14780fb09a6320a5d5c30d030e05ca5d2c1b31d1d078605a8e7683bb07840ee4ba18076020244dc35d1b42378222bc9771a2d0196034806519e6226a1dec3ab07ca0dc468e85f10bee17d472f8c450c1a0ef422b8e44970f04ac31348f18a02331a0bfc8f102fd2dc60b18cde96db00ac6a08d6c965339a43334aed887e0d72570c043187639ca552c43b00a529460a28231092a32ac6b0846e9033056c40c808892ef17c42fa8c2b0bfa1834439cd8b1bc20f641ad47eb845227ba160c1b5058107760ee801a8aff00ac09c857e8157047c05541f383e62e640fc896083e707cc0fa89768fd3105c5a1445d988611742fb8355197d1176018845c8fcf10fc3f447e58fca21cc3f384390fd521ce223844110e51f96224843d08861f92379c4490de527ae20681e2938f01040128d908a2f145c6d149819b1636a41ad48f3803e34546f348f1800238fa476c047118d23ae0e7837b02920ffc7608201070a361a473c0431b69237603b888d00d5127624e8dfe91a7380c64742c18582396a157c27905820aba463ce631b5235b2461c0d51ab905fe6b68da906bd049e097812715bd05760ae817e9123386c44844b3843612ca45ac37b1e1d06160c28c9086030fcc5c342b986020ae2159c2cb0565218604a8d7a898b31544304285898a0a12459c1491e21001e0108006915b32141a348a5812a050444ec1590211226e03480651a7a06d405c417f9afe0fb408980d502fd224630c8bcc911b164c2cb85fd0bea379c21b83468a2f182c28b860891170a545e74889887e38d2443c1471a25220e119846c90e30c9c5e7484b891a3aa2421c5010a0e2f3a055c02f0155019600880648f9b31ec6f0431b861e0c6c0cc46df84b60b1c77346b1882a106c4f546ab82860f2a31fc5131a8915462898cd08a97147c0a481cf1cba3c4229dc1371bbd145e2dc8c2b0a2d116e1f984890c7e182c6608c9308b5103e0f2840f086910a60ad8d8a856715ac63742858566029c142437d86fa10a441f853d10e112ce1118bb6885314ec2a8884a86fb15342a5853510850b9e50289b3023e271a152c52f0e0d0a8e29f87288543010c61d8df6852b144c6e84197828a0ffc65c83cf032e3a52128c6bb0d620944355427d9b8638d20e7c14901de073a13dc5b90201082e01a8c3e839f0dec05e41a191d6082c0d081cf04fa0a9413d427d839e00ac03c85970bea345c13dcd2511a10686475820b039e104472088eb041612c425381a1045e10a20d0c64311d6082c13d83370822073c0158643068e199c2fa860d0342048409c88c71136239a13dc64311d6082c20881cf005609ec13c827d0c2a0d1c33382e711160a5445a427d8962129c21441cf839e225c32184a70966353c0a38db306fa234413c88db1182239c1b882810dbd073e62a82790c2a220c012822f111a073c456848b1ca60d740f6860b19ae07220e7c64318aa08bc446861511060104012827902f2022c11c849504fa0cdc13481ed00a616342f983470822347c0e788a5007a3474448420b910e123c47582a1110e082c23e8889004a0a8c46e889d091623cc3e688dd113a2a944618d211a3e23c2151c2a3052e084a3e6c411068e17ec2ce88b300f1082e57680250c86082c0778ae1091e234c44e89811a2d082e14b82a3041612c42538279091e) (ReplayFast.packedGroup 6 0x20c04e804d0142016c1a940a185862e92026c2c309a60a3c6c28013009a020c02a810701f603046328dd1021d013607d808300aa041c1618e5b18d6004c0f081f304c61f5c02680b501420972131c0f3059907ce0de8c5d009907860098c6b0ace043e077833e820f062c72c4055802602dc02a81070316373c30b833e820f0154083818f03e5041e02a8013016e0cfc0f081070ac6043a0f0c567081a0f32083c05501f6004c19f81e11b7a098c05b83fd079a0b04083426380aa0f8c0f9cc4f0fb5079e15e87f6820f1e9c3d284490eb5015602a8dcf0586396c6a9842d0ace158c07d82c31cb6373c01d807f1b0a1a3c34684430d1101560098055067e062c07781e080ab098c05b808304f2079c1558cb1016603ec188810700260abc16681f3073a0e6c1c7874900aa2f820f9c09f016e07cc208826507320e34176874905121e643a787b90f3e130c19542898976111c3ab87470eca0cac3ac41f3816a027c0f982891aa60ed40608c6504c903060608792876b0b0c05b8399071a1d241da8d85010d0ed63d7874d0f2e1ec4176879d09720cae1da8e2083e702dc1618e8f0f2e1ec43ae826503e60e6419542af81e6098e041827903ce0aac65880b303c32e8414540b381660542041c0fb03ce0c440838013016e0c7c06982630316373c65180b3055e0cfc25184cd09a60a2c01b84990ae20f240f0808309ea2f245e5847d178e0f9472286130b86060c5a944f58792105c1c68c5503d213d42908aef182a3b3c61045218a0e2e1460d8def15e513d6397873d088e1afa26bc3e907ca2d8a24cc01304c60abc059818b0516328c2698037099a0cfc2b7839907fa07843eb8083836a020a20bc4351b9910360c78ee284cb09943c6432b876a0bb63d387a3088e1d6a131c42703ce0c4408540fb83ce0c44213811102160b0c00980fb031e0cfc2b78569067a098c1768d8508d20ff4195426381f6063c19e826305db04446a8828b016a01fa131c01304c60b0c6c2801301f6063c19f856f0ada06d41cc87d684c7115411a40fb8222079c188842705da03ec2f68263067b0cf4206811702422752206c9c3025a2bda19ec9ef162604545a9432b86562f34098812515fd0cae5e68b81022e2ce2131c0fb0222315a07dc2ed03ce0c44213828b058603ec01b81110fb6042c040826285db04440f38311084e03bc08581110fb60a2c5d0826283d307a417686a707ae1a6a184cbcf17960fac5e342ed87b20f6c38f41e78586004c0f342bf80260b0c18781e78672105c15f40af861e079c15f409d858602bc04e42af85860aba173c119147d098e2ee82630af604d42e542638bba0b9a113c56b18c1084657d8bc681c30f7c07041e98e521c741ef869c821f15b41e6410d89be13842b840558f121e541da878a8027109c05b82c304f2084400984df099a31841ce839b051e328c19683370c6a15ac2b183cd015e0154689810f021a1352087c7910eaa10fc3b6878e80eb1e543bd82ed0ed1013602680750ebe10f43b0407588921eca026c7630f6e10fc3da40138026134c02682c3051e03cc1a9404d809a084400984d319460b0c147842703d212641318075044e02dc13c810f0a420cf419587a10a5a159c184432b8182344c155831106560cb42f684d5079a348c63685da867b004c206833d054e10d219ec0130586134c147833d0931043e00984d305860a3c0878498867b03bc24b833c894b07ac21a410f8e2e0c4c2af87a081831d54220878e809b004c26982c3051e12640c7856f067a0a9c06080f30099030616184d3051e02bc0d982108027109c10881e90932098c03a8227002602dc13c80c1016a02cc0e58d13033e041c398810f0732103c6e6410f8e421bc429b84f5021e1d743bc8797057a12f426b864d0cc6148a087c263021e2f3c17586cc821f0cdc31a8567079a1d42083c4e106260afa060c49904c6084411380c1001e109c03a8013058631ac2f5810f1b9a30cc07d818f03160cdc68981070fb61a2442984a508e61812252cbcf094a175c4de46058a6e150c43f45eb85860a3c24f827919de061c31a819f1801043e1a982c3051e127c24c82630422089c0608013084e00dc641819f057e0cac1cc840f0106043c08385eb0fb613543d5449983d20844113826b0026070c322807484bb02bc786843483d301d4113825d03d21264224873289331ae435d41e9861e138c0f482be829f10fc39a4075884e1bd424c814f0da20b0c009872d09a60a3c07984990d1e0b0c108801309321cb4269828f015e344c06982eb13de25a403a8ba5007e384a0a7c227002608440d881c3045e098c3d787d70f3621ec0a78013084e20d4635887d05de2f342408bc68933004c65184d30e590abe0c580b301f5089e1088205037a004c0fec3530e19004e10882c3002607f4113832b055e105e24f82ff81de0a3a113c013042206b40fe81bb040a0b0c07d80af19cd07860598156829f07843b680a180b60132009c22700260844117822d00120bfc20a89df142a26944768a0c8027089c10880a1002600f460040a1882e0e6410884110396067c0608417044e109c0508cef067a0aac1898f27093202cc041810f821e053a24cc4110182344c083838d092a12640048415179a273c08b89de89331d2400482ff882a2872050c2270822084421380b704f2)) (q (ReplayFast.packedGroup 6 0xac614d8c50830f0ac40c343db873a018a1e6c0e90cad0f260b18d62878b011c5b643c382b609e2051c02501460d1c244843b04f90ee666988f30876199a1dac02b068a380478a85f1049637e21c4c02b00da23721c1c3711c0902b608e802f01590dbe2678424838307d424e407f806a050403f41b18362070400d42d58bea18341ad4297813635a213fc0ef06f6052416a41bf804a06a204dc27f013611320bdc29b051e391a095c48b1785009e1c18026824f31740ea408d8256049c0968131025226e2013c17b006e023401e803b003a10440df83470bea1834739893f004e24620dfc17b037e02320e2c4e3076906fe01e801d08220d1c2f885fb0bea17f42c8860d1ce604d40df802715c906fe01d8a0a826b0a241ae408d82f602341b7803d006e00ec00e801108c210440df842f068e17c42fd8c2b0bfa16740e28e3514122b8c54186510c92044444e8134837f11ec11c8e8b068e17c42fd8c2b0bfa16440df81c59256260c4bb898c837f0a242e28a8282f702341b78037003a1184208817b037e11ec11c8a89130e0d1c64385c4837f05ec0468037003a10442178987068e17c42fe8e35180905ee0bd803d159905ee01d817b0822009c509417b82f610441d5836909fe2f1c09b83310cd505ee0e281bf08ce11841b887d3109e05ec21f884d18c6158c5e3880d104e0bc441d417b8fa6213c2248850811b11841c181bf011a028635983c30e210236050850f0a260dbc01e80370076007421084610822137c2da82970536348c1ba84350a26044423d8239011a199c4f9408d868e17ec2c885f11856199c745848b011a283a050c50f0a2600441e280a109be16d41c4829706ce1132050c461037e0e0c1e383e300760074008841101420ffc1dc821102f61acc1e1c4490e250ee61e38d60876b137c0ea439b979e08745e1408d923a26f450f89a7011a230c0b289e11b7e27421c7c1f91c85093e36786a9049e1b021c6c323100d0dbe1b78383806e0d4a1b7c1bf084211841b7855708ee07521b7cdc7054e0a6421a85b503a904ae5568127135604dc4ee412786de049c0958a0486df2ab44ec430381860c0c2c4433b861a0cea1b1c56303750d2e2018c6080cb00d4032432b858e097c19d42b389920aca194ce0d00f504ae095813113650c76014822300f10c2e207801a85ff0c8409685a685df21a443585451079046e099811b162504d609a811b162d086e10d8d9885db125423742d7853a0a640b942d59e16080469683d0859b17dc62285f90bbe04dc28383c305870d5422c42c1875614046aa42bf89a20a3a056c091075a0dc468e85f10bee30a428d8c4501590af60448da91b450abe2fa860d0bf616442f88c2b18690a466608dc107810a2e0008dac85130094142c0431112014a141c1431cfe21840b940a380820094051427b82b209e640d8d8a84cb07e4729426390be05941d7809104bb09ec2d042278c1e1882109c21d16a508360128ced1bfd082e6498ef283e7104468f41e78a0e3b62059c00f039202cc32b41e187e2387a0eec31d1b8d06ee1658c6e831f12f41b18628830f130417a828281b70a142d880da81bf031406f40e187be0c2c07084d90c3e19a2068c4cd1399033606880cc814f03141b180a7070616ac06e40fb830e03ea0c5c4430e25061e4708229112e12c4253845511b2190c262842b156a09e446888db1182107414086e2821f007c03c8ceb03a1041e13c827f041503fe20a86b681f7068447040c18dce0b7437b40838b36020c2ef83691dca117a05bc3070186162205ac7250e4e14bc39440a18f261d542248790813b2d9c26b8b64810700ac644834a80eb0c4c16b405f8066021a02cc36f156101565e18993183a287c6598a94809b1c4c407870c8027004c161804d054e0ce402a80ef051606ec02c809d03b901662138013058601341538339030e062c08540558586004c02682a7067201540778c6a80ab0b0c009804d054e0ce402c842700be01d437b84270dea015421386af0586004c02682a70672063c21386ef084e004c161804d054e0cec19c8177030e0eec34b852d03ce194c31883f907b60b0c009804d054e0cec21386f90abe1bca03ac05f0586004c02682a70672015419d852d030e020c1dd84bf05de13cc03a865f0cb2193c2f380b50142004c161804d054e0ce40c386a2816b0c1416a40a183ce1fdc1488c8f01fe1a52041c6bf00260b0c02682a7067203bc161828f09a61cbc223873c80bf02dc38d82c30026013415383390316063c05b83cd0e3201541618013009a0a9c19d852d0672062c0c38427016e0ee402f87bf105e0c1407f82ef09e6323c59385e90bda198414784b700e9017e02a83b90586004c02682a7067614b419c8187084e02dc25c805f057a111c220808300ea0ca432f4083816e0b0c415882d09a61db4147407585de142a02fc7bb0f9e0c1407f82ef09e6234c28540558586004c02682a70672015402cc4cd05fd015602a82c30026013415383390316387202ac2c300260134153833909a60bfa026c013084e0b0c15f80fb01060154083804d099a3184113828f0ac60e74079821300b2361402f405984261e3433b84450d190136041809d00260164026405f8eaa01d43bb8769048e2eda02cc2c3041a0b3402f805900b706b400d404d8106015408380fb1c3a) (q (ReplayFast.packedGroup 6 0x7f446a870c8147028c6fd82a109022fea051c92b0146263a1a5c60506a60d2c443834103fa1c3420d89631d3e39cc5da434b8c0a0d2c4918dfb0542120453d434b8c0a0d2c6fd8e9f054212047398bfc8697259c0a383531bee123c305889b0be60dfc4b9841506860da407780bd07420d2c1d24605807218146bc861592de0a845de460598b205f46d1860b0be6345c74f8c5512b117b66c58159162237bc6dd8ac6815f005c02480af038d17ae2f58489177917ae1ae8609185610a46c588a5162d028e5de80a312dd17a61f9892f130237bc0ac84b11b7625022f3cd531452050451d4587804a3a72161c5070586161a1e0ccc11aa604441d683c109fe32b22ebc1590bad17764e28e7f1361175e4e08e7f135916c61f68df5199e3aca1c0c1291d6102a602388c71769015e1d885b107da0e041ae847d07ee0f8c02185d700ae16346ab81f115b5015e01880570be6330c1a38369082238c468f8bcb15ea02a459e45d78bae28da2edcda90851175e01880431aae03542c688e700ae17cc1f18cc306d238c45e680a91491172e0188e8a8afb15f45e18325176d171602783fd06b6239c305860901a617cc2fe8cc31bb60da41bf8353074116c6011804309720d6c30683810b1e2a9474e44c5808e20646f78b01098a2ada2d5c41d083d169e121847a8b130fcc6f789810a2e05642c441fd882a0d040fe4589958636ec58645878a0e32f2051c0250912028a20fcda300623a1a1c0c0250086182c304860d0be617f42c78cc3068e376c7088d57083e0e022bec32110e10b9e17383c1075a39b452342e782620b9a06ec5af01b915c6069842489e7258455f80d51c2105f60be8b5489bb123c751417d82fa3c142c344c9855a004c72344ab86022e0a0d3c1a7042e3a8c464847d0fb1069e255860b06ba0d6c23e83e309b905f60be8587034e002411784c9052a3494208858309162d7a264c495045e132427982030ae204e45ac4571808e2dac5e583e512ee12e421b842689e70e2452644c980561612220c5ff0be6109a0d3cb510056123c264417d834e05f422089d50b4e172c5a18aa9026616220d3c17d088215c401584f30afa069c1c48a588afb17145568e2689e72d045a68aa9042636646908c9d08fa15f42798b488ae3275c75f89d282fb16ac2b8817d0b0e16c42e5c0090b8b345c2fd859d08360c747078583042e122c44545b1929a2d0c525838902423a1457b45ab8b0e169e2d3841b1a2e199c2fd82030b5316744bb831d1795169e5a18b49027216261c48a4a8b0f11044ea45859a323a2a2becb4109222d3a2b8c4410ae1135626a8cda8ae327545a88d43167d148619883428167081405944799d763352220c44103e6313c0be847912a62abc6f2802f1c7e2dca23ccc4d129e379423c8a4c83e72d5422081f3149a11542c28b5083e711042908cf90222392c57b857103e616145b44579984e178a0f9cc5516a22cfc2be803108fa12440f94571949e161c52c444196aa14845268441006635e4727822d08f311e42bc4563847211f46e4455f8912158a220cb510abe11045ac455f98aa157c5b08ebf1689157e5a88b590a4229342b8855e8b0f315475f8a4a8b0b1614247835d0c1230ac6c58b5d02b239fc7648aaa8b0b2bdc247804706ba182461585e316b515f61ae86090c1e2d6a0f9cb5b16be25dc0f9457b8646200a220cb53091e11041ae860b19262d742838eca8af32d746218b3e8ae315c45aa8b591bee182c30485f31856362c0ac8d1d1b762aaa2b8ca5514ae39cc30585f31a3a28940a08d53149600c41a2856f86d215b607984248ad7183c3044563882a16a46fb455f95ee2d6c2a2c1650975148e1d583e5078114860be894e88f325dc5ad42698a1e10441a3820d0be207b426b847900ea09a2285c3d91bb505f60be82d716a9138e01181c089b3010c304860d09ae163c23c84f900a607b4134855900e90a16304860d0bfa163c14244d7808630ac2fe808b1dc238d20bec4e3004a135c0be84d88a1310dc71a44d99c7e277a26bc4d716aa13640128d2508220d1c27ac5f10bf617d42fe85910c1a04d2279c3e3029913665aa84e31bf6274c69f848b042e2d3c14a84d889c7135c2718025189a38fc5a644e389ae2d5411884e31d3e0d6c14a8ea089c7135c5aa8c4d09b32d2474f8e731695135e5a882a116a913465e183fd0299133e2458dfa899b0c8c12c44c98426366216bcd171a1218aa146cd9f1ce5038e071801284eb09d413b8578829b144c26e821718fd048e0b281231ac503260a68dbd0173025401c8d27021221840b982d70192033c6a3828d0171131e29985390e7913160a08cf883e707cc1a341eb843a2e2a0f2c1e503d6006a260c2b70606317a25bc4b706b912fe763872a824f049c3eb44bd95da379a0c3c2f5030d0f2609783c889770f944c044b986b612de6d0834e81bf161406f428b86ba0a2c78a44b19296263c4ab8517125d028e0518db0894f2e9c4f341878982061c2c38508893b31a45e344998056352a22fc04704422db222cc4df0af9110610f8b5c88570a7c155833887b7255c4c789911b02250214ec29d1c5d019e1ed8066820f058c6c9406d820e3592035c06d00d5109e0158346884b00e47554363898e0d8a054c023015100b610c802c81cf1854073440d82ca2bda06dc0c301b5) (ReplayFast.packedGroup 6 0x3afc58541d983b20abc061817d14e60fb41008d7e855f0764144c0031451076606181d902f9099e08e80e08187001467d82670542030a13bcebf0542258a133c00519f60d4c0a582451aa6083c65780050296354c67d807e84af3afc49042018b760d82038c071177a241c4b7415187e605f2081c56b1ce500160818c4d000a05420fec2671bf50016002817d000637bc51480030a2e2a6a081c00502fa000c08181fd040228cc0178e3f04ae379454842578006095c51942678086355c06a858b1c2a17f4284425794c224ac20d8ede8403040c0a8c0050006054467c861483fb040c002817d008e231c0fe8b37000610a40ad85a10b4609e42f9858f0166345c6f284f283fb01b45cc8b0903b3176c6fb4103800a05f40018da31bde182c74f85f31a2e24d4019815101010016081800502e33b3c0384103800a3b3c081814180062a6a081c0051db60014080803b0006040c1168937145208140238647002e003c0e384d302e209bc2b18266820700140018103145628b4283821f0abd040e2a2800315a1040676780031d6e2ada002c10117c631540024101800a000c62a8103020229244bb8b3a8207040c003c00315a50016003800505ae2e42038c003159d001e002800700e2047e27a8d1c80e3000c0388ac309c628da038c003046201c416b8a2680e3009415783470822346a003c005000e00940388d1d06e217c42fd8f15018b17f42c8828880e3000c1508a9c800f00940218071028234741b88091023e344433285f10bee17ec2738c290bfa09d428d8591081619741a7834d000e13dc18284db03b2031406b85e508a507ce1508adc8283000c15080ab85ae2ae2002c005015625bc6f280b3152103860238578815700140708d1d0bea18341ad8e7307e202ac4a48de5167502ae05680ab066e2f3a070c005000603844998de5154d038600180e11bca28dc2a28af2800b001400181f316422a740a08b2283e72ef40f981f7815a2eda0f9c00315b62ae40f7cc9f1ce5058675f8ab682bf3afc51c40e1800624da002c003000a03845478a35148e02b45e540e1800603845228a23028337b473940e18006038475f8a6081c30f9477c8ebf144d00160028b19000a0382081c0ad179903860018bcb01c23afc56040e1815a2f82002c00512ee000c0704101954e347459c40e1962e347454d400592ee011c001854502ca178c30383af0b42168c2dc86011bce378426d840701c233e408885250206001413b809109ee0d141a384c306e5038649e8091020204744bf40938402024a001cc4f000503766b683ed185618241b040c3924625cc4a1804709120d743048c2b0bc625c205cc047118e2e6a03fcebf12b1011645a8ca10c79000e0018a7100fe000c0228c4d068202cc24084151b961cac5c58497085a2ecc281872e81672ec468b89771841011603f8003008a05f42f58be2808b0114001807f0166051c075805f00ca085c07083690722064c0cd8159063e09e40b08bfa81672e44036cd1712ee01b203fc00314e201143e3817d1bca000c02388c700da2ebc6a9814117f237dc3048c2b08522c5a036cebf17f1000e02280030172030c0368887045a344c0be807f07e6368c059860b082233046498a7509020372036c6e500da05f41f98da3083e182c5c58a651982324c24082c280db051c03684811b96296a036c0f314ca22fc2e5806d0916066c2018a96818702e4022800302be05f41f98da30c16330464980c30902105406ec2c314d5030e02280030172057c0be8da30c26170c1f98a7b018605045248bcd1d662a4a061c0b9008a000c53d88bd1176057c0be804f091e368c30985c30c2217641f98039013e021c5e6821702620c847248e3d04ae060c06181ef03ee02dc06e415f828e03ac02f821702be038403283690722066c18f8a6902c337dc247860b0c22182478a85f30bb217f400083431a6a09620afc15f0682299452e86e51aee157c344860b07763baa0afcebf006238fc53d40b9808a000c05c87c702fa368c3058cc1192617cc68b8c4d07e616245c58481020b105416140b9808e000c02287c702fa368c28b88c70c1230ac0be85ed02fa02e40a08b1b08b62c4a05cc039010e02e458c40e181d63bbc73d4003808a1f1c6f281f31b46182c2f98d1701c207f46a981411982058415e8da30c1616e46a98111020a08cc30985c30c1217f42f98cc107e60b9c27f8dd1195a15f4208818303020d1c1a180c30002000c1d984b7069a057c26d843109e20daa15ecd530222368c30585f30b720fcc04f85e70782186c2088cd8820b041445841fd9bca1f1c0f98da30c1617cc68b80e114b505861f98de5091e122c5e181611aa608cc0a08dd109fe0b9a0b0cde5171103860238517118e03846a981411631038602388c71725011602280e11db625ba070c04503fa05f4302898f1d3e398c61040a38b163212022c0a3048a07f40be860507e6368c30586091d3e17cc2fe80e10902105471f8343000212e41a684331246368c3048c2b057a3724463804502c213a411e85d50c3903860be8da31d3e25ca051c1fd02fa18141a980a307e6368c385860b0c123a7c6608c930be617f41a58481082a38fc38882c30686000424d8565069a249c296855d0e2a0af40708716869705f40518da31d3e17a20fec60506a60d2c05188870682))))) (q (q (q (ReplayFast.packedGroup 6 0xac26e8ea31c1e223452e40c381ae002406e848b0186085c68d84110b05037601480d70012069c2898965179e299c1c4812102662c3c7428ac481af00a45c4806d0166030c01481ea8187122c75140b381663a8c10b8295073502ce23e848f09a101b60148f051d862e72014c029008634ba014c0291a2e16a42fd4029816600a40be8d170bea183474c835a805300a4059892301ee01b475e848b1a2e106c2fa86670c1a04441ad8e7307c60592036cd170bf6167418e8a7e805302cc061802914ee345c2fa806c805300a4247821a816702ac11180b30052345c20d85f51d16183423e848b06b60f8c004814d179d030e259802900f222346cc40b3896602ae0148c48815309746c5408b985617f42858d8a80ff02441334071985630da02bc2f50db900860018977143d007604880e0800f000c4bb8a1c800b39cc1f28609193630ac125808a8007001400e8003007608b472b80068007000c002801d00e2001c02b8a5114e9000e038802102fa001c00e800519f20d4c02b800314a22f341a080a90062070420d894102521e32038c005028a001a02bc00319f212047678edb1b9624d2010c01d000a065c003401d800a001c7258021003a00140038145000601c422a8d5314ba29e44928a2b0aa2015c5e18a4f07d60ffc1ad83cb0226182a038c01d004229ec0018ecf145500860028007028a2e8400280071c9600741508256803b00845df8005003a33ec061401d804200140038145003a354c001807102fa057c5db835302521a02038c01d000e001401081451aa6011c31f8bc30916083c1a9835d0c1230ac2fe80890116379c0ac8239085e04240858cab0a5611ec2328463079e0f441c98dcc804300140038145003a354c023802119f605f406e8070804300740038005028a354c01040719d7e2e4a010c2a100fd00760108bc1000a007467d817d0042011c06e8be680430014023801d19f605f446380031d9e2b4200ec005000e05145d0801d04ee02cc271897a803b0014003814504f2056408480111b05003626d806f0042357413a800d01ae10240ce4005803a313403880fd015600740028a910466393a002c071000a2a7c0be8047015604144638bf8820b011c06e8be080e303f400280ab003a000c038810102fa315457881fd131d040609e8d1281fb02ac0b8407180e202ae055801d0006001407e810102fa368c6f78609185604142f38a36820b000c7948ad08203001454f81008157047c0be8d770c1633046498def020a02aa08fc101000a04f402f8217000635dc24084151d9e182c1058ac8820300746268101023e007462a834a8203047c00e8003000a04f46a981411a3a040427a897a828307cc4a0410589020fcc082411f80063b3c76d89368203241c4b940ab80062b2200ec0ab003a29c2055c14102c202ac00e8007000604f46a783410dca0404344811f146d05960cd83371529050600e8003028217d430680b99ce6298a055c01d000e02e40558a9f02c305f464f8da2815702e475f80ab124902e6003800301722a7c0be8da30c1617cc68e81611571050668e8a26817329741508920816709dc5ce40ab8c56008c2c788d700db18347398a78803b0074055817d028202cc0238003017201b46f288c715de07f44c640b9803a05f40a080b9175d05066d1860b0be6345c6d1860b0be6011c46380031a3a2b02061c8ed02f902e60018abf01562ec400e817d008e3ca406e85a31732163c6f28d5712c102ae00e817d0006120476d80ab1b963b3c55f40ab8b563b3c00184c512690076003813d0156353c0808003017202cc1a080c31a2e106c2fa86890c1a007408fc1371799030e0038a9f12c502e61a0804f06a61c3405c8bb1023e2b0a05cc0471cca3c2462040ab8172013c00182a1015600840e08b9915c22e6a05cc007153e01fc4ad845712f100765788e7315e5001e0038c4d0185001e00e80070902000c7678dcb1531007600e80071475007600e817d0172001c001814103fa2a9a0a0c01d02fa030c05c8007000a000c118849505da0a5454d802101aa13645b887f51679007606180b9000e00140a58cb91b66344c00e81c11619030e0618007162102e605c81411bca001c58d4141800e250a05cc0050186001c05c80c3000e05f451e88ed164502e667d814b128a353c4a540078172001c0018ecf145102e605c83c3000d044e1b488e8817302e47678006817300140be814b19f6001c0618003051235dc13c860d02ca163c49f862b1582344c56d4007828202e40038091022629d40708be6800f001c05cc201017205040ec82311bca346c20881fd1d6a24b2100c0b90282000c10082311bca346c48f8a350822161a100c0b9046205040028003085230ac30487f5052a2b5205cc1410186000c05c8add14f6076601781d88173315405c41d9885216842d18c2b0be618043048b95068d02e60a080c30006057c0618141005e02e452e8a7908363a7205cc42901723b742d0415f957200c420d8e9d15b502ae0558938828300140be814b19f60d4c0a0820103b2057a100c0c3176e05040028cfb06a6052c0ecc11d0d0105060618005000605020afcdb3179905065638db315a5030e0af8ecf02be12241ae86091856030c0be8141000610a451685b11469057e0ec815f18aa2c6a0afc1d9018605f40af804701ba) (ReplayFast.packedGroup 6 0x484245817d1e2a0da4051406b8006069c28984ff008e123c6fb84dd1b8a160c25b860b0c220e6c12484390c0615541f18378803b003453a8003034e144c015801d176e2f0c245806b1e2a04b4099812106d205f4051cac7005309cc588401d8006137410e8a6a801b003400e806f00060e240148bfa80df3c0c001401d803a01bc5de408b92ee109a037c003071200a609c8bb6803b000c1c4802b008e0ed42478df709ba37142c184b70c22085c10e82490872180c2c2849317920edc1dd855507350036006817d003a123c534401d800600ac1ae8f150c160da42ca8a711bae3484514827314750036006848f0006326453b400d80060d743058595195217cc0bb80211c7232646ea8369159e044401b80f3017602544df40038006035a003c1431cfe02544308173019e032c0d881b31ac211c2001c047023e0414003801d008600840be81a30006035c05980a30c12183461585fd0b1e30c46c585e31bce076c0ac816702d2270c73f800d1bc5001e0018999003a010c0038029048a000c03780b3198202e41ab89f511322254062844f08a20f94739808b0c22182424282c10a02180c61585fd1b9209f46c58de103b605a41ef823d0aa6063c2e940c58052125c00e80b3008600840be81a3000627d473986090c1a30ac2fe84d70b1e30c46c585e31bce149c29481db02b2059c0b489c308963204006c08f001a26ba00ec003004205f4014801d01ba001c12280fb07fe037c01b82050c8e00547768171018a0584242835d0c1230ac6c5815919c622a432a41719d9e265206fc00301ba246205cc0b906b6182461585fd1b160f746f040dd803a001c014824502fa00840d183ff02e2011c06e8037040a03dc323804902f2058424283eb06b2372435a86710c12074c15d85fd03f6378406f85cc82f3125c2cf80fd1a0204fc0ba40b987aa0f4c05c417182fa007400380290042000c06e8037040a191c76780151dda265200ec01d020905860be8029004200dc10280f700c6001c12280fb000622bc32a827902b2338a062c007005205f4001891904f6167a00ec007005200840be8003133201bc0598cc10146182400e808b13ea243c16088f1077a08141b481111cf626ba051cd77000d022e00189fa803b00a40be80031856362c0ac859f121d001e0148003018a00746fd847d02e205e450e801d004a03140148dfb08fa05c40bc8007068e000c0b080251bf6011c2e2808b014505e60128021045e0a5469282690ff505c600e800302e2286c74f8e73143905c60108029045e00740128dfb08fa13d4730401d800605c400e8a1c82c3122c510401d804200a40018171123608140be803711560584062824501f60ffc07b8647002a1954776819b1376044409f801d139d05c6014817d0042000c0b889191152039a0b8c021005205846928411018a05f4001897706860d1c1b4802f0ff63494013842108460ffc0b880e701ee11620b8c88504fe242a0b0c00302c2286c50e80c502fa000c4bb84bb0a8a34740ac89cf190226ea0b0c02902fa0084001816502c224620b2c22f092a039c102849f095236bc28c846e82c303144bb817d0006245c25d85451a3a05644868c8112150316014817d0042000c062822f111e039c4848dfb02c20a5424589a682c3000c010817d0052031444780e71212268474f8e73134500a6001816113fe05840b2802901ae1204001804706ba18246158d8b0bc6056476485dc82cb05840018a0102e22f0c2458161000628040b28dfb122105c6001816101ae00a40be8513029a27fc459841112ee3ae44d8416580060584010817d005203dc1ff80d7008e0d7444d860906fe30ac08989b11c0a0da44ff8dbf0bc627120b0c2a101ba37dc304817d00520ffc06b8047000630ac0828d8b0bc605644e1815f827e3c4c1e78e9118ed05362498d1e82830db408e865b05a61782089c3ff1166073c1bd85130a2a0a1c63783a2820b000c4fb40c387ca3c82014c0c30006035c4fa848f06ba18240be8003070626bc6158d8b02b2011c4fb85e31902270a010c0210052000c4f1402185ae008206ec003121d00860148003121e05340a0811302be041401483f107e605f468b85f101ba00820afc02900063afc4ff414d8052000c4d1814183de0412089c2d51a2d0416089817d020a011c014811f8006231c4fb41139d7a0414247848b02ee345c2f885f512ee30ac2fe860d1b1630c46f3835b060e10cc1fc862d0ba208f2082c02901af000c4cc40c5800627e2061c00313d902e63e68d8a816716842ff860b10e500a605c8cf7003e00a4061828506b601b61db8e390be203142fd4029820a00a403680c3091602e400f828506b60f8c0598cf7022234fc10b804301ae04b40be80ef02262ecc5308179066e06546c5411386f61aac0224105805201b4061847d091602e400f828506b60f8c67b8d3f042e041409980d6820b2afc0a68ac481af222c5cf40b380da02e400f88d700522e6426780b280db002403640c39bf602e601480d70172085c0158009092a030c64c817d14b60e242c281110272122c4ae80fd179d030e06b80290012125401580b9042e030c5308961008e0e242c2811109162ecc5d788c702fa03f62018dea8173030c014802b1d46383c2ca888d0c1602e453040dd9b2a167a06bc02901ae07ac5c440d78052)) (q (ReplayFast.packedGroup 6 0xb2040c0030102362c2d285c116ae2b341c08bde8103000c0b18b568017042c0018bdb0006010c023810f014a362c2d285c10016085c14a8bc704322c1c5a38bad022e3ac2005c0030086011c08780a51b1616842e485b9022a00cc0528003171e02040888003162a362c2d085c901c2002c0d2411593ce272c10889db034a002c30d410f99f6279c50989cb0bc6106c2d085c9178e011401689b68217000c5ed80470006042c2f185a30b1e2e3c00181f112d9042e0018b14818f04440a589151396098c4db40a582c61032028c11b02422a8a021c043018e00dc02881730042000c1ff80f70126042c545810f000622e445b8a3108aa290c78f80a5075e375431c84190826164c61485c702822f1a085c04300420144063803701ee024c1ff81730006042c087cdbf06d238245e3409382923bb40498112821705cc001815f01a72f6c58a86331599031e063817280a3000c5ab8051004205cc0018bc7043a04b41908e0f078a166c2ec86670822053419f8143151a212c1f784470dfa0e5c38240a580063c7c333405180062f6a021c003029e25d4021805116c6367456c80211a5e2e5c0038b1f1c46045459440518006053c4ba80431a5e2e5c1a9802107fe041c56c8051042e0a540528823178d029600f80430b36165c2c0858f0bea07447088e39084e034c1b48c85087608aa028c0431c1e043c70080510b260da406980a50bfa0e84333837f08760d42083c3ff06f622cc0e780ef0a2631841a983a88173025409d8d3c80b30f646f0402182ce022c01080b900b212540018bc702720ee43338411083630bc4af405981720164010808b020e0594023800300562f1c2cc8e010afe0da420d8273160e048c5d44107892a011c0018bc70272199c208841b08da349410b8b4716da2ea205cc0590172316403640b981720d4c02c8021092a022c00181070462315c7288d1b05da044420884ff16ae000c08485a1198217cc7368347004a2622084c047000635b42148b32820f011c001891513b6009407a87110b1617c445640b980b2008404580470006379405c89db02ca279c68b85f11856362c0ac8a131902178c4e540b98006379424a80f50be2345c4f3822f178e04c405c85a114260eac1f482908173011c00180b881eb011c0018c2b017335b4509405980b202e40458003178e04e40018d21077224ea02cc0b90042000c02c816500561664084807880b3000c57c8073092a000c02c8667045e106c25340598006348402c81348173008404580f500062f1c05c84950006041c0bc8137021608c46a7846f027a13fc0b4410b82f200bc48a81c1094d041e24a8003045e31544db8d1d06e204dc2fb846f188a284c27f8e668173000c08582311a360bb420884ff032a0a4c083818f01720eac5bc4195800605e468e85fb031e16444aa862b168d063e6be8d81131105e655e84e31275041e575893b020e2ac2085c9b7122a35f44ed40f5892a011c0018de5136e00bc68e83710be217dc61585fd188a284c6188d8b1bc2379c1d580f50bc60f6411c8159085e276c4e58ddd08f6167c088852b021505ce0018bba82e3000c7138a5e826b34643334021800600845dd41098b2e17d46908d1715790086001802117b1031600180c4818f000c09a4021811600840368003178e087409c864100f6166c2c985d9185617f46188d8b047625b447188df005634842bf888d1bc2379c566843b018e03cc17f810904b22f7c26084930ce500860018bd918aa022c0108c550116000c5e3800302e22a7c3e3816082e3000c0238b8f16ae345c2f88c2b1ada2f6a0b4c0031d3602e2010c0030042138c4b6416780062f620b0cb15015a2b320afc21d178d053e0018bc7043a19044b64143867e037437d41359a862e3a08fc4390e01042624684cc820b3b14224814e81bb03745e340df86a61aca06ec57d16fa2d8a06bc1cd081e1e6a067c6bb0d6e110c35e40cb8d7e1ab417486ae818b0d4c698806f80de25b205cc37106623472045c00314dd01be0fc81f5172d01b600189f28043000c5c7400d86e21482001c00d004200346fd800d000617cc213804300da0de41f18437097100862c685ff0c1604d2006c003018a000c05c806d034e144c0378003004208bc015800d092a34942c284110916022c4c940b98172000c062c229001a25ca05cc06d00de000c0d38513001a008469284110b06122c498406f801a259c001800d09ba08744b4406d80da01bc0018dfb1d3e02e40e88f09041902e600184bd088a1102037c0c500de01b204dc5fd1bce10bc6158d8b02b230c411c849508f611b423784e109f2026c084406f80060e2409c800d12d101b653880cb0172000c037806d1bf5032e06580030272003449340cb800637542ca860b1ce6003449640c5801a25ba05cce9f06b501be67b8002801b00347828002801b0034001800900de00841178205000602e46928411019602cc06240cb80423494208822f0006028c062c17d025a222c245858281730084001816502fa04b41018047004205940be88c7179502ce1bd8e8880df0084692841100dd028e1178205006e039c323829f1a9101be333800280d711a4238847d042e0ca200ec3ff02bd0036006801d00d6000c1c4806f179a04cc0908b251d0a2b72035c003034e144c1c4802b00d62edc5e18133025a) (ReplayFast.packedGroup 6 0xab414d81ff1c8e004c66a4185800e05e401184230822001405580f902e2046c08a41718da21b4c29786d481f300dc2768c6f1ba603e469c412d864604b208dcbb9043a27c2055cc0b0156283a083cbeb015627f202bca0f073605c202ac365019900160b4805708d211d4003817906a605a402b8471042e063c08d8179004600140b481a318c2061c19f81bb059605dc25084cb020e0ffc1e7874b0592061402a418780460d4c0c3418f9816283c26e8bc282d3315401140578046108c1a981790346001c22a805708ea11bc23b871119d21c3c21f80de80af065463081bb030100161a98004809b282c1f58a06800b001402b817902d2063c1898075095a013419582b1082d013623584730099065608d8c0b141e26145e18cb3150d05a6002845502d2063e011800500ae32b40bc8007031e085c08d8170831f015c238418b978e280c26e8bb682e3302c6078a0f179e02640b8400586a631840118057195a05e4003818b0a56156c36e80c104e223d453e8bc714062ffc5e58bb7000a25f20c5c05702f2062c0dd84a318a60ac421a870d01be10ec387418b804631840c3c1a308aa060638a86dd0e2e1bec2778533030d05c609c832880af001c208818b00ae0d4c0c084750237046c38a41698a5605a40bb81708317302c6078985037e304206dc8a111fa23fc06d89008303001c0bc835300ae1c5438987110a82302c2478bc280af008c62a8023084606ec63083530822001c38a86fb00ae04520bcc7fb004505ce011822f00db08fc03640e781ce04520b8c40501a61c2a066c0cd070904565e38a0317fe2f2c06dc02b0351015606880db022a0e2c0f48bcb0dc205c402a4115822a1b7417486ec81b71a94373867501b61c6a0b8c5310dd20ba437c41698dda1bec38a82b90e25059e37e87250a9a1c8a069c0d302ce05a41bb8b7882db20f440b82530fc505ae672853f0546153c39f416987de0f9c5bb416787ee0c041f58b7e82bf0944127824704aa1b5a04ec09d07da3b42069c0d317bd057636886a908921b3a056cb1917c202b4568414f90021fe416e87fc814f19ec347866d0d061a1415a80a6829b00dc19c8cc91d25050e35982550e2105060a0814305ee0bac37541438d8a0b8436341418cfa19e416f867e827705b475d4117822e04ec2a6853d0e7d042e0858bc682771cdc29c873a82330d8c06740f1823203c209ac71103161c32096c829104a0ba4423409b87e20fac04d8a1882570bbc095886f0a9a2102095c5490a8e150441f41238e82131c152870482371c4c2978716822b04545e3411982320b9470b41198db20bc437541178e061c1429a8708819f033c25f8449088a1cb208acbcb179e0fac38540c18db6030417182f50db1010e0218bc68217042c5088137136d042e09c813315d1010e5988043142103d61be886d10d214e441e40e78d921b7417d82e50e2a13ec37640d3877e12aa011c02301e902560738b14810302945374023800e2e340408007012a034c0118ebf000e2ee2011cdb314a208c40be82951b7a030c4b5802303ea042c7218a2f02ba2902069c00701a62e32038c02500e1044e5f78ad71cf22c72069c0d3000e02044b5410f8646124465a40d3800e034a016c02d1ce5034e0698bd282172a146d58b2c81a729b40698bd4821318ec29140f5800e2f42078c6c30d8a0b7436340e794de183c5ed4071891e0992002c041003e0f241f28d2106b60014714860900e2394a005c3ad024a002a070c0410791034e020828d1881031e08c815b07d23acc2df85bd0b7230ac6f940c5806a329a061c3f707da3042040c00717a2001c5c6800701023afc5dc4081800e2e340038de5010102ae015809901363a0c745409b8056366404cc48f025502560038b8d000e02064f880810155022e62e847a8103088c5e2406d840a00dc05783cc804303ac09d8403004100b63058cc10185008604a80f1006e064c440816b08f1006e67f80990035002e2828d5f03c1001e00580070462379400180211b6636f45288a6f0006011c0368b570b42168c2dc858f128e355c56640078006001c4cf8003001600b400388a3045e008414a8d250ff62f1c50b850f142602044ed832501ea058c1f785bd0302044414b821081033494210824501f61fec287837501ce0ffc0838dbf018e348a003c08b00062f1c005802d0102008469284110136001c57c86668137000c0368afb10b90206005822f048a03ec001802107fe34940408107018a04fc6df809b06d217c471c40c58822199c088811b118a348a040c0e701ee028c272811280db362c052800302122de2016c021000600b44f9404587de3a9a016c02d0006002c24a80450b3201b4040817080db04440368af88103000c70785970bea2f6c68b83c5168d01160168003178e002c24a813f0b3201140b88133146201b618b8d7510c23a3416c4045808a011c09f863f0016125461585fd1b1630c40ac82391e2614ac694847a808b164c707402d8042000c5e3802d15f627cc0018e27171d00b6022800314de000c4f980030b32034a005c00b18aa00b2021c125139500b6021806c8017008404580031776010c00580c500063a140168cfb028a15445e3808117b500b674280470006279c50989b7083603844ed8d6d0b4217240168bc681c3106c01883ff1b7e0da45e38349187a))) (q (q (ReplayFast.packedGroup 6 0x8c0318d25067e143c03a836308da3a44035803700fa31e40da81ab065611ec154831103c63c4c2578385012601740e78d0681270ffc07c407d806e0d8c07b80d7012631aa035c2b106a6314c093406388aa001c06080050026143c025807508c2022c03182b102e1018e22a800701820014009850f009601d42308023004e119c1b180ab00ae041405980a280af11540608353009b071409381d5089a0a6c0cf809703c9004e22a800701820014025806b0026018c0f6804d08ca046c02b818b00fa1b2c0c38c8b032a043c33c8139140d013623686df06560c4c026847a80c7004c011800708aa0304002804b00d6032c01b80af08ca003c0e48c6b01c6018a057c03706c60ac43cd80d7086a12b46334013800e11540608005009601ac230808b198a115400380c1000a1184025808b1b8e01ac20880db08ce008c0658037023e004c0318c5d015e11ea065c36308aa03041a9871301421c3422380df058e0a7463887f3101d02861a98461019627ac050406b80461254117806b02ca11b4082c023040a00dc11784950096115400380c1000a10440458dc7188e071c207847b021a05ca035c023045e125423684950096115400380c1000a022c6e3806b015727ac12d847a80d7125422a8007018200140258363015501360f184a3095a1462025c02318aa01340118d2508aa001c06080050096041410b8465031e062c03583e3024501ae10b818f036a31cc0b3816b00d614ac24682f8820b001c02680231a4a11540608005009631cc08d818f031604141f18116820b11b40118d25000e062c096806b08ea0412096c57b030d048e0c3848d06461c0a08bc18706461b1a089c3530269012e0118c550095041619188090a6e202a025c023009a115400380c1000a041423281c918c203d402580370396103c08d818f0316173c08983230299044e402843b0f85012e1a9804b0d650416011804d08aa001c06080050256033c01b8c610b6a35cc168806281eb008c24a822f04dd013622a800701820014230802308ce1044082804d18e606f462a81170a56046c078818a8187046c0a7818a813723bc47b812d1141006e00d844c809b115400380c1000a11840828023004e119c2118113024603d40af8d531b7a395c1e3809b009a302c5ba80c302650136246804d02d9057e23084670822045c0ee815f02362f0c0a6c06b030d045e08b8bcf178604b450740f58a32101406984f901ea04ce6058bc3091e05b2091c02308aa001c060800508ce11840828123082231540a683ff02f20aac6918111020e046c0c78133030905e66e380f708c2009c2338423012605ec0b8cc5d0b4d053623084670822045402b811b00fa061c099c48d071904b610e86368247115400380c1000a1184082812318e227ac6e38c7508f5048e22a80070182001423081050226118405541138b6a318c14d82991b8e169a082c455000e030400284610046119c25a8104821b23f448088cd114200ac74e410588aa001c060800506a604346398104821b115400380c1000a1184233826e820b27ac23080cb8e221c4c21e870e8183068447d404b8e1a072463084470e250016002849308d2001424980c10096022e1538313061e022a025c023024608bc09681c30372001c10b8233031603040028421021a04cc215803709260534089804b094a090c23d8319020a032a099c0690e2a1b7466482e9061a1bb2086c0050046048c09681b9018200dc249832f066a100c07b810d19a903060038123042e008c119822f0316070c00284930346115406083190aea15cc1cb8180825b008c091822f000a124c0968ce908d104b600284930256008c091822f0466085c00384110386062c1a986b30e2a1b7417e86671226041a095c3530e1a0fd435941239ba2001208fc4c901d1006e01b8207035e006c75d4113873a13ac66a41039416281c504899d02062722083c66713f90376185840f012f025c69d40b581a20b1404b8cff036502ae1a980a0809b2d540618bd0800b008c02682331c9e001204dcbeb02262d82035cbeb07d62fba026c023013605e40038171042e063c05582b1067e041c0c5848d07fe353405a804d063e085c45980dd00f6166c2ec825900d6108c2318c5d0376041205ac723016a3184165833b0dc102ae0b881790136001c01180ab08d2085c083818b06461bfc383811f0dfa150c29887050e12318429580c0823f0c8c37d839702461c14239811e81f303dc1d3406b81ba01ec0358593180e2a043078b2a81bb27c40908133154102ae10b84230386118c0dc818f020e123407c80ab0e060c9c0be80dc81f30c24191812d108e14ac29888488157063c24680ab07fe04aa055cc6f07fe0a6c14c87e3107a090c1268820813711bc23a800702f203e423880ab08de0acc04d40b588ea02d207cc00702f2008c23880ab084611bc00280f908ea048a0b8c02318aa05c410b8179000e063c03e818b030e0c8c0ca85050e0e1c9c19f818d03121a440858139024a32044e44195980a1374504418797d632744fe410b830a042c26e8a09026e26d20c2cbc709ba280a0b8c18508e1026e08d817080fb026c1848a07180e01f4602411b82362f120c2c1790046001c2118185042e118c0dc818f0822041c08a848d06461c0c35d81bb056231740824185830a11d42374013806e) (ReplayFast.packedGroup 6 0x2241b48e31014901361f6817c806f22cc27f855e80472f740358027006e0184011892914a601346278a3101aa01540b7808100b219ba02acd83007601c2026c929004a267c11080790b2e17d40264023806e0184035802700de008c627803b1b0605bc0408b5712da016402d866e80470154013803700c22d5c0b1802280b32f1c57e83210d31008e02c802312d901c60a2823501090186013806b006e018467c814500f90186038806080fb05bc04084830d4101c610f8bc680c301f44f94037806e024c5374059938e2452026cc4b125100de5ef806b19f600dc735899e806f120c0358043006e100467d802700c203dc67d804f02ee0ec41fd862f0b6601347358a07136e105401783470be230ac2fe80591b1501362008177013e3bb4459837b01b201341d187430aae0f5c3a2406b811a2f8c0468027011e0f9403580ab00e224bc52c835b0b5a36e43058613146e26942f985c319860da45e6813106423acc0c18571149101c61f2807102c6369424780a70e4636dc1ed84b107320e44212891a80e301c44ab40ab811a29d40358027011e02340be81630006123c64c8d810a2e0a2c5068ae70ade2cba053c48f0e2101ae013808f07ca0234247806a811f2f74046c08d011e028e0018bd281433b3c49b408d811e009c046817d000629b4244817e811b12241f287230806210c046409b885a1ce2037c06f041e0d0407f40978a76189468e4093938e25b2006c1370019023e0478bd8811b120c046408f89062f1c283808d8e7214741b78ed48117022c7358062811739ac4f9407d96ae29bc1e28bd08087120c021407b8442383c2cd85df0906105477a8bc680eb000c5eb406b80061c8c2018c12803f007c0704069814a05bc350406780062b2a031c00313e101862f78237102d01760848e4480b70354566405782c6188a02ac22113e5013600c801080970dc41668d1c804f009c5ed4043882a3bda01fc003141500b600189fc804f000c5ea40239a1a32da010c3ad018d00460088054803700c46ac4013856e0c0a003cd0f02e9001601180070026124c22a80c1000a144c025802106c615a400d8883022600dc2ac8511004e0b1c08d8c7908da11ec03581ab03c612bc066839f00ba07a40db83110429009e00380130926115406080050232008200dc01308aa001c060800500420d8c025850d0926008c04580a1004e104422a80c10036315404d4027804631540038455018200140098493009600841b180568043001c22a80c1000a004c0118493004e220c025811b005a0084033803f07c6061c2898207009e100c09a806100ba0e1c1c88043009a06d40d680c509a9013671280bd018a054a021c2bf0216055c053403f800e115406080050026144c02580230926009c441811b0316018c035802d0aee0c64033801309263c5c0108023040e115400380c1005a15dc2948cff03fe00dc00280e9007e06d415f805b0162050201fc0230026124c78b806708aa001c0608021005a15dc2948ebb004e00dc23687dd03560f941f48d0f03322dba016c00700461154060801309260014025802700ce008403488830aae158401b8513031601ac031807508da06ac03d80f3005a39f4062803f00ba1c5c38583d7009900b607984ff05b600b41b480bf017a023c02a811103d2040c3ee815905e60f94595402d805a281c021863880f701ec0ab808d0d261a0434383d707161a1203dc1ab09be00dc07b81990336343c09d815480eb06d423640699106046a033c455000e030400280130926012c0108067004e044a033cc71053a155c1678ca50fe6077c23d4063832a2fb2010c0210026124c01380ce8043001c01180130926009c441804b08aa03040028063006e046c2ab856109be062c0338015007e35cc06880f300d20e541c580bb0222008403581e902b201d45038a8116da2dba03ac17d1cc60fb43098ccb030d01ae603806b1415008600384550182001400985130046124c01388830096046c01081990206056403d8593185602245dc84dd150101ae26e8bee80c7004c249812b004f008c62a8026809b05446038a8107c22dba013c02713d6008c0de80130926115400380c1000a119c208804b0a1a144c06d811500c6028400d8529009a11ea031c50d13d606f424984670aae11ec0ef8ca50036013618a80f0804f004c2498455000e030400280230822012c286851301b61134026802700af119c08d815c804f009c2338395071613ac1b38d33003234ea026c00708aa030400280130046124c01384670a1a013400384550182001400985130046124c02584110a1a036c226805708ce018c1538c5d0236204c3e2843f1021018e2338455018202d427d80c280af004c2498455000e030400284670822012c289835303ae045437d814305ee041a025c169004608bc009849308da004c025833708aa001c06080050ab20d8c011822f0a1a124c20880270156015c086801308aa001c06080050ab2124c0558023004e0ccc196822f0a1a11340b98cff01ba11ea025c0130926008c117846d004608bc0098493096a004c24980f513d6342c01181bd06a6115400380c1000a1044117851301cd004e0118c5508aa001c06080050026143c0258363004601d40318d25067e01ac232811b031e1b441ff86d50a6e1b2a035c455000e030400280130096)) (q (ReplayFast.packedGroup 6 0xe60008c04806f00045f540338002261a018c00112a900be0008974805b00045d4402980022e5a00bc001168d00560008b8e801f00044f3400793e600060028000800709ac036826e8003000c5eb8229000e003c01d80150002016400b8a6b06be182c660805919ea29c200bc05900d229ac20a835f0c1617cc1a183690c26170c02c83ed043e3acc2af84ff1d5e28ea000c007002a003c01b800b149a105401b800b1c7e3b3c6bb80010c1618242f98c2b0686016c1b4856d155500560078067007629cc71f8d77000218246158d6f002a2f2c6bb860b1926330420a801708b62f8200bc03700162fe404e82c2802b10546bb860b0be60d0c1b48ecf006e002c5e58015043e157c27f8eaf1631005656d80c91645003e6268481001e005400b804d1dae2e2a00bc0150902003c00b8029005a39440268ed7005e014403e402f96920164530402d890200b41f2807d1dae01e2016c481157e2acc1f68ed68053003c01b8e4b189e05bc51480a50059005e240802f012e382c2fa860d06be2d64240802f1c1617d4306835f006e392c57b8055149900565e584150902003c7678015189e394400b850700c6298c03d8b4a802f172c5d740158b962b02009c22506e204dc014400f806200dc0198cfb0902004c1028d13045a04044438111002a03dc32b8017001e071c269828f1942167c5e783590c1633042f988f11c1600bc56f4015890201f45678a7100aa2c5a009c415090200dc01983410026017c07581470072005412f803f03362e2c1f18ed6802b00dc0758e7b0c960e4400a80ed1a7900fe075804280271204018803719f600fc5c580131dad00fe01b848119f600fc56783e51dae2ada01fc481006e33ec01780971c1617d4306835914e22f9402a80fd027a2c5a018c037179633ec0188101110e02b2018c481006e2f2c67d8031007e00e410b8b9303ce2f82018c415090200c2021c20904be064413080b9108a325c3d682e1106500fe5608ef115dd00c60258be0800f001c01f8037048a002c0184007806e001c005806113fd001e003803f0063275402c8998800f1204003803f006200dc1028415008626bc024836900e20d0a024c0371cf604444fa877500b9010e3f5809713e9001e01f8007082a010c1ac860b0be63ae44d74043806200dc07b83ff0cae012410289fb01fa167c09f8175063609b2018c4810d6200c402189e3188601c62fa860d0d15010e2e589e880631204358803100ee3a2c038804280631ac400380031d1600bc0188aba80db0904036407d8a0e017203dc51700062c1203cc131155101c6745835d000200bc01880710c1101de4e984810b9501d60a283ce80e330ac0448d6f0bad01ae0058b5080cf00dc0058b5a806f000c01b896a800f0ffc0a4851f06f603bc2a5803d0176064c27e80190622001a031c2251db101160948044803707d41128281003500de0018edb006d00e601c8efa80a304c40928af6807711f42428022806f00145eb402d882a0d0434f40298a0e10746c680290bf20d54756402986623632009c3e51791002e0058013006e00a467d802c805300dc0098029153e1f1c03e4029806e004c016800b806e004c5db802b001611f41ae8f150c160da42ca882300ee2b1c0908028806f2eec009c03b006e004c67d8062807700dc0098cfb13e500de009803b19f6001401b84dc809f0874670403b800a39ac5ee40138026028c005803b002611f43e3838300cd010e01889968077004c00180630236137201bc5ef112227e200dc41d0035004e0098c5919f204f45ec8161178d00d6002849a802700144f980131cd6305a009c07b17b9002e0028037006a33ec01d8bfb00e2004c5e685050a5a10b41f88099001607844358863164a182c1c885f304e6020201dc01300e200dc01a8cfb0a5a10b403884851e362eda01bc071006e00d467d8013092214b42168bcd0006333439c4037806a33ec038801300061244296842d01061ce42818bfe806b004c01a806b002600d40168f05002500d601a8075002500d6735806300272eec5ee801300e2121c67d852d178e10b478d401394de2f740098035178e00dc01d89cb142601fc503403b978e00dc01d805100f100de57589b7006e2a8a01ac071010a2f6424389f3027e0ffc11084150085004e04280710a5a00d460b8487010a01c42968035142200ac6028903120a027c07b8177009e088471984990ce6166c2c9823b01b2176461585af1b16004c05b82bb04b100d601a80f711d502160388cf117ba01c428083b10a5a026a041c48910861ce203ec00300f9020668e8adc80fb2fb458e81f715ad01e604a859280e30014011406f97ee01ae0018bf080d301645344023804601965dd80031771017e0a380eb00ca017a030c9d713360166240817e80ab00bc08e80911c1616dc29240438106383a01dc2211b2d00de71585931bf9008e01b8a75004600dc01d848f12e607e40128e528077009c0358023006e00ec5f4817d07da123c766403b99f6000c7818a0c806f008c02c80371db6248a01bc02700d6008c244808b00b20154021814b0076021c10b89c7006e028202ac05500d1016602c8023000629b202cc059004e01ac011808b19f612240bf8b5e80b3009c035802300b2022a02dc0a50111016667d83fd082a37dc71f860b0c1200042f98c2b0686) (q (ReplayFast.packedGroup 5 0x2c0038e6b0035001e03780110081000e0028001001a0024007800700060062007c001000a0024023802b001e00547358012802b005c037400f800200540064007808e00ac1bd8085001e00f400384fd01ca0a0a00dc08703f2009200cc0190036026404b401b808e00ac00d812f07920ee44c8401b98420e3c4c7401997fa2fec4bd801f16d1000e0018d5b1cd604bc0304017811e024c6ad40159d0a00ac02380068027020c03f83c900f5003e6828029002e00fc22f802c800f01cc036833d1ac5000e019807c800300340008c59000d000600280490002009c007808480030014009800d000e000c0008031010e01a403b802f00ae023a000c0150002020c03f805b00de01ec010808e800301240138015011e0004026805719ea089c02a4015810a0124013800d0ada0da404780150262015c3138047006d005601c85a1082a3baa001c051001a3944047806d02de000c24b840501a610b43e0804f010201ea001c049010a009c047824501f6013402f83e908ba00541168002802700346278006801b001400680848023312c04a85fa801f3624737400d845200344e38067001a01940038c4d011e006c00a400d801a0142001c20500050036033800d010a00246b38e6b00d50036006800f00ce002c024804b008e01340138371170d003e0428067000e002c024804b011e04a4023800f0a5a0ff4011801100b2009c02e8091075e02a2008c08f028a01d423a8d610ace0064008806506421e0c3c3878107ae009a007c08f001600d419f857d0046003c02c816f08fe1ef2007c129028a1e1402980631786058c6b68d71008900360078079010a019c20a808f009a004c283802d07560032007c08500f20d0403c8415001e33ec725816f00da1a7a007c00f007601c40238d170be230ac6b680890bc602340ac801d011501b602c806c80f33134003405388fa121c011404f8a06141c03c4041801600ba012c0250082014c2c68595009e32da04ac59d012902661098640812f255c73589508067271c01940818a0a020203bcc4f006501660ad8058807300e47948076812b186465b406d814a01b202cc16300b10006000849c81270004752408f80022f1a046c00113b5022e00089ca810f00044c5408580022f72041c001183502060008c1e80ff00045bd407d80022fca03dc001182d01e60008c1880ef000460a40718002284a036c00116f101a6000898880cf0004566406380022fd2030c00116c5017e00088e480bb000458a405b80022cd202cc001166501560008b1e80a300044b6404d80022f62025c00117a101260008b5680870004537403f80022e8a01dc001140d) (ReplayFast.packedGroup 0 0x430096001400080030012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19288 : (runProg 6 (evenMask 217) (s19288,get4 s19288 0) p19288).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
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
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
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
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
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
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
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
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 20] [24] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 20] [58] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [58] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h8 h21 h34 h36 h38 h52 h72 h85 h94 h98 h99 h103 h108 h119
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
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
  have u104 := (R u119 (R u103 (R u101 Z1987 101) 103) 119)
  have u111 := (R u119 (R u103 (R u101 Z1998 101) 103) 119)
  have u71 := (R u119 (R u103 (R u101 Z2000 101) 103) 119)
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u55 := (R u119 Z2806 119)
  have u57 := Z2912
  have u121 := Z2913
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s19288 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5454 u36 36),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1021,Z6979,Z1021,Z1021⟩,⟨Z2477,(R Z7720 u94 94),Z2477,Z2477⟩,Z3645⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z5863,(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨Z1324,(R (R (R Z7137 u71 71) u99 99) u104 104),Z1324,Z1324⟩,(R u52 Z2871 52),(R (R (R Z4758 u8 8) u36 36) u72 72)⟩,⟨⟨Z640,(R (R Z6584 u99 99) u111 111),Z640,Z640⟩,⟨(R u27 Z1554 27),(R (R Z7307 u21 21) u85 85),(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z3172,(R (R Z4854 u8 8) u72 72)⟩,⟨⟨(R Z801 u8 8),(R Z6836 u94 94),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R Z2193 u44 44),Z7476,(R Z2193 u44 44),(R Z2193 u44 44)⟩,Z3326,Z5140⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5568,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1111,Z7035,Z1111,Z1111⟩,⟨Z2574,(R Z7834 u111 111),Z2574,Z2574⟩,Z3742⟩,⟨⟨Z466,(R Z6068 u99 99),Z466,Z466⟩,⟨(R u91 Z1383 91),(R Z7179 u99 99),(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R u121 Z2931 121),(R (R Z4780 u8 8) u72 72)⟩,⟨⟨Z679,(R Z6734 u71 71),Z679,Z679⟩,⟨Z1620,Z7337,Z1620,Z1620⟩,Z3211,(R (R Z4883 u8 8) u72 72)⟩,⟨⟨(R u65 Z866 65),(R Z6895 u71 71),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u108 Z2271 108),(R Z7519 u94 94),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3384,Z5171⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5736,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u119 Z1183 119),(R (R Z7059 u71 71) u99 99),(R u119 Z1183 119),(R u119 Z1183 119)⟩,(R u52 Z2656 52),Z3823⟩,⟨⟨Z511,(R (R Z6182 u21 21) u85 85),Z511,Z511⟩,⟨(R u91 Z1422 91),(R Z7210 u111 111),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u57 Z2953 57),(R (R Z4799 u8 8) u72 72)⟩,⟨⟨Z702,Z6761,Z702,Z702⟩,⟨(R Z1658 u94 94),Z7399,(R Z1658 u94 94),(R Z1658 u94 94)⟩,Z3275,(R (R Z4903 u8 8) u72 72)⟩,⟨⟨Z926,Z6918,Z926,Z926⟩,⟨(R Z2353 u38 38),(R (R Z7575 u21 21) u85 85),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3472,Z5296⟩⟩,⟨⟨⟨Z187,(R Z5783 u36 36),Z187,Z187⟩,⟨Z1240,(R Z7089 u71 71),Z1240,Z1240⟩,Z2790,Z3879⟩,⟨⟨(R Z591 u44 44),(R (R (R Z6418 u21 21) u85 85) u104 104),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1503,(R Z7245 u94 94),Z1503,Z1503⟩,(R u121 (R u91 Z3038 91) 121),(R (R Z4831 u8 8) u72 72)⟩,⟨⟨Z732,Z6800,Z732,Z732⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),(R Z7425 u99 99),(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,Z3302,Z5084⟩,⟨⟨(R u91 Z970 91),Z6945,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z2404 u39 39),(R (R (R Z7618 u21 21) u85 85) u111 111),(R Z2404 u39 39),(R Z2404 u39 39)⟩,Z3577,(R Z5381 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z5461,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1032,(R Z7003 u99 99),Z1032,Z1032⟩,⟨(R u57 Z2503 57),(R (R Z7773 u99 99) u104 104),(R u57 Z2503 57),(R u57 Z2503 57)⟩,Z3689⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z5982,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨Z1353,(R (R Z7146 u71 71) u104 104),Z1353,Z1353⟩,Z2875,(R (R Z4762 u8 8) u72 72)⟩,⟨⟨(R (R Z666 u69 69) u109 109),(R Z6713 u71 71),(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨(R u27 Z1571 27),Z7314,(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z3180,(R (R Z4858 u8 8) u72 72)⟩,⟨⟨Z813,(R (R Z6858 u104 104) u111 111),Z813,Z813⟩,⟨(R u108 Z2255 108),(R (R Z7489 u21 21) u85 85),(R u108 Z2255 108),(R u108 Z2255 108)⟩,Z3341,(R Z5148 u36 36)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5659,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1115,(R (R (R Z7040 u21 21) u71 71) u85 85),Z1115,Z1115⟩,(R (R Z2591 u98 98) u116 116),Z3756⟩,⟨⟨Z480,(R Z6084 u111 111),Z480,Z480⟩,⟨(R u91 Z1388 91),Z7188,(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u121 Z2935 121),(R (R Z4784 u8 8) u72 72)⟩,⟨⟨Z683,(R (R Z6740 u71 71) u104 104),Z683,Z683⟩,⟨Z1629,(R Z7350 u94 94),Z1629,Z1629⟩,(R u119 Z3246 119),(R (R Z4888 u8 8) u72 72)⟩,⟨⟨Z909,Z6901,Z909,Z909⟩,⟨(R u108 Z2275 108),(R (R Z7541 u104 104) u111 111),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3413,Z5177⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5749,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1203,(R Z7065 u71 71),Z1203,Z1203⟩,(R u52 Z2665 52),Z3840⟩,⟨⟨(R u91 Z544 91),(R (R Z6298 u21 21) u85 85),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1426 91),(R (R (R Z7216 u21 21) u85 85) u94 94),(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u121 Z2974 121),(R (R (R Z4803 u8 8) u36 36) u72 72)⟩,⟨⟨Z710,(R Z6774 u111 111),Z710,Z710⟩,⟨(R (R u34 (R Z1736 u33 33) 34) u36 36),Z7405,(R (R u34 (R Z1736 u33 33) 34) u36 36),(R (R u34 (R Z1736 u33 33) 34) u36 36)⟩,Z3279,Z5065⟩,⟨⟨Z931,(R Z6923 u99 99),Z931,Z931⟩,⟨(R (R Z2376 u102 102) u109 109),(R (R (R Z7582 u21 21) u85 85) u94 94),(R (R Z2376 u102 102) u109 109),(R (R Z2376 u102 102) u109 109)⟩,Z3489,Z5322⟩⟩,⟨⟨⟨(R Z192 u72 72),Z5847,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1249,(R (R (R Z7095 u21 21) u71 71) u85 85),Z1249,Z1249⟩,(R (R Z2800 u102 102) u117 117),Z3885⟩,⟨⟨(R u108 Z600 108),(R (R (R Z6430 u21 21) u85 85) u111 111),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1507,(R Z7266 u104 104),Z1507,Z1507⟩,(R Z3075 u44 44),(R (R Z4837 u8 8) u72 72)⟩,⟨⟨Z744,(R (R (R Z6807 u21 21) u85 85) u94 94),Z744,Z744⟩,⟨Z2117,Z7431,Z2117,Z2117⟩,Z3306,(R Z5092 u36 36)⟩,⟨⟨(R u91 Z980 91),(R Z6954 u111 111),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z2439,(R (R Z7631 u21 21) u85 85),Z2439,Z2439⟩,Z3596,Z5405⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5468 u36 36),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1039 u116 116),(R Z7010 u104 104),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z2541,(R (R Z7790 u99 99) u111 111),Z2541,Z2541⟩,Z3694⟩,⟨⟨(R u1 Z411 1),Z6034,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u27 Z1363 27),(R Z7160 u71 71),(R u27 Z1363 27),(R u27 Z1363 27)⟩,Z2879,(R (R Z4766 u8 8) u72 72)⟩,⟨⟨Z671,Z6719,Z671,Z671⟩,⟨(R u91 Z1585 91),(R (R Z7320 u21 21) u85 85),(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z3195,(R (R (R Z4864 u8 8) u36 36) u72 72)⟩,⟨⟨(R Z824 u72 72),(R Z6875 u111 111),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u108 Z2260 108),(R (R Z7495 u21 21) u85 85),(R u108 Z2260 108),(R u108 Z2260 108)⟩,Z3359,(R Z5153 u36 36)⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z5693,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨Z1137,(R (R Z7045 u71 71) u104 104),Z1137,Z1137⟩,(R u52 Z2597 52),Z3762⟩,⟨⟨Z491,(R Z6105 u71 71),Z491,Z491⟩,⟨(R u27 Z1395 27),(R Z7194 u104 104),(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R u121 Z2943 121),(R (R Z4788 u8 8) u72 72)⟩,⟨⟨Z687,(R Z6747 u71 71),Z687,Z687⟩,⟨Z1649,(R Z7371 u104 104),Z1649,Z1649⟩,Z3267,(R (R Z4893 u8 8) u72 72)⟩,⟨⟨Z914,Z6905,Z914,Z914⟩,⟨Z2329,Z7554,Z2329,Z2329⟩,Z3433,Z5181⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R Z5758 u36 36),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1210,(R (R Z7071 u71 71) u94 94),Z1210,Z1210⟩,(R u37 Z2708 37),Z3861⟩,⟨⟨(R u91 Z558 91),(R (R Z6350 u21 21) u85 85),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1430 91),(R (R (R Z7222 u21 21) u85 85) u111 111),(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R u121 Z2979 121),(R (R Z4810 u8 8) u72 72)⟩,⟨⟨(R Z720 u94 94),Z6781,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R (R Z1789 u33 33) u36 36),(R (R Z7411 u21 21) u85 85),(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,Z3284,Z5072⟩,⟨⟨Z935,Z6931,Z935,Z935⟩,⟨(R (R Z2380 u102 102) u109 109),(R (R (R (R Z7597 u21 21) u85 85) u99 99) u104 104),(R (R Z2380 u102 102) u109 109),(R (R Z2380 u102 102) u109 109)⟩,Z3536,Z5361⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z5851,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R (R Z7101 u21 21) u71 71) u85 85),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R (R Z2804 u102 102) u117 117),(R (R Z4744 u8 8) u72 72)⟩,⟨⟨Z605,Z6470,Z605,Z605⟩,⟨Z1511,Z7280,Z1511,Z1511⟩,(R u57 Z3110 57),(R (R Z4843 u8 8) u72 72)⟩,⟨⟨(R (R Z774 u71 71) u111 111),(R (R (R Z6813 u21 21) u85 85) u111 111),(R (R Z774 u71 71) u111 111),(R (R Z774 u71 71) u111 111)⟩,⟨(R u34 Z2135 34),(R Z7455 u99 99),(R u34 Z2135 34),(R u34 Z2135 34)⟩,Z3311,Z5097⟩,⟨⟨Z1001,(R (R (R Z6962 u21 21) u85 85) u99 99),Z1001,Z1001⟩,⟨Z2449,(R Z7657 u99 99),Z2449,Z2449⟩,Z3632,Z5411⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5494,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1106,(R Z7022 u111 111),Z1106,Z1106⟩,⟨(R u52 (R u34 Z2555 34) 52),(R Z7807 u104 104),(R u52 (R u34 Z2555 34) 52),(R u52 (R u34 Z2555 34) 52)⟩,Z3716⟩,⟨⟨(R u65 Z447 65),(R (R Z6051 u21 21) u85 85),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1379 91),Z7174,(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2900,(R (R Z4773 u8 8) u72 72)⟩,⟨⟨Z675,(R Z6726 u111 111),Z675,Z675⟩,⟨(R u91 Z1592 91),(R (R (R Z7327 u21 21) u85 85) u111 111),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R Z3207 u94 94),(R (R Z4869 u8 8) u72 72)⟩,⟨⟨(R Z828 u72 72),(R (R (R Z6888 u21 21) u71 71) u85 85),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u108 Z2267 108),Z7506,(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z3376,Z5162⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5700,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1148,(R Z7054 u71 71),Z1148,Z1148⟩,(R u52 Z2649 52),Z3809⟩,⟨⟨Z506,(R (R Z6139 u71 71) u104 104),Z506,Z506⟩,⟨(R u27 Z1401 27),Z7203,(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R u57 Z2947 57),(R (R Z4794 u8 8) u72 72)⟩,⟨⟨Z691,Z6752,Z691,Z691⟩,⟨(R Z1653 u94 94),Z7385,(R Z1653 u94 94),(R Z1653 u94 94)⟩,Z3271,(R (R Z4899 u8 8) u72 72)⟩,⟨⟨Z922,Z6911,Z922,Z922⟩,⟨Z2345,(R (R (R Z7569 u21 21) u85 85) u99 99),Z2345,Z2345⟩,Z3443,Z5190⟩⟩,⟨⟨⟨Z175,(R Z5775 u36 36),Z175,Z175⟩,⟨(R Z1227 u8 8),(R Z7079 u71 71),(R Z1227 u8 8),(R Z1227 u8 8)⟩,(R Z2774 u38 38),Z3873⟩,⟨⟨(R Z587 u44 44),(R (R Z6402 u21 21) u85 85),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R (R Z1495 u85 85) u94 94),(R Z7230 u104 104),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,(R u57 (R u27 Z3012 27) 57),(R (R Z4826 u8 8) u72 72)⟩,⟨⟨Z724,(R (R Z6793 u21 21) u85 85),Z724,Z724⟩,⟨(R (R (R Z2032 u36 36) u38 38) u39 39),(R (R Z7417 u21 21) u85 85),(R (R (R Z2032 u36 36) u38 38) u39 39),(R (R (R Z2032 u36 36) u38 38) u39 39)⟩,Z3294,Z5080⟩,⟨⟨(R u27 Z951 27),(R Z6935 u94 94),(R u27 Z951 27),(R u27 Z951 27)⟩,⟨Z2389,(R (R (R Z7606 u21 21) u85 85) u104 104),Z2389,Z2389⟩,Z3550,(R Z5377 u36 36)⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z5856,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z7113 u71 71) u111 111),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R u119 (R u103 Z2852 103) 119),(R (R Z4753 u8 8) u72 72)⟩,⟨⟨(R u108 Z611 108),(R Z6512 u94 94),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1517,(R Z7296 u94 94),Z1517,Z1517⟩,(R u121 Z3132 121),(R (R Z4848 u8 8) u72 72)⟩,⟨⟨Z778,(R Z6824 u111 111),Z778,Z778⟩,⟨(R u108 Z2155 108),(R (R Z7463 u104 104) u111 111),(R u108 Z2155 108),(R u108 Z2155 108)⟩,Z3317,Z5109⟩,⟨⟨(R u52 Z1008 52),(R (R Z6968 u21 21) u85 85),(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R Z2458 u44 44),(R Z7673 u111 111),(R Z2458 u44 44),(R Z2458 u44 44)⟩,Z3639,(R Z5433 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z5457,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1026,(R (R Z6983 u94 94) u99 99),Z1026,Z1026⟩,⟨(R u108 Z2480 108),(R (R Z7724 u94 94) u111 111),(R u108 Z2480 108),(R u108 Z2480 108)⟩,Z3661⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z5954,(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨Z1329,(R (R Z7139 u71 71) u99 99),Z1329,Z1329⟩,(R u52 Z2872 52),(R (R Z4759 u8 8) u72 72)⟩,⟨⟨Z642,(R Z6605 u104 104),Z642,Z642⟩,⟨(R u27 Z1559 27),(R Z7309 u94 94),(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z3173,(R (R Z4855 u8 8) u72 72)⟩,⟨⟨(R Z803 u8 8),(R Z6850 u99 99),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R Z2194 u44 44),Z7478,(R Z2194 u44 44),(R Z2194 u44 44)⟩,Z3327,Z5141⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5587,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1112,(R Z7037 u71 71),Z1112,Z1112⟩,⟨Z2585,(R Z7836 u111 111),Z2585,Z2585⟩,Z3743⟩,⟨⟨Z471,(R Z6072 u104 104),Z471,Z471⟩,⟨(R u91 Z1384 91),(R Z7180 u104 104),(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u121 Z2932 121),(R (R Z4781 u8 8) u72 72)⟩,⟨⟨Z680,(R (R (R Z6735 u21 21) u71 71) u85 85),Z680,Z680⟩,⟨Z1621,(R Z7338 u111 111),Z1621,Z1621⟩,(R Z3233 u55 55),(R (R Z4885 u8 8) u72 72)⟩,⟨⟨Z883,(R (R Z6896 u71 71) u111 111),Z883,Z883⟩,⟨(R u108 Z2272 108),(R (R Z7531 u99 99) u104 104),(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3385,Z5172⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5737,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1195 u71 71) u85 85),(R (R Z7060 u71 71) u104 104),(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,(R u52 Z2658 52),Z3830⟩,⟨⟨(R u27 Z518 27),Z6186,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1423 91),Z7212,(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u57 Z2954 57),(R (R Z4800 u8 8) u72 72)⟩,⟨⟨Z704,(R (R Z6766 u21 21) u85 85),Z704,Z704⟩,⟨(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),(R Z7400 u94 94),(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38)⟩,Z3276,Z5032⟩,⟨⟨Z927,(R (R Z6919 u21 21) u85 85),Z927,Z927⟩,⟨(R Z2354 u38 38),(R (R Z7577 u21 21) u85 85),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3475,Z5316⟩⟩,⟨⟨⟨(R Z188 u72 72),(R Z5784 u36 36),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1242,(R (R Z7090 u71 71) u111 111),Z1242,Z1242⟩,Z2792,Z3880⟩,⟨⟨Z593,(R (R (R Z6419 u21 21) u85 85) u104 104),Z593,Z593⟩,⟨Z1504,(R Z7259 u99 99),Z1504,Z1504⟩,(R u121 (R u91 Z3040 91) 121),(R (R Z4832 u8 8) u72 72)⟩,⟨⟨Z733,Z6803,Z733,Z733⟩,⟨(R u57 Z2067 57),(R Z7426 u104 104),(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z3303,Z5085⟩,⟨⟨(R u91 Z971 91),(R (R Z6946 u21 21) u85 85),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z2435,(R (R Z7620 u21 21) u85 85),Z2435,Z2435⟩,Z3578,Z5399⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5463,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1036,(R (R Z7004 u99 99) u111 111),Z1036,Z1036⟩,⟨(R u57 Z2506 57),(R (R Z7775 u99 99) u104 104),(R u57 Z2506 57),(R u57 Z2506 57)⟩,Z3690⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R Z5986 u94 94),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R Z1354 u94 94),(R (R (R Z7147 u71 71) u104 104) u111 111),(R Z1354 u94 94),(R Z1354 u94 94)⟩,(R u52 Z2876 52),(R (R Z4763 u8 8) u72 72)⟩,⟨⟨(R (R Z668 u69 69) u109 109),Z6714,(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨(R u27 Z1572 27),(R Z7315 u111 111),(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z3181,(R (R (R Z4861 u8 8) u36 36) u72 72)⟩,⟨⟨Z815,(R Z6860 u104 104),Z815,Z815⟩,⟨(R u108 Z2257 108),(R (R (R Z7490 u21 21) u85 85) u94 94),(R u108 Z2257 108),(R u108 Z2257 108)⟩,Z3351,(R Z5150 u36 36)⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z5674,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨(R Z1117 u21 21),(R Z7041 u71 71),(R Z1117 u21 21),(R Z1117 u21 21)⟩,(R Z2592 u98 98),Z3757⟩,⟨⟨Z481,Z6092,Z481,Z481⟩,⟨(R u91 Z1389 91),(R (R Z7189 u21 21) u85 85),(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u121 Z2936 121),(R (R Z4785 u8 8) u72 72)⟩,⟨⟨Z684,(R Z6742 u71 71),Z684,Z684⟩,⟨Z1640,(R (R Z7362 u99 99) u104 104),Z1640,Z1640⟩,(R Z3260 u111 111),(R (R Z4890 u8 8) u72 72)⟩,⟨⟨Z910,Z6902,Z910,Z910⟩,⟨(R u37 Z2278 37),(R Z7543 u104 104),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3417,Z5178⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5751,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1205,(R Z7068 u71 71),Z1205,Z1205⟩,(R u52 (R Z2668 u36 36) 52),Z3854⟩,⟨⟨(R u91 Z550 91),(R Z6308 u94 94),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1427 91),(R (R (R Z7218 u21 21) u85 85) u99 99),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u121 Z2975 121),(R (R Z4806 u8 8) u72 72)⟩,⟨⟨Z712,Z6776,Z712,Z712⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u38 38),(R Z7406 u111 111),(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u34 (R Z1737 u33 33) 34) u38 38)⟩,Z3281,Z5066⟩,⟨⟨Z932,(R Z6924 u104 104),Z932,Z932⟩,⟨(R (R Z2377 u102 102) u109 109),(R (R (R (R Z7583 u21 21) u85 85) u94 94) u111 111),(R (R Z2377 u102 102) u109 109),(R (R Z2377 u102 102) u109 109)⟩,Z3495,(R Z5330 u36 36)⟩⟩,⟨⟨⟨(R Z193 u72 72),Z5848,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R Z1250 u72 72),(R (R (R (R Z7096 u21 21) u71 71) u85 85) u94 94),(R Z1250 u72 72),(R Z1250 u72 72)⟩,(R Z2801 u117 117),Z3891⟩,⟨⟨Z602,(R (R Z6438 u21 21) u85 85),Z602,Z602⟩,⟨Z1508,(R (R Z7267 u104 104) u111 111),Z1508,Z1508⟩,(R u108 Z3097 108),(R (R Z4838 u8 8) u72 72)⟩,⟨⟨Z751,(R (R (R Z6809 u21 21) u85 85) u99 99),Z751,Z751⟩,⟨(R u34 Z2122 34),(R Z7438 u94 94),(R u34 Z2122 34),(R u34 Z2122 34)⟩,Z3308,Z5093⟩,⟨⟨(R u91 Z982 91),Z6956,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z2443,(R (R Z7652 u99 99) u104 104),Z2443,Z2443⟩,Z3613,Z5408⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5469 u36 36),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1040 u116 116),(R (R Z7011 u104 104) u111 111),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u52 (R u34 Z2544 34) 52),(R Z7795 u99 99),(R u52 (R u34 Z2544 34) 52),(R u52 (R u34 Z2544 34) 52)⟩,Z3696⟩,⟨⟨(R u65 Z434 65),Z6044,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u27 Z1365 27),(R (R Z7164 u71 71) u111 111),(R u27 Z1365 27),(R u27 Z1365 27)⟩,(R u119 Z2887 119),(R (R Z4767 u8 8) u72 72)⟩,⟨⟨Z672,(R Z6722 u99 99),Z672,Z672⟩,⟨(R u91 Z1586 91),(R (R (R Z7321 u21 21) u85 85) u94 94),(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z3198,(R (R (R Z4865 u8 8) u36 36) u72 72)⟩,⟨⟨(R Z825 u72 72),(R Z6877 u111 111),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u108 Z2261 108),(R (R (R Z7496 u21 21) u85 85) u111 111),(R u108 Z2261 108),(R u108 Z2261 108)⟩,Z3372,(R Z5154 u36 36)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5694,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1140,(R Z7047 u71 71),Z1140,Z1140⟩,(R u52 Z2604 52),Z3763⟩,⟨⟨Z497,(R (R (R Z6118 u21 21) u71 71) u85 85),Z497,Z497⟩,⟨(R u27 Z1397 27),Z7196,(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R u121 Z2944 121),(R (R (R Z4789 u8 8) u36 36) u72 72)⟩,⟨⟨Z688,Z6748,Z688,Z688⟩,⟨Z1650,(R (R Z7372 u104 104) u111 111),Z1650,Z1650⟩,Z3268,(R (R Z4894 u8 8) u72 72)⟩,⟨⟨Z918,(R Z6906 u94 94),Z918,Z918⟩,⟨Z2335,Z7556,Z2335,Z2335⟩,Z3434,Z5183⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R Z5768 u36 36),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1212,(R (R Z7074 u71 71) u104 104),Z1212,Z1212⟩,(R (R Z2722 u21 21) u55 55),Z3863⟩,⟨⟨Z565,Z6354,Z565,Z565⟩,⟨Z1457,(R (R Z7224 u21 21) u85 85),Z1457,Z1457⟩,(R u121 Z2981 121),(R (R Z4811 u8 8) u72 72)⟩,⟨⟨(R Z721 u94 94),(R Z6784 u99 99),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R (R (R (R Z1867 u98 98) u99 99) u104 104) u116 116),(R (R (R Z7412 u21 21) u85 85) u94 94),(R (R (R (R Z1867 u98 98) u99 99) u104 104) u116 116),(R (R (R (R Z1867 u98 98) u99 99) u104 104) u116 116)⟩,Z3285,Z5076⟩,⟨⟨(R u27 Z941 27),Z6932,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z2383,(R (R (R Z7599 u21 21) u85 85) u99 99),Z2383,Z2383⟩,Z3538,(R Z5373 u36 36)⟩⟩,⟨⟨⟨Z247,Z5853,Z247,Z247⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R (R (R Z7102 u21 21) u71 71) u85 85) u111 111),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,(R u119 Z2837 119),(R (R Z4747 u8 8) u72 72)⟩,⟨⟨(R u108 Z606 108),Z6490,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1512,(R Z7284 u111 111),Z1512,Z1512⟩,(R u57 Z3112 57),(R (R Z4845 u8 8) u72 72)⟩,⟨⟨(R (R Z775 u71 71) u111 111),(R (R Z6815 u21 21) u85 85),(R (R Z775 u71 71) u111 111),(R (R Z775 u71 71) u111 111)⟩,⟨(R Z2140 u44 44),(R Z7458 u99 99),(R Z2140 u44 44),(R Z2140 u44 44)⟩,Z3312,Z5099⟩,⟨⟨(R u52 Z1002 52),(R (R (R Z6963 u21 21) u85 85) u104 104),(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨Z2450,(R Z7661 u104 104),Z2450,Z2450⟩,Z3633,Z5412⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z5496,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1107,Z7024,Z1107,Z1107⟩,⟨(R u52 (R u34 Z2557 34) 52),(R (R Z7809 u104 104) u111 111),(R u52 (R u34 Z2557 34) 52),(R u52 (R u34 Z2557 34) 52)⟩,Z3718⟩,⟨⟨(R u65 Z450 65),(R (R Z6052 u21 21) u85 85),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1380 91),(R (R Z7175 u21 21) u85 85),(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R (R Z2911 u104 104) u116 116),(R (R Z4776 u8 8) u72 72)⟩,⟨⟨Z676,Z6728,Z676,Z676⟩,⟨(R u91 Z1596 91),(R (R Z7329 u21 21) u85 85),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R Z3208 u94 94),(R (R Z4874 u8 8) u72 72)⟩,⟨⟨(R Z829 u72 72),(R Z6889 u71 71),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u108 Z2268 108),(R Z7507 u111 111),(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3378,Z5165⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5708 u36 36),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1154,(R (R (R Z7055 u21 21) u71 71) u85 85),Z1154,Z1154⟩,(R u52 Z2651 52),Z3811⟩,⟨⟨Z507,(R Z6157 u71 71),Z507,Z507⟩,⟨(R u27 Z1402 27),(R Z7206 u99 99),(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R u57 Z2948 57),(R (R Z4795 u8 8) u72 72)⟩,⟨⟨Z698,(R Z6756 u104 104),Z698,Z698⟩,⟨(R Z1654 u94 94),(R Z7389 u111 111),(R Z1654 u94 94),(R Z1654 u94 94)⟩,Z3272,(R (R Z4900 u8 8) u72 72)⟩,⟨⟨Z923,Z6914,Z923,Z923⟩,⟨Z2348,(R (R (R Z7570 u21 21) u85 85) u104 104),Z2348,Z2348⟩,Z3446,Z5199⟩⟩,⟨⟨⟨Z176,(R Z5776 u36 36),Z176,Z176⟩,⟨Z1232,(R (R (R Z7082 u21 21) u71 71) u85 85),Z1232,Z1232⟩,(R Z2777 u38 38),Z3874⟩,⟨⟨(R Z588 u44 44),(R (R (R Z6406 u21 21) u85 85) u94 94),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R (R Z1498 u85 85) u94 94),(R Z7233 u111 111),(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,(R u57 (R u27 Z3014 27) 57),(R (R Z4827 u8 8) u72 72)⟩,⟨⟨Z726,Z6794,Z726,Z726⟩,⟨(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39),(R (R (R Z7418 u21 21) u85 85) u111 111),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39)⟩,Z3297,Z5081⟩,⟨⟨(R u27 Z954 27),(R Z6938 u104 104),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z2392,(R (R (R (R Z7607 u21 21) u85 85) u104 104) u111 111),Z2392,Z2392⟩,Z3564,(R Z5378 u36 36)⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z5857,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z7115 u71 71),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,(R u119 (R Z2854 u117 117) 119),(R (R Z4755 u8 8) u72 72)⟩,⟨⟨Z612,(R (R Z6570 u99 99) u104 104),Z612,Z612⟩,⟨Z1518,(R Z7299 u104 104),Z1518,Z1518⟩,(R u121 Z3138 121),(R (R (R Z4849 u8 8) u36 36) u72 72)⟩,⟨⟨Z781,Z6826,Z781,Z781⟩,⟨(R u108 Z2156 108),(R Z7465 u104 104),(R u108 Z2156 108),(R u108 Z2156 108)⟩,Z3319,(R Z5128 u36 36)⟩,⟨⟨Z1010,(R (R Z6970 u21 21) u85 85),Z1010,Z1010⟩,⟨(R Z2461 u44 44),Z7675,(R Z2461 u44 44),(R Z2461 u44 44)⟩,Z3641,Z5443⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5459,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1027,(R Z6986 u94 94),Z1027,Z1027⟩,⟨(R (R Z2485 u104 104) u111 111),(R (R Z7770 u99 99) u104 104),(R (R Z2485 u104 104) u111 111),(R (R Z2485 u104 104) u111 111)⟩,Z3663⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z5956,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨Z1331,(R (R (R Z7140 u71 71) u99 99) u111 111),Z1331,Z1331⟩,Z2873,(R (R Z4760 u8 8) u72 72)⟩,⟨⟨Z643,(R Z6607 u104 104),Z643,Z643⟩,⟨(R u27 Z1565 27),(R Z7311 u99 99),(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z3174,(R (R Z4856 u8 8) u72 72)⟩,⟨⟨Z806,(R Z6855 u99 99),Z806,Z806⟩,⟨(R (R Z2222 u99 99) u111 111),(R Z7480 u111 111),(R (R Z2222 u99 99) u111 111),(R (R Z2222 u99 99) u111 111)⟩,Z3337,Z5144⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z5604,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨Z1113,(R Z7038 u71 71),Z1113,Z1113⟩,(R (R Z2588 u98 98) u116 116),Z3746⟩,⟨⟨Z472,Z6078,Z472,Z472⟩,⟨(R u91 Z1385 91),Z7182,(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R u121 Z2933 121),(R (R Z4782 u8 8) u72 72)⟩,⟨⟨Z681,(R Z6736 u71 71),Z681,Z681⟩,⟨Z1622,Z7340,Z1622,Z1622⟩,Z3234,(R (R Z4886 u8 8) u72 72)⟩,⟨⟨Z906,(R Z6898 u71 71),Z906,Z906⟩,⟨(R u108 Z2273 108),(R Z7536 u99 99),(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3386,Z5174⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5739,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1201,(R Z7062 u71 71),Z1201,Z1201⟩,(R u52 Z2660 52),Z3835⟩,⟨⟨(R u27 Z522 27),(R Z6204 u104 104),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1424 91),Z7214,(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u57 Z2956 57),(R (R Z4801 u8 8) u72 72)⟩,⟨⟨Z706,Z6767,Z706,Z706⟩,⟨(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38),(R Z7402 u99 99),(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38)⟩,Z3277,Z5053⟩,⟨⟨Z929,Z6920,Z929,Z929⟩,⟨Z2367,(R (R (R (R Z7579 u21 21) u85 85) u94 94) u99 99),Z2367,Z2367⟩,Z3477,(R Z5317 u36 36)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R Z5786 u36 36),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1245,(R Z7092 u71 71),Z1245,Z1245⟩,Z2794,Z3881⟩,⟨⟨(R u108 Z595 108),(R (R (R Z6420 u21 21) u85 85) u104 104),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1505,(R (R Z7260 u99 99) u111 111),Z1505,Z1505⟩,(R u121 (R u91 Z3041 91) 121),(R (R Z4834 u8 8) u72 72)⟩,⟨⟨Z739,Z6805,Z739,Z739⟩,⟨(R u121 Z2106 121),Z7428,(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3304,Z5086⟩,⟨⟨(R u91 Z977 91),(R Z6948 u94 94),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z2437,(R (R Z7622 u21 21) u85 85),Z2437,Z2437⟩,Z3579,Z5403⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),(R Z5464 u36 36),(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨(R Z1037 u116 116),(R Z7006 u99 99),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u121 Z2516 121),(R Z7784 u99 99),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3691⟩,⟨⟨(R Z326 u39 39),(R Z6030 u71 71),(R Z326 u39 39),(R Z326 u39 39)⟩,⟨(R Z1355 u94 94),(R (R Z7151 u71 71) u104 104),(R Z1355 u94 94),(R Z1355 u94 94)⟩,(R u52 Z2877 52),(R (R Z4764 u8 8) u72 72)⟩,⟨⟨(R (R Z669 u69 69) u109 109),Z6715,(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨(R u91 Z1580 91),Z7317,(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z3186,(R (R (R Z4862 u8 8) u36 36) u72 72)⟩,⟨⟨Z819,(R Z6869 u111 111),Z819,Z819⟩,⟨(R u108 Z2258 108),(R (R (R Z7492 u21 21) u85 85) u99 99),(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3352,(R Z5151 u36 36)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5675,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1133,(R (R Z7042 u71 71) u94 94),Z1133,Z1133⟩,(R (R Z2593 u98 98) u116 116),Z3758⟩,⟨⟨Z484,Z6098,Z484,Z484⟩,⟨(R u91 Z1390 91),(R Z7191 u94 94),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u121 Z2939 121),(R (R Z4786 u8 8) u72 72)⟩,⟨⟨Z685,(R (R Z6743 u71 71) u111 111),Z685,Z685⟩,⟨Z1641,(R (R Z7365 u99 99) u111 111),Z1641,Z1641⟩,Z3264,(R (R Z4891 u8 8) u72 72)⟩,⟨⟨Z911,Z6903,Z911,Z911⟩,⟨(R u37 Z2285 37),(R Z7545 u104 104),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3420,Z5179⟩⟩,⟨⟨⟨(R (R Z139 u71 71) u99 99),(R Z5756 u36 36),(R (R Z139 u71 71) u99 99),(R (R Z139 u71 71) u99 99)⟩,⟨Z1206,(R (R (R Z7069 u21 21) u71 71) u85 85),Z1206,Z1206⟩,(R u52 (R Z2672 u36 36) 52),Z3858⟩,⟨⟨(R u91 Z554 91),(R Z6316 u99 99),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1428 91),(R (R (R Z7219 u21 21) u85 85) u104 104),(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R u121 Z2976 121),(R (R Z4807 u8 8) u72 72)⟩,⟨⟨Z715,Z6779,Z715,Z715⟩,⟨(R (R (R Z1787 u33 33) u36 36) u39 39),Z7408,(R (R (R Z1787 u33 33) u36 36) u39 39),(R (R (R Z1787 u33 33) u36 36) u39 39)⟩,Z3282,Z5067⟩,⟨⟨Z933,Z6926,Z933,Z933⟩,⟨(R Z2378 u109 109),(R (R (R Z7585 u21 21) u85 85) u94 94),(R Z2378 u109 109),(R Z2378 u109 109)⟩,Z3514,Z5346⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z5849,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R Z1252 u72 72),(R (R (R (R Z7098 u21 21) u71 71) u85 85) u99 99),(R Z1252 u72 72),(R Z1252 u72 72)⟩,(R (R Z2802 u102 102) u117 117),(R (R Z4733 u8 8) u72 72)⟩,⟨⟨Z603,(R Z6450 u94 94),Z603,Z603⟩,⟨Z1509,(R Z7269 u104 104),Z1509,Z1509⟩,(R Z3100 u116 116),(R (R (R Z4839 u8 8) u36 36) u72 72)⟩,⟨⟨Z753,(R (R (R Z6810 u21 21) u85 85) u104 104),Z753,Z753⟩,⟨(R u34 Z2126 34),(R Z7441 u94 94),(R u34 Z2126 34),(R u34 Z2126 34)⟩,Z3309,Z5095⟩,⟨⟨Z989,(R (R Z6959 u21 21) u85 85),Z989,Z989⟩,⟨Z2444,(R Z7654 u99 99),Z2444,Z2444⟩,Z3619,Z5409⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5470 u36 36),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1041 u116 116),(R Z7013 u104 104),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u52 (R u34 Z2553 34) 52),(R (R Z7803 u104 104) u111 111),(R u52 (R u34 Z2553 34) 52),(R u52 (R u34 Z2553 34) 52)⟩,Z3708⟩,⟨⟨(R u65 Z437 65),(R (R Z6049 u21 21) u85 85),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u27 Z1377 27),(R (R Z7166 u71 71) u111 111),(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u119 Z2889 119),(R (R Z4768 u8 8) u72 72)⟩,⟨⟨Z673,(R Z6723 u104 104),Z673,Z673⟩,⟨(R u91 Z1590 91),(R (R (R Z7324 u21 21) u85 85) u104 104),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z3201,(R (R (R Z4866 u8 8) u36 36) u72 72)⟩,⟨⟨Z826,(R Z6884 u71 71),Z826,Z826⟩,⟨(R u108 Z2263 108),(R (R Z7498 u21 21) u85 85),(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z3373,(R Z5155 u36 36)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5695,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1143 u85 85) u94 94),(R (R Z7048 u71 71) u111 111),(R (R Z1143 u85 85) u94 94),(R (R Z1143 u85 85) u94 94)⟩,(R (R Z2644 u99 99) u116 116),Z3799⟩,⟨⟨Z499,(R (R Z6126 u71 71) u94 94),Z499,Z499⟩,⟨(R u27 Z1398 27),Z7199,(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R u121 Z2945 121),(R (R Z4792 u8 8) u72 72)⟩,⟨⟨Z689,Z6750,Z689,Z689⟩,⟨Z1651,(R Z7374 u104 104),Z1651,Z1651⟩,Z3269,(R (R Z4895 u8 8) u72 72)⟩,⟨⟨Z920,(R Z6908 u99 99),Z920,Z920⟩,⟨Z2341,(R Z7558 u111 111),Z2341,Z2341⟩,Z3437,Z5184⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R Z5771 u36 36),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1214,(R Z7076 u71 71),Z1214,Z1214⟩,Z2753,Z3866⟩,⟨⟨Z576,Z6390,Z576,Z576⟩,⟨Z1470,(R (R Z7226 u21 21) u85 85),Z1470,Z1470⟩,(R u121 Z2982 121),(R (R Z4812 u8 8) u72 72)⟩,⟨⟨(R Z722 u94 94),(R Z6785 u104 104),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u37 Z1885 37),(R (R (R Z7414 u21 21) u85 85) u99 99),(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z3290,(R Z5078 u36 36)⟩,⟨⟨(R u27 Z945 27),(R (R Z6933 u21 21) u85 85),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z2386,(R (R (R (R Z7600 u21 21) u85 85) u99 99) u111 111),Z2386,Z2386⟩,Z3540,(R Z5375 u36 36)⟩⟩,⟨⟨⟨Z264,Z5854,Z264,Z264⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R (R Z7104 u21 21) u71 71) u85 85),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,(R u119 (R u103 Z2840 103) 119),(R (R Z4749 u8 8) u72 72)⟩,⟨⟨Z608,(R (R Z6499 u94 94) u99 99),Z608,Z608⟩,⟨Z1513,(R Z7286 u111 111),Z1513,Z1513⟩,(R u57 Z3118 57),(R (R Z4846 u8 8) u72 72)⟩,⟨⟨(R (R Z776 u71 71) u111 111),(R Z6821 u104 104),(R (R Z776 u71 71) u111 111),(R (R Z776 u71 71) u111 111)⟩,⟨(R u108 Z2144 108),(R Z7460 u99 99),(R u108 Z2144 108),(R u108 Z2144 108)⟩,Z3314,Z5100⟩,⟨⟨(R u52 Z1005 52),(R (R Z6965 u21 21) u85 85),(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨Z2451,(R (R Z7662 u104 104) u111 111),Z2451,Z2451⟩,Z3635,Z5431⟩⟩⟩,⟨⟨⟨⟨Z35,Z5506,Z35,Z35⟩,⟨Z1109,(R Z7028 u111 111),Z1109,Z1109⟩,⟨(R u34 Z2560 34),(R (R Z7811 u104 104) u111 111),(R u34 Z2560 34),(R u34 Z2560 34)⟩,Z3721⟩,⟨⟨Z455,Z6054,Z455,Z455⟩,⟨(R u91 Z1381 91),Z7176,(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u57 Z2929 57),(R (R Z4777 u8 8) u72 72)⟩,⟨⟨Z677,Z6730,Z677,Z677⟩,⟨(R u91 Z1597 91),(R Z7334 u99 99),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R Z3209 u94 94),(R (R Z4876 u8 8) u72 72)⟩,⟨⟨(R Z852 u21 21),(R (R Z6892 u71 71) u99 99),(R Z852 u21 21),(R Z852 u21 21)⟩,⟨(R u108 Z2269 108),Z7509,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3380,Z5166⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5734,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1170 u21 21) u55 55),(R Z7056 u71 71),(R (R Z1170 u21 21) u55 55),(R (R Z1170 u21 21) u55 55)⟩,(R u52 Z2652 52),Z3813⟩,⟨⟨Z508,(R Z6159 u71 71),Z508,Z508⟩,⟨(R u27 Z1403 27),(R Z7207 u104 104),(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R u57 Z2949 57),(R (R Z4796 u8 8) u72 72)⟩,⟨⟨Z699,Z6758,Z699,Z699⟩,⟨(R Z1655 u94 94),(R Z7391 u111 111),(R Z1655 u94 94),(R Z1655 u94 94)⟩,Z3273,(R (R Z4901 u8 8) u72 72)⟩,⟨⟨Z924,Z6916,Z924,Z924⟩,⟨(R Z2350 u38 38),(R (R Z7572 u21 21) u85 85),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3469,Z5264⟩⟩,⟨⟨⟨Z177,(R Z5779 u36 36),Z177,Z177⟩,⟨Z1236,(R Z7083 u71 71),Z1236,Z1236⟩,(R Z2778 u38 38),Z3875⟩,⟨⟨(R Z589 u44 44),(R (R (R Z6414 u21 21) u85 85) u99 99),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1501,Z7235,Z1501,Z1501⟩,(R u57 (R u27 Z3015 27) 57),(R (R (R Z4828 u8 8) u36 36) u72 72)⟩,⟨⟨Z728,(R Z6795 u94 94),Z728,Z728⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39),(R (R Z7420 u21 21) u85 85),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39)⟩,Z3298,Z5082⟩,⟨⟨(R u91 Z964 91),Z6940,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z2395,(R (R (R Z7609 u21 21) u85 85) u104 104),Z2395,Z2395⟩,Z3570,(R Z5379 u36 36)⟩⟩,⟨⟨⟨(R Z272 u38 38),Z5860,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R (R Z7119 u71 71) u94 94) u99 99),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,Z2859,(R (R Z4756 u8 8) u72 72)⟩,⟨⟨Z618,(R (R Z6572 u99 99) u104 104),Z618,Z618⟩,⟨Z1519,Z7301,Z1519,Z1519⟩,(R u121 Z3144 121),(R (R Z4852 u8 8) u72 72)⟩,⟨⟨Z790,(R (R Z6830 u94 94) u99 99),Z790,Z790⟩,⟨(R Z2168 u98 98),(R Z7467 u104 104),(R Z2168 u98 98),(R Z2168 u98 98)⟩,Z3321,Z5132⟩,⟨⟨Z1016,(R Z6973 u99 99),Z1016,Z1016⟩,⟨(R u108 Z2473 108),(R Z7679 u111 111),(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3642,(R Z5444 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z5460,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1029,(R (R Z7001 u99 99) u104 104),Z1029,Z1029⟩,⟨(R u57 Z2499 57),(R (R (R Z7771 u99 99) u104 104) u111 111),(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3670⟩,⟨⟨(R (R Z298 u69 69) u102 102),(R (R Z5978 u21 21) u85 85),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨Z1347,(R (R Z7144 u71 71) u99 99),Z1347,Z1347⟩,Z2874,(R (R Z4761 u8 8) u72 72)⟩,⟨⟨(R Z665 u69 69),(R Z6620 u104 104),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1570 27),(R Z7312 u104 104),(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z3178,(R (R Z4857 u8 8) u72 72)⟩,⟨⟨Z809,(R Z6857 u104 104),Z809,Z809⟩,⟨(R u108 Z2254 108),(R Z7482 u111 111),(R u108 Z2254 108),(R u108 Z2254 108)⟩,Z3339,Z5147⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5608 u36 36),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1114,(R Z7039 u71 71),Z1114,Z1114⟩,(R (R Z2590 u98 98) u116 116),Z3749⟩,⟨⟨Z475,Z6080,Z475,Z475⟩,⟨(R u91 Z1387 91),Z7185,(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u121 Z2934 121),(R (R Z4783 u8 8) u72 72)⟩,⟨⟨Z682,(R (R Z6737 u71 71) u94 94),Z682,Z682⟩,⟨Z1626,(R Z7347 u94 94),Z1626,Z1626⟩,(R u119 Z3239 119),(R (R Z4887 u8 8) u72 72)⟩,⟨⟨Z907,(R Z6900 u71 71),Z907,Z907⟩,⟨(R u108 Z2274 108),(R Z7540 u104 104),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3390,Z5175⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5748,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1202,(R (R Z7063 u71 71) u111 111),Z1202,Z1202⟩,(R u52 Z2662 52),Z3837⟩,⟨⟨(R u27 Z531 27),(R (R Z6242 u21 21) u85 85),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1425 91),(R (R Z7215 u21 21) u85 85),(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u121 Z2973 121),(R (R Z4802 u8 8) u72 72)⟩,⟨⟨Z708,(R Z6771 u104 104),Z708,Z708⟩,⟨(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),(R Z7403 u104 104),(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38)⟩,Z3278,Z5057⟩,⟨⟨Z930,(R Z6921 u94 94),Z930,Z930⟩,⟨Z2371,(R (R (R (R Z7580 u21 21) u85 85) u94 94) u104 104),Z2371,Z2371⟩,Z3483,Z5321⟩⟩,⟨⟨⟨(R Z190 u72 72),(R Z5787 u36 36),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1248 u72 72),(R Z7094 u71 71),(R Z1248 u72 72),(R Z1248 u72 72)⟩,Z2797,Z3882⟩,⟨⟨Z596,(R (R Z6426 u21 21) u85 85),Z596,Z596⟩,⟨Z1506,(R Z7262 u99 99),Z1506,Z1506⟩,Z3052,(R (R Z4836 u8 8) u72 72)⟩,⟨⟨Z742,(R (R Z6806 u21 21) u85 85),Z742,Z742⟩,⟨(R (R Z2112 u97 97) u109 109),(R Z7429 u111 111),(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,Z3305,Z5090⟩,⟨⟨(R u91 Z979 91),(R Z6951 u104 104),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z2438,(R (R (R Z7624 u21 21) u85 85) u111 111),Z2438,Z2438⟩,Z3589,Z5404⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5467 u36 36),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1038 u116 116),(R Z7008 u99 99),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u121 Z2529 121),(R Z7786 u99 99),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3692⟩,⟨⟨Z406,(R Z6032 u71 71),Z406,Z406⟩,⟨(R Z1356 u94 94),(R (R Z7158 u71 71) u111 111),(R Z1356 u94 94),(R Z1356 u94 94)⟩,(R u52 Z2878 52),(R (R Z4765 u8 8) u72 72)⟩,⟨⟨(R (R Z670 u69 69) u109 109),(R (R Z6718 u21 21) u85 85),(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨(R u91 Z1584 91),Z7319,(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z3192,(R (R (R Z4863 u8 8) u36 36) u72 72)⟩,⟨⟨Z822,Z6871,Z822,Z822⟩,⟨(R u108 Z2259 108),(R (R (R Z7493 u21 21) u85 85) u104 104),(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3353,(R Z5152 u36 36)⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z5677,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨Z1134,(R (R Z7044 u71 71) u99 99),Z1134,Z1134⟩,Z2594,Z3760⟩,⟨⟨Z488,Z6100,Z488,Z488⟩,⟨(R u91 Z1393 91),(R Z7193 u99 99),(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u121 Z2942 121),(R (R Z4787 u8 8) u72 72)⟩,⟨⟨Z686,(R Z6745 u71 71),Z686,Z686⟩,⟨Z1642,(R Z7367 u99 99),Z1642,Z1642⟩,Z3265,(R (R Z4892 u8 8) u72 72)⟩,⟨⟨Z913,(R (R Z6904 u21 21) u85 85),Z913,Z913⟩,⟨(R u37 Z2291 37),(R Z7552 u111 111),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3432,Z5180⟩⟩,⟨⟨⟨Z141,(R Z5757 u36 36),Z141,Z141⟩,⟨Z1208,(R Z7070 u71 71),Z1208,Z1208⟩,(R u37 Z2706 37),Z3860⟩,⟨⟨(R u91 Z555 91),Z6328,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1429 91),(R (R Z7221 u21 21) u85 85),(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R u121 Z2977 121),(R (R Z4809 u8 8) u72 72)⟩,⟨⟨(R Z718 u94 94),(R (R Z6780 u21 21) u85 85),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R (R (R Z1788 u33 33) u36 36) u39 39),Z7410,(R (R (R Z1788 u33 33) u36 36) u39 39),(R (R (R Z1788 u33 33) u36 36) u39 39)⟩,Z3283,Z5070⟩,⟨⟨Z934,Z6929,Z934,Z934⟩,⟨(R (R Z2379 u102 102) u109 109),(R (R (R Z7587 u21 21) u85 85) u94 94),(R (R Z2379 u102 102) u109 109),(R (R Z2379 u102 102) u109 109)⟩,Z3527,Z5354⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z5850,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R Z1253 u72 72),(R (R (R (R Z7099 u21 21) u71 71) u85 85) u104 104),(R Z1253 u72 72),(R Z1253 u72 72)⟩,(R (R Z2803 u102 102) u117 117),(R (R Z4734 u8 8) u72 72)⟩,⟨⟨(R u108 Z604 108),(R Z6460 u99 99),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1510,(R Z7278 u111 111),Z1510,Z1510⟩,(R u57 Z3106 57),(R (R Z4842 u8 8) u72 72)⟩,⟨⟨(R (R Z772 u71 71) u111 111),(R (R Z6812 u21 21) u85 85),(R (R Z772 u71 71) u111 111),(R (R Z772 u71 71) u111 111)⟩,⟨(R u34 Z2134 34),(R (R Z7453 u99 99) u104 104),(R u34 Z2134 34),(R u34 Z2134 34)⟩,Z3310,Z5096⟩,⟨⟨(R u52 Z996 52),(R (R (R Z6960 u21 21) u85 85) u94 94),(R u52 Z996 52),(R u52 Z996 52)⟩,⟨Z2445,(R (R Z7655 u99 99) u111 111),Z2445,Z2445⟩,Z3620,Z5410⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5490,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1095,(R Z7015 u104 104),Z1095,Z1095⟩,⟨(R u52 Z2554 52),(R Z7805 u104 104),(R u52 Z2554 52),(R u52 Z2554 52)⟩,Z3713⟩,⟨⟨(R u65 Z441 65),(R (R Z6050 u21 21) u85 85),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1378 91),(R Z7171 u71 71),(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R u119 Z2894 119),(R (R Z4772 u8 8) u72 72)⟩,⟨⟨Z674,Z6725,Z674,Z674⟩,⟨(R u91 Z1591 91),(R (R Z7326 u21 21) u85 85),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R Z3206 u94 94),(R (R (R Z4867 u8 8) u36 36) u72 72)⟩,⟨⟨(R Z827 u72 72),(R Z6887 u71 71),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u108 Z2266 108),(R Z7504 u104 104),(R u108 Z2266 108),(R u108 Z2266 108)⟩,Z3375,Z5159⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5696,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1145 u85 85) u94 94),(R Z7050 u71 71),(R (R Z1145 u85 85) u94 94),(R (R Z1145 u85 85) u94 94)⟩,(R u52 Z2648 52),Z3805⟩,⟨⟨Z501,(R (R Z6137 u71 71) u104 104),Z501,Z501⟩,⟨(R u27 Z1400 27),(R (R Z7202 u21 21) u85 85),(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2946,(R (R Z4793 u8 8) u72 72)⟩,⟨⟨Z690,(R (R Z6751 u21 21) u85 85),Z690,Z690⟩,⟨Z1652,(R Z7383 u111 111),Z1652,Z1652⟩,Z3270,(R (R Z4898 u8 8) u72 72)⟩,⟨⟨Z921,(R Z6909 u104 104),Z921,Z921⟩,⟨Z2342,(R (R (R Z7567 u21 21) u85 85) u94 94),Z2342,Z2342⟩,Z3441,Z5187⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R Z5774 u36 36),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R Z1225 u8 8),(R (R Z7077 u71 71) u111 111),(R Z1225 u8 8),(R Z1225 u8 8)⟩,Z2755,Z3868⟩,⟨⟨Z579,Z6392,Z579,Z579⟩,⟨(R (R Z1494 u85 85) u94 94),(R Z7229 u99 99),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,(R u57 (R u27 Z3003 27) 57),(R (R Z4822 u8 8) u72 72)⟩,⟨⟨(R Z723 u94 94),Z6790,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R (R (R u37 (R Z1888 u33 33) 37) u38 38) u39 39),(R (R (R Z7415 u21 21) u85 85) u104 104),(R (R (R u37 (R Z1888 u33 33) 37) u38 38) u39 39),(R (R (R u37 (R Z1888 u33 33) 37) u38 38) u39 39)⟩,Z3291,Z5079⟩,⟨⟨(R u27 Z947 27),Z6934,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨Z2388,(R (R (R Z7602 u21 21) u85 85) u99 99),Z2388,Z2388⟩,Z3546,(R Z5376 u36 36)⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z5855,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z7112 u71 71),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,(R u119 (R u103 Z2849 103) 119),(R (R Z4752 u8 8) u72 72)⟩,⟨⟨(R u108 Z609 108),(R (R Z6500 u94 94) u99 99),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1514,(R (R Z7294 u21 21) u85 85),Z1514,Z1514⟩,(R u57 Z3123 57),(R (R Z4847 u8 8) u72 72)⟩,⟨⟨Z777,Z6823,Z777,Z777⟩,⟨Z2150,(R Z7462 u104 104),Z2150,Z2150⟩,Z3315,(R Z5105 u36 36)⟩,⟨⟨(R u52 Z1007 52),(R (R (R Z6966 u21 21) u85 85) u111 111),(R u52 Z1007 52),(R u52 Z1007 52)⟩,⟨Z2455,(R Z7664 u104 104),Z2455,Z2455⟩,Z3637,Z5432⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5548 u36 36),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1110,(R Z7030 u111 111),Z1110,Z1110⟩,⟨(R u34 Z2561 34),(R Z7816 u104 104),(R u34 Z2561 34),(R u34 Z2561 34)⟩,Z3722⟩,⟨⟨Z459,(R Z6060 u94 94),Z459,Z459⟩,⟨(R u91 Z1382 91),(R Z7177 u94 94),(R u91 Z1382 91),(R u91 Z1382 91)⟩,(R u121 Z2930 121),(R (R Z4778 u8 8) u72 72)⟩,⟨⟨Z678,(R Z6731 u71 71),Z678,Z678⟩,⟨Z1606,(R Z7335 u104 104),Z1606,Z1606⟩,(R Z3210 u94 94),(R (R Z4882 u8 8) u72 72)⟩,⟨⟨(R u65 Z859 65),(R (R Z6893 u71 71) u104 104),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u108 Z2270 108),(R Z7516 u94 94),(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3382,Z5169⟩⟩,⟨⟨⟨Z88,Z5735,Z88,Z88⟩,⟨(R u119 Z1181 119),(R (R Z7057 u71 71) u94 94),(R u119 Z1181 119),(R u119 Z1181 119)⟩,(R u52 Z2654 52),Z3816⟩,⟨⟨Z509,(R Z6160 u71 71),Z509,Z509⟩,⟨(R u91 Z1421 91),Z7209,(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u57 Z2952 57),(R (R Z4797 u8 8) u72 72)⟩,⟨⟨Z701,(R Z6759 u111 111),Z701,Z701⟩,⟨(R Z1656 u94 94),(R (R Z7398 u21 21) u85 85),(R Z1656 u94 94),(R Z1656 u94 94)⟩,Z3274,(R (R Z4902 u8 8) u72 72)⟩,⟨⟨Z925,Z6917,Z925,Z925⟩,⟨(R Z2351 u38 38),(R (R (R Z7573 u21 21) u85 85) u111 111),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3470,Z5282⟩⟩,⟨⟨⟨Z181,(R Z5780 u36 36),Z181,Z181⟩,⟨Z1238,(R (R Z7087 u71 71) u104 104),Z1238,Z1238⟩,(R Z2779 u38 38),Z3876⟩,⟨⟨(R Z590 u44 44),(R (R (R Z6417 u21 21) u85 85) u104 104),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1502,(R Z7242 u94 94),Z1502,Z1502⟩,(R u121 (R u91 Z3029 91) 121),(R (R Z4829 u8 8) u72 72)⟩,⟨⟨Z729,(R Z6798 u104 104),Z729,Z729⟩,⟨(R (R (R Z2035 u8 8) u38 38) u39 39),(R (R Z7422 u21 21) u85 85),(R (R (R Z2035 u8 8) u38 38) u39 39),(R (R (R Z2035 u8 8) u38 38) u39 39)⟩,Z3299,Z5083⟩,⟨⟨(R u91 Z967 91),Z6943,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z2401,(R (R (R Z7611 u21 21) u85 85) u104 104),Z2401,Z2401⟩,Z3572,(R Z5380 u36 36)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z5862,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z7122 u71 71) u94 94),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,(R u52 Z2870 52),(R (R Z4757 u8 8) u72 72)⟩,⟨⟨Z621,(R Z6580 u99 99),Z621,Z621⟩,⟨Z1520,Z7304,Z1520,Z1520⟩,Z3158,(R (R Z4853 u8 8) u72 72)⟩,⟨⟨(R Z799 u8 8),(R Z6833 u94 94),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z2170,(R Z7474 u111 111),Z2170,Z2170⟩,Z3322,Z5135⟩,⟨⟨Z1018,(R Z6977 u111 111),Z1018,Z1018⟩,⟨(R u108 Z2474 108),(R (R Z7699 u94 94) u99 99),(R u108 Z2474 108),(R u108 Z2474 108)⟩,Z3644,Z5451⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19288 ok19288)
