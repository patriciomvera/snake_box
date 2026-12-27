import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s14440 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 15972810764) (lf 155655) (lf 155655)) (lf 96716463925156082222497824) (lf 2007251) (lf 139651399680126)) (node (node (lf 33537319477261) (lf 129753110380576) (lf 33537319477261) (lf 33537319477261)) (lf 119861130461395) (lf 115457101795695841518534718) (lf 7986446344)) (node (node (lf 15637881001) (lf 9445777909713082318918) (lf 15637881001) (lf 15637881001)) (lf 53332690051105) (lf 3178785) (lf 140749501890640)) (node (lf 1564839) (lf 1958123) (lf 3473779) (lf 140746078945288))) (node (node (node (lf 1441937) (lf 990876586591076372) (lf 1441937) (lf 1441937)) (lf 12027736546106338197510) (lf 16712114357) (lf 7084324429206577840156)) (node (node (lf 86441664369572614550798358) (lf 1044931877553176624) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 6376104027) (lf 70927023808577) (lf 1466380)) (node (node (lf 1433647) (lf 1153052355081388112) (lf 1433647) (lf 1433647)) (lf 6778806307) (lf 3522871) (lf 84664140267528)) (node (lf 12953526441) (lf 139104396091565) (lf 16107307075) (lf 122052099080204))) (node (node (node (lf 117658348617879) (lf 655380) (lf 117658348617879) (lf 117658348617879)) (lf 1794253) (lf 9445854497302812360888) (lf 131954818482216)) (node (node (lf 106113677893785) (lf 15838576700) (lf 106113677893785) (lf 106113677893785)) (lf 12839492372788973043740) (lf 9482770506747171700928) (lf 135805256138772)) (node (lf 35737416605737) (lf 108203214782563847118798918) (lf 3178833) (lf 5368872968)) (node (lf 33539064438813) (lf 140203907735787) (lf 109962438246440) (lf 891809487940616204))) (node (node (node (lf 981886983952629915) (lf 990876586591354906) (lf 981886983952629915) (lf 981886983952629915)) (lf 778319) (lf 2072701) (lf 131956832010342)) (node (node (lf 2751782947) (lf 15972810820) (lf 2751782947) (lf 2751782947)) (lf 52232909938719) (lf 3195149) (lf 127550328700979)) (node (lf 417827) (lf 136904835915945) (lf 3391845) (lf 108856349261832)) (node (lf 4228243487) (lf 132507192107241) (lf 1135006071808557108) (lf 127550328700940)))) (node (node (node (node (lf 188423) (lf 1062970465587003404) (lf 188423) (lf 188423)) (lf 1153027620231119024) (lf 2056419) (lf 1117019161089736806)) (node (node (lf 51129237020685) (lf 8781641058972081029152) (lf 51129237020685) (lf 51129237020685)) (lf 14765695186) (lf 140204578824415) (lf 5369126920)) (node (node (lf 15704998060) (lf 15838576720) (lf 15704998060) (lf 15704998060)) (lf 70925010313297) (lf 3375401) (lf 14898937907)) (node (lf 2023575) (lf 59930565189677) (lf 3408249) (lf 1071977664975962120))) (node (node (node (lf 46730922074131) (lf 1044923081459761172) (lf 46730922074131) (lf 46730922074131)) (lf 126458200129735) (lf 991351) (lf 7084387479601361141788)) (node (node (lf 122606218076311) (lf 129754184122416) (lf 122606218076311) (lf 122606218076311)) (lf 14967087323) (lf 70926620958785) (lf 127551335628812)) (node (node (lf 7449468967) (lf 140752253354076) (lf 7449468967) (lf 7449468967)) (lf 59930162520133) (lf 3440961) (lf 4563501064)) (node (lf 16711622825) (lf 9298240007368016167116) (lf 711654512695427100) (lf 792718200033984524))) (node (node (node (lf 31338296188937) (lf 140746078945300) (lf 31338296188937) (lf 31338296188937)) (lf 1925339) (lf 8523849851) (lf 954873083708735532)) (node (node (lf 123708011454621) (lf 1071984262045827132) (lf 123708011454621) (lf 123708011454621)) (lf 139103322218701) (lf 3162371) (lf 12013797408)) (node (lf 97318524493969) (lf 128108608643271) (lf 3342673) (lf 127550328307720)) (node (lf 35738221977629) (lf 140203907735727) (lf 837764098355052588) (lf 1062946276330831884))) (node (node (node (lf 18143888236557) (lf 96767761055776) (lf 18143888236557) (lf 18143888236557)) (lf 16040845519) (lf 70926889361469) (lf 1135039062526099552)) (node (node (lf 11745435815) (lf 1153043558988234820) (lf 11745435815) (lf 11745435815)) (lf 123710025097375) (lf 3326221) (lf 1112516664597741638)) (node (lf 11363716799950966136882) (lf 9150666052579048063176) (lf 3408231) (lf 130849266171912)) (node (lf 12953575583) (lf 132507192074417) (lf 109964048859200) (lf 13288128524)))) (node (node (node (node (lf 145138219294726) (lf 1062971565098647564) (lf 145138219294726) (lf 145138219294726)) (lf 565315) (lf 8389599349) (lf 1135043455203901560)) (node (node (lf 14765236378) (lf 11811651632) (lf 14765236378) (lf 14765236378)) (lf 12618104422856248672278) (lf 9445881521099733975230) (lf 127555362160648)) (node (node (lf 59927477755949) (lf 1044956066809086032) (lf 59927477755949) (lf 59927477755949)) (lf 141302345490653) (lf 3457327) (lf 15972810803)) (node (lf 4362543145) (lf 1639378441399517228) (lf 3506553) (lf 84664140333068))) (node (node (node (lf 10182981059645553156114) (lf 491540) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 15570903238) (lf 2040055) (lf 1117002669220626460)) (node (node (lf 1318945) (lf 108856349327420) (lf 1318945) (lf 1318945)) (lf 14967070931) (lf 141304359002361) (lf 87968916439060)) (node (node (lf 131403519221927) (lf 140753058660456) (lf 131403519221927) (lf 131403519221927)) (lf 15638241507) (lf 3195205) (lf 122052099014664)) (node (lf 1126004372998078618) (lf 9298226494919463764140) (lf 864776900026302492) (lf 990876586591076364))) (node (node (node (lf 12349284502) (lf 15972810772) (lf 12349284502) (lf 12349284502)) (lf 1695823) (lf 17114833147) (lf 131954818678848)) (node (node (lf 8265006124671624741008) (lf 655428) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 9298167940976811344076) (lf 3514795) (lf 12013928496)) (node (lf 132503030849681) (lf 9076870068535266394310) (lf 3539287) (lf 891797393312530440)) (node (lf 33538661785629) (lf 140203773452463) (lf 1135001673762045996) (lf 491532))) (node (node (node (lf 33537051025429) (lf 10737975328) (lf 33537051025429) (lf 33537051025429)) (lf 22549241934) (lf 139105067180253) (lf 1144052859924365436)) (node (node (lf 26940786663433) (lf 1044943972181082182) (lf 26940786663433) (lf 26940786663433)) (lf 8265145767599913156766) (lf 3326223) (lf 1466448)) (node (lf 93696104730989123072213014) (lf 7449976939) (lf 3195245) (lf 13288128520)) (node (lf 17114325179) (lf 141303419314353) (lf 1144019868133081152) (lf 655372)))) (node (node (node (node (lf 148439304486918) (lf 84666422083604) (lf 148439304486918) (lf 148439304486918)) (lf 1459221260487139394) (lf 7852564565) (lf 900818891721572376)) (node (node (lf 2214846487) (lf 8117459201921619902512) (lf 2214846487) (lf 2214846487)) (lf 122609976533143) (lf 70927023841401) (lf 12012978188)) (node (node (lf 1450157) (lf 1062977062656868432) (lf 1450157) (lf 1450157)) (lf 123709958095008) (lf 3391797) (lf 1071984262649856104)) (node (lf 8120639529) (lf 139104396091621) (lf 3539325) (lf 4563566604))) (node (node (node (lf 5838725143) (lf 557076) (lf 5838725143) (lf 5838725143)) (lf 876623) (lf 113643749955258445950943288) (lf 1080990364875931676)) (node (node (lf 53328528777241) (lf 655420) (lf 53328528777241) (lf 53328528777241)) (lf 16846119067) (lf 141304358969537) (lf 417812)) (node (lf 1450033) (lf 1099008067021611234) (lf 3162439) (lf 140746078388232)) (node (lf 68723839311931) (lf 13503584176538450182222) (lf 774706006990356510) (lf 990879885126008844))) (node (node (node (lf 120409073885339) (lf 1044957166320730132) (lf 120409073885339) (lf 120409073885339)) (lf 663631) (lf 17114816747) (lf 1144046259633373248)) (node (node (lf 15369412777) (lf 14764703812) (lf 15369412777) (lf 15369412777)) (lf 9298154428528259072156) (lf 3211529) (lf 974908)) (node (lf 8855234388183685070992) (lf 66527500755045) (lf 3342685) (lf 10737680392)) (node (lf 95509714830349899919622172) (lf 8855513644349823500462) (lf 837768496401563700) (lf 5369266188))) (node (node (node (lf 51131384569883) (lf 999887084515360800) (lf 51131384569883) (lf 51131384569883)) (lf 5839167571) (lf 1153060609606975708) (lf 3422715912)) (node (node (lf 89464347826477860678582280) (lf 8560280150977884684358) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 9371950412022486253726) (lf 3522841) (lf 127555362160720)) (node (lf 2023609) (lf 16040960235) (lf 3285391) (lf 655368)) (node (lf 35738221944865) (lf 811091) (lf 126457260146790) (lf 14764703756))))) (node (node (node (node (node (lf 1161964990027153414) (lf 17180917772) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 96718788228421268288241696) (lf 2007219) (lf 131956428898400)) (node (node (lf 51129505521677) (lf 130852622024736) (lf 51129505521677) (lf 51129505521677)) (lf 1744981) (lf 141304358985967) (lf 16576380936)) (node (node (lf 1044936280432255142) (lf 14764703824) (lf 1044936280432255142) (lf 1044936280432255142)) (lf 70925010329681) (lf 3211553) (lf 140746079264848)) (node (lf 1564823) (lf 1925347) (lf 3539315) (lf 14764703752))) (node (node (node (lf 11812470929) (lf 87964957016084) (lf 11812470929) (lf 11812470929)) (lf 127008023109831) (lf 16980549861) (lf 6862999529118679597084)) (node (node (lf 88521357615255) (lf 1071953475720052784) (lf 88521357615255) (lf 88521357615255)) (lf 6241869907) (lf 70927023611969) (lf 974860)) (node (node (lf 3288719399) (lf 122060555403356) (lf 3288719399) (lf 3288719399)) (lf 15504023779) (lf 3309885) (lf 87963077804040)) (node (lf 12953526425) (lf 132507057627309) (lf 711652313672171544) (lf 127550328307724))) (node (node (node (lf 1253401) (lf 120952453726228) (lf 1253401) (lf 1253401)) (lf 1925325) (lf 1153058410315284664) (lf 6862999537914772619308)) (node (node (lf 123705863938201) (lf 17180917820) (lf 123705863938201) (lf 123705863938201)) (lf 12839492374438441811996) (lf 9482770506746634698944) (lf 792718200235491354)) (node (lf 1369121227842879528) (lf 108203214782563847118798886) (lf 3211601) (lf 163848)) (node (lf 68723570860077) (lf 140203907735783) (lf 131952670801960) (lf 11811553292))) (node (node (node (lf 119859250954395) (lf 10335420442) (lf 119859250954395) (lf 119859250954395)) (lf 909391) (lf 70926889607277) (lf 136355549610104)) (node (node (lf 3154452519) (lf 1044956066809086020) (lf 3154452519) (lf 3154452519)) (lf 105785658228184424664121374) (lf 3244301) (lf 127551335628868)) (node (lf 417811) (lf 128108608430249) (lf 3457381) (lf 491528)) (node (lf 8523341855) (lf 141303419363565) (lf 864793392700719162) (lf 129749620391948)))) (node (node (node (node (lf 319495) (lf 1071977664975962124) (lf 319495) (lf 319495)) (lf 1153027620231119008) (lf 1859763) (lf 136355549151352)) (node (node (lf 51131384569877) (lf 9445723845626832846880) (lf 51131384569877) (lf 51131384569877)) (lf 16376365269) (lf 140203773386943) (lf 12013142024)) (node (node (lf 15704998062) (lf 15972810832) (lf 15704998062) (lf 15704998062)) (lf 53332555735073) (lf 3408169) (lf 15838576691)) (node (lf 9076653869361316282518) (lf 68726792429613) (lf 3424633) (lf 1071978764487606280))) (node (node (node (lf 46731190542357) (lf 96762392346644) (lf 46731190542357) (lf 46731190542357)) (lf 126458200178887) (lf 1040503) (lf 954873082634993692)) (node (node (lf 999887088878043286) (lf 130853695766576) (lf 999887088878043286) (lf 999887088878043286)) (lf 14832853203) (lf 14167680482238421270592) (lf 135805256138764)) (node (node (lf 7449600047) (lf 129757271130206) (lf 7449600047) (lf 7449600047)) (lf 59930430971973) (lf 3522881) (lf 108856348868616)) (node (lf 16711622809) (lf 9298240007368016167084) (lf 774704907478728732) (lf 84666422083596))) (node (node (node (lf 10330428900450345598996) (lf 14764703764) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 128657491869900) (lf 8389615707) (lf 7084387492795500675124)) (node (node (lf 7084274890716363292816) (lf 13288128580) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 123709890863261) (lf 3227907) (lf 1071944680231256096)) (node (lf 132503030849705) (lf 131407277777095) (lf 3359063) (lf 130849265844232)) (node (lf 68723839311925) (lf 132507191861423) (lf 864785696119324716) (lf 1071953475719790604))) (node (node (node (lf 33537319477275) (lf 10737909792) (lf 33537319477275) (lf 33537319477275)) (lf 130856783569094) (lf 68726792364093) (lf 1144046261780856928)) (node (node (lf 15503532199) (lf 1071984262045827140) (lf 15503532199) (lf 15503532199)) (lf 140202833862815) (lf 3162383) (lf 1153030364848504883)) (node (lf 134152768102578) (lf 9150666052579048063144) (lf 3424615) (lf 108856349327368)) (node (lf 17114341567) (lf 141303419363505) (lf 131954281414720) (lf 1044943972181000204)))) (node (node (node (node (lf 17985404941) (lf 1153043558988234764) (lf 17985404941) (lf 17985404941)) (lf 581699) (lf 8121131109) (lf 1144050654458658936)) (node (node (lf 1302559) (lf 891809487940780080) (lf 1302559) (lf 1302559)) (lf 122609976631495) (lf 9445881518900173848766) (lf 135805256138760)) (node (node (lf 59926672416781) (lf 1071977664975962192) (lf 59926672416781) (lf 59926672416781)) (lf 123710025212065) (lf 3522863) (lf 15973376110)) (node (lf 4362543129) (lf 1639378441399468076) (lf 3187075) (lf 87963077869580))) (node (node (node (lf 1237015) (lf 120952453562388) (lf 1237015) (lf 1237015)) (lf 15570903238) (lf 2089207) (lf 1144024266984898588)) (node (node (lf 18144022470681) (lf 557116) (lf 18144022470681) (lf 18144022470681)) (lf 16846151899) (lf 141304359002337) (lf 96765009592340)) (node (node (lf 16040452263) (lf 130857722298476) (lf 16040452263) (lf 16040452263)) (lf 15906676963) (lf 3227973) (lf 127550328242184)) (node (lf 35738222026805) (lf 9298240007367613317292) (lf 1116978479159509020) (lf 792721498568917004))) (node (node (node (lf 12349341849) (lf 17180917780) (lf 12349341849) (lf 12349341849)) (lf 5436465223) (lf 16980599019) (lf 1080987068756918336)) (node (node (lf 1306097771362959395) (lf 127550328799300) (lf 1306097771362959395) (lf 1306097771362959395)) (lf 8265136760400524181660) (lf 3547567) (lf 990888681219186736)) (node (lf 106114751733905) (lf 9076870068535266394278) (lf 3178845) (lf 999883785980035080)) (node (lf 68723570810925) (lf 140203773255855) (lf 109962840899630) (lf 120952453562380))) (node (node (node (lf 51129237069845) (lf 108862389141536) (lf 51129237069845) (lf 51129237069845)) (lf 184724396580942) (lf 141304224719085) (lf 3422650376)) (node (node (lf 31339370061833) (lf 1153030364848586822) (lf 31339370061833) (lf 31339370061833)) (lf 9371954918371161194654) (lf 3227925) (lf 974928)) (node (lf 1564857) (lf 8255283307) (lf 3244397) (lf 1044943972181000200)) (node (lf 17114325167) (lf 1153054011731804336) (lf 116561655496788) (lf 127550328799244)))) (node (node (node (node (lf 148439304617990) (lf 84666958954516) (lf 148439304617990) (lf 148439304617990)) (lf 1630279) (lf 7852564533) (lf 1080956280014962716)) (node (node (lf 4228128799) (lf 8560181059691454447664) (lf 4228128799) (lf 4228128799)) (lf 1108007568553951382) (lf 70927023841377) (lf 12013043724)) (node (node (lf 15906250925) (lf 1071984262045827152) (lf 15906250925) (lf 15906250925)) (lf 1153045214564941984) (lf 3522869) (lf 1112519965414375528)) (node (lf 12953526453) (lf 132507057823949) (lf 3383707) (lf 5368872972))) (node (node (node (lf 10671562903) (lf 122052099473428) (lf 10671562903) (lf 10671562903)) (lf 876635) (lf 13872528070710259515448) (lf 1117024659453181980)) (node (node (lf 10625756967207516225564) (lf 14764703804) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 53332555767837) (lf 141304358772929) (lf 974868)) (node (lf 26941189365801) (lf 1892455) (lf 3227975) (lf 84664140333064)) (node (lf 33539064504365) (lf 13503516619794991923246) (lf 1008893187614048286) (lf 1044923081459761164))) (node (node (node (lf 120409073901723) (lf 1153049056546455572) (lf 120409073901723) (lf 120409073901723)) (lf 7449731143) (lf 17114816731) (lf 131955624050772)) (node (node (lf 1876137) (lf 14898937924) (lf 1876137) (lf 1876137)) (lf 9298167940976408625308) (lf 3227913) (lf 127550328635443)) (node (lf 8855301943827497320592) (lf 57731273498665) (lf 3162463) (lf 999887084514967560)) (node (lf 4362592315) (lf 9372026984762365821102) (lf 864790094165835828) (lf 557068))) (node (node (node (lf 18143888187405) (lf 1153009474127659040) (lf 18143888187405) (lf 18143888187405)) (lf 6107603027) (lf 1139548161054703836) (lf 84665818103816)) (node (node (lf 11879653543) (lf 9445723866517553774662) (lf 11879653543) (lf 11879653543)) (lf 1843297) (lf 3162395) (lf 127551335628880)) (node (lf 1564851) (lf 15906726115) (lf 3309935) (lf 120952453726216)) (node (lf 70922862567473) (lf 111830139851395718072385586) (lf 16107765904) (lf 14898937868))))) (node (node (node (node (node (lf 73735) (lf 999920069864292364) (lf 73735) (lf 73735)) (lf 141300197630113) (lf 2056439) (lf 1117015862554853472)) (node (node (lf 51131384602653) (lf 8191345248612301635616) (lf 51131384602653) (lf 51131384602653)) (lf 64327672045637) (lf 141304358887647) (lf 12013043720)) (node (node (lf 12483674284) (lf 14898937936) (lf 12483674284) (lf 12483674284)) (lf 53332689952801) (lf 3326241) (lf 140754065293392)) (node (lf 2023615) (lf 2056427) (lf 3252619) (lf 15838576648))) (node (node (node (lf 11812470929) (lf 87966299193364) (lf 11812470929) (lf 11812470929)) (lf 117661570236615) (lf 16980549845) (lf 7084360458003596869660)) (node (node (lf 122606352326811) (lf 120958090969136) (lf 122606352326811) (lf 122606352326811)) (lf 6241869851) (lf 70926889590849) (lf 120952453488652)) (node (node (lf 4228259887) (lf 127558113624156) (lf 4228259887) (lf 4228259887)) (lf 128658297356515) (lf 3350935) (lf 96760244568072)) (node (lf 16711688377) (lf 139104127590605) (lf 864774701003046936) (lf 129749619998732))) (node (node (node (lf 18143619751945) (lf 122052099571732) (lf 18143619751945) (lf 18143619751945)) (lf 1794255) (lf 1121531563521933496) (lf 7084360466799689891884)) (node (node (lf 106113677893777) (lf 1044956066809086012) (lf 106113677893777) (lf 106113677893777)) (lf 139103322218715) (lf 9482770504547611443392) (lf 12013748250)) (node (lf 1369129474381430828) (lf 108203214755541699262988326) (lf 3244369) (lf 120952453234696)) (node (lf 68723570860061) (lf 132507192058031) (lf 1134999474738790440) (lf 990888681219162124))) (node (node (node (lf 119859250970779) (lf 120956614574106) (lf 119859250970779) (lf 119859250970779)) (lf 14966972615) (lf 70926889492573) (lf 138554572865660)) (node (node (lf 6912548903) (lf 1153042459476590660) (lf 6912548903) (lf 6912548903)) (lf 140202833862875) (lf 3260685) (lf 135805256138820)) (node (lf 1482931) (lf 136904835899561) (lf 3539301) (lf 120952453562376)) (node (lf 12953575611) (lf 132507192107185) (lf 109963646206010) (lf 130849266237452)))) (node (node (node (node (lf 581639) (lf 1153042459476590604) (lf 581639) (lf 581639)) (lf 1153027620231053472) (lf 9224480056518695862450) (lf 138554572406908)) (node (node (lf 51131384569869) (lf 9445732852826087604256) (lf 51131384569869) (lf 51131384569869)) (lf 1761367) (lf 9445881521099734106334) (lf 417800)) (node (node (lf 1417261) (lf 17180917840) (lf 1417261) (lf 1417261)) (lf 70925010313249) (lf 3457321) (lf 15839158380)) (node (lf 4362543157) (lf 1639378441399517284) (lf 3449251) (lf 1071984262045827080))) (node (node (node (lf 46732801155093) (lf 11811553300) (lf 46732801155093) (lf 46732801155093)) (lf 15570903238) (lf 974951) (lf 1008916278163537948)) (node (node (lf 999903581619609754) (lf 140749300564016) (lf 999903581619609754) (lf 999903581619609754)) (lf 16846135515) (lf 14167680482238152835136) (lf 130853897093132)) (node (node (lf 11142328850567662002214) (lf 130856782774366) (lf 11142328850567662002214) (lf 11142328850567662002214)) (lf 64328745918533) (lf 3547567) (lf 98312)) (node (lf 1531963) (lf 8855504637150434525356) (lf 810733704497758236) (lf 84666958954508))) (node (node (node (lf 101165808427158) (lf 14898937876) (lf 101165808427158) (lf 101165808427158)) (lf 15906611405) (lf 8389615675) (lf 954873084245606452)) (node (node (lf 8264866511433774596240) (lf 1044943972181000260) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 139103322218653) (lf 3252619) (lf 891809487940640816)) (node (lf 106114751783057) (lf 131407143526599) (lf 3424599) (lf 140746078453768)) (node (lf 35738221912093) (lf 140203773485231) (lf 109962706681900) (lf 4563894284))) (node (node (node (lf 51129505521691) (lf 990879885126238240) (lf 51129505521691) (lf 51129505521691)) (lf 184724396580942) (lf 114852675792889672658419772) (lf 1135043461646352504)) (node (node (lf 15503581351) (lf 1153049056546455620) (lf 15503581351) (lf 15503581351)) (lf 140202699612375) (lf 3211535) (lf 1153030364848906310)) (node (lf 974905) (lf 9150666052578913616040) (lf 3457383) (lf 557064)) (node (lf 12819325103) (lf 132507057856689) (lf 1116998270368809024) (lf 1062958370958917644)))) (node (node (node (node (lf 17985536013) (lf 1153049056546455564) (lf 17985536013) (lf 17985536013)) (lf 178126521409602) (lf 8121131061) (lf 1144052853481914492)) (node (node (lf 2214846491) (lf 11811717168) (lf 2214846491) (lf 2214846491)) (lf 122609976631447) (lf 9408965512754617893054) (lf 140754065293320)) (node (node (lf 59927477723149) (lf 1153042459476590672) (lf 59927477723149) (lf 59927477723149)) (lf 141302345474209) (lf 3211569) (lf 15972884590)) (node (lf 8120705081) (lf 139104396091627) (lf 3219847) (lf 96760244633612))) (node (node (node (lf 2080579607) (lf 127550328635412) (lf 2080579607) (lf 2080579607)) (lf 1900745) (lf 2023655) (lf 9150593952646429409308)) (node (node (lf 53328528793629) (lf 127550328700988) (lf 53328528793629) (lf 53328528793629)) (lf 14967070875) (lf 141304359002305) (lf 7986446356)) (node (node (lf 16040583343) (lf 8560289170271767347292) (lf 16040583343) (lf 16040583343)) (lf 15906709733) (lf 3260741) (lf 129749619933192)) (node (lf 35738222026797) (lf 1957999) (lf 1134992877669023772) (lf 87964957016076))) (node (node (node (lf 10404224882845128286226) (lf 1044956066809085972) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 6376005711) (lf 16980599003) (lf 1117024661869101120)) (node (node (lf 12148121769) (lf 130849266335812) (lf 12148121769) (lf 12148121769)) (lf 9298167940976811344028) (lf 3383707) (lf 108859637678140)) (node (lf 7084346957107568115856) (lf 9076843046387410583718) (lf 3195229) (lf 1071941381091704840)) (node (lf 68723570810909) (lf 9372026984762366017742) (lf 131953073455150) (lf 127550328635404))) (node (node (node (lf 33537051025421) (lf 10738073632) (lf 33537051025421) (lf 33537051025421)) (lf 22549364817) (lf 141304224653533) (lf 12012584968)) (node (node (lf 57727649128457) (lf 127556637229126) (lf 57727649128457) (lf 57727649128457)) (lf 9371954918371161129118) (lf 3375385) (lf 120952453726259)) (node (lf 1515687) (lf 7449960547) (lf 3309933) (lf 1071965570347876360)) (node (lf 17114325151) (lf 1153054011597586608) (lf 123158725263456) (lf 130849266335756)))) (node (node (node (node (lf 148439304618014) (lf 84667764260884) (lf 148439304618014) (lf 148439304618014)) (lf 12027736550504854511682) (lf 16980582645) (lf 6641602571436743295004)) (node (node (lf 6375612447) (lf 8781541988576371720240) (lf 6375612447) (lf 6375612447)) (lf 1108007568553853078) (lf 70927023841345) (lf 12013142028)) (node (node (lf 1941677) (lf 1153049056546455632) (lf 1941677) (lf 1941677)) (lf 140752589668512) (lf 3359031) (lf 1153057309863182440)) (node (lf 12416622761) (lf 132507057823917) (lf 3539327) (lf 163852))) (node (node (node (lf 14429659287) (lf 127550328700948) (lf 14429659287) (lf 14429659287)) (lf 1486246157188972610) (lf 13872496543863466164280) (lf 9372062967922403770396)) (node (node (lf 123705863954577) (lf 14898937916) (lf 123705863954577) (lf 123705863954577)) (lf 12839492374438441861204) (lf 141304224751841) (lf 120954265763860)) (node (lf 35737416622125) (lf 61029942616135) (lf 3162443) (lf 87963077869576)) (node (lf 33539064504349) (lf 13503584176538449985582) (lf 131951999713310) (lf 1071944679626637324))) (node (node (node (lf 102265185861787) (lf 87971265249306) (lf 102265185861787) (lf 102265185861787)) (lf 647239) (lf 17114816699) (lf 131956429357152)) (node (node (lf 1876149) (lf 15570108484) (lf 1876149) (lf 1876149)) (lf 1826911) (lf 3326217) (lf 127551335628860)) (node (lf 8855301943827363070096) (lf 66527500754985) (lf 3318163) (lf 11811553288)) (node (lf 4362592303) (lf 9372026984762097385646) (lf 109963243552820) (lf 120952453627916))) (node (node (node (lf 33537319477269) (lf 120957017227296) (lf 33537319477269) (lf 33537319477269)) (lf 14430150867) (lf 2089087) (lf 96760446189576)) (node (node (lf 15637749927) (lf 8560289158177139441734) (lf 15637749927) (lf 15637749927)) (lf 53332690051153) (lf 3195163) (lf 135805256138832)) (node (lf 1466535) (lf 1941739) (lf 3482023) (lf 127550328799240)) (node (lf 70922862567457) (lf 2056437) (lf 136352864796792) (lf 15570108428))))) (node (node (node (node (node (lf 4764803079) (lf 1044956066809085964) (lf 4764803079) (lf 4764803079)) (lf 869299194036617376) (lf 2023603) (lf 131956831551590)) (node (node (lf 33537050976269) (lf 8560280130087163756576) (lf 33537050976269) (lf 33537050976269)) (lf 51132995510293) (lf 141304358887615) (lf 108856349188104)) (node (node (lf 15704899756) (lf 15570108496) (lf 15704899756) (lf 15704899756)) (lf 70925010329633) (lf 3457315) (lf 14764703795)) (node (lf 1368215) (lf 1941613) (lf 3375481) (lf 15972810760))) (node (node (node (lf 1812111379) (lf 990879885126008852) (lf 1812111379) (lf 1812111379)) (lf 126457663258823) (lf 16980549813) (lf 900818891990007836)) (node (node (lf 122608365609119) (lf 122057602613296) (lf 122608365609119) (lf 122608365609119)) (lf 6376087579) (lf 70926889394241) (lf 127555362160652)) (node (node (lf 7449485359) (lf 129757136912476) (lf 7449485359) (lf 7449485359)) (lf 1876069) (lf 3408193) (lf 4026630152)) (node (lf 12416524441) (lf 139104127590573) (lf 109961364504600) (lf 140746078453772))) (node (node (node (lf 31337759285257) (lf 127550328799252) (lf 31337759285257) (lf 31337759285257)) (lf 1925327) (lf 1153058410315186360) (lf 7084387488397454164012)) (node (node (lf 123705863938193) (lf 1071977664975962172) (lf 123705863938193) (lf 123705863938193)) (lf 139103322218709) (lf 9482761497348356702400) (lf 990890334647713818)) (node (lf 106114751783081) (lf 131407277777123) (lf 3293521) (lf 122052099080200)) (node (lf 35738221977645) (lf 140203907735759) (lf 810742500590780460) (lf 999895880608120844))) (node (node (node (lf 1286173) (lf 7305703374689027883040) (lf 1286173) (lf 1286173)) (lf 16040714439) (lf 70926889492541) (lf 1117024664016584800)) (node (node (lf 6912598055) (lf 1044957166320730180) (lf 6912598055) (lf 6912598055)) (lf 140202833862863) (lf 3293453) (lf 1044943972181000243)) (node (lf 1532083) (lf 136905372803273) (lf 3359079) (lf 127550328635400)) (node (lf 12953575599) (lf 141303419363561) (lf 1135009370343440442) (lf 140746078846988)))) (node (node (node (node (lf 145137145552902) (lf 1044957166320730124) (lf 145137145552902) (lf 145137145552902)) (lf 1153027619828400288) (lf 2007157) (lf 139654084034686)) (node (node (lf 121506840682651) (lf 8781695102167609573408) (lf 121506840682651) (lf 121506840682651)) (lf 52232641470535) (lf 9445881521099734106302) (lf 1466376)) (node (node (lf 33538393350157) (lf 999920069864292432) (lf 33538393350157) (lf 33538393350157)) (lf 70925010214945) (lf 3391789) (lf 15838666860)) (node (lf 8120639541) (lf 1639370194860933164) (lf 3473785) (lf 1153052355081388040))) (node (node (node (lf 46732801187861) (lf 4563894292) (lf 46732801187861) (lf 46732801187861)) (lf 1646790) (lf 974935) (lf 131954818383900)) (node (node (lf 999903581619609750) (lf 8781650074967428808752) (lf 999903581619609750) (lf 999903581619609750)) (lf 14832853147) (lf 14167680481138641207360) (lf 140749501890572)) (node (node (lf 16040468655) (lf 140752387571806) (lf 16040468655) (lf 16040468655)) (lf 13134604257418583777378) (lf 3178821) (lf 120952453169160)) (node (lf 16845856923) (lf 9298240007368015970476) (lf 837755302262030364) (lf 10334978060))) (node (node (node (lf 10738671766) (lf 15838576660) (lf 10738671766) (lf 10738671766)) (lf 15839494349) (lf 8523833435) (lf 954873085050912832)) (node (node (lf 8265006124671624773776) (lf 1153030364848504900) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 139103053717661) (lf 3326211) (lf 98418102501424)) (node (lf 132504104607919) (lf 131407143297191) (lf 3473751) (lf 84666422083592)) (node (lf 68723839311917) (lf 140203773452495) (lf 131952939237420) (lf 108856349261836))) (node (node (node (lf 15944730714125) (lf 1071944679626866720) (lf 15944730714125) (lf 15944730714125)) (lf 184724396580942) (lf 141304224768237) (lf 1144050660901109880)) (node (node (lf 1384489) (lf 13288210502) (lf 1384489) (lf 1384489)) (lf 140202699579599) (lf 3244303) (lf 655411)) (node (lf 974887) (lf 1925227) (lf 3539303) (lf 127550328700936)) (node (lf 12819325087) (lf 141303419347121) (lf 1135012668878323776) (lf 1153030364848504844)))) (node (node (node (node (lf 147337511141389) (lf 1071986461069115404) (lf 147337511141389) (lf 147337511141389)) (lf 178127595151426) (lf 8389566517) (lf 900805697581842456)) (node (node (lf 52229017165851) (lf 891809488611885104) (lf 52229017165851) (lf 52229017165851)) (lf 118211661586583) (lf 2105473) (lf 98418102239244)) (node (node (lf 1351139265865973805) (lf 1153043558988234832) (lf 1351139265865973805) (lf 1351139265865973805)) (lf 140752589668572) (lf 3309873) (lf 999920075568562268)) (node (lf 3825541145) (lf 139104127639781) (lf 3416479) (lf 4026695692))) (node (node (node (lf 5838675991) (lf 5369266196) (lf 5838675991) (lf 5838675991)) (lf 745551) (lf 2023639) (lf 9371954881531346681884)) (node (node (lf 53328528793625) (lf 990900775847247932) (lf 53328528793625) (lf 53328528793625)) (lf 14698569883) (lf 141304358969569) (lf 5369126932)) (node (node (lf 1071961176731410598) (lf 9445732885811436437596) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 16443613413) (lf 3342661) (lf 130849265778696)) (node (lf 35738222026781) (lf 61030076833839) (lf 1144000076923781148) (lf 10737680396))) (node (node (node (lf 10404368998033204142098) (lf 1153042459476590612) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 7449747535) (lf 16980598971) (lf 1135039060378615872)) (node (node (lf 1482921) (lf 140746078945348) (lf 1482921) (lf 1482921)) (lf 9298167940976811278492) (lf 3178761) (lf 491571)) (node (lf 8855301943827497320616) (lf 1908841) (lf 3277149) (lf 87964957016072)) (node (lf 68723570745373) (lf 9372026984762366017710) (lf 1135002773273673774) (lf 130849266171916))) (node (node (node (lf 51129237069837) (lf 990879885126402080) (lf 51129237069837) (lf 51129237069837)) (lf 1728595) (lf 139104664527069) (lf 7986053128)) (node (node (lf 10920940896786848227366) (lf 129755660517446) (lf 10920940896786848227366) (lf 10920940896786848227366)) (lf 9371954918370892693662) (lf 3490073) (lf 127550328799283)) (node (lf 1515671) (lf 8255299691) (lf 3342701) (lf 1153030364848504840)) (node (lf 1581121) (lf 974947) (lf 125357748519012) (lf 140746078945292)))) (node (node (node (node (lf 1310865) (lf 10334978068) (lf 1310865) (lf 1310865)) (lf 12027664488512300269574) (lf 16712114405) (lf 6862963500321660567580)) (node (node (lf 6375596059) (lf 11811815472) (lf 6375596059) (lf 6375596059)) (lf 1794139) (lf 70927023808609) (lf 417804)) (node (node (lf 15906250925) (lf 1071986461069115472) (lf 15906250925) (lf 15906250925)) (lf 6913040483) (lf 3473719) (lf 1342275592)) (node (lf 16711622837) (lf 139104396091597) (lf 3309953) (lf 120952453234700))) (node (node (node (lf 14429708439) (lf 140746078846996) (lf 14429708439) (lf 14429708439)) (lf 1695949) (lf 1153058410315284712) (lf 1144046257351671838)) (node (node (lf 123708011454623) (lf 15570108476) (lf 123708011454623) (lf 123708011454623)) (lf 12839492374438441861148) (lf 141304224751809) (lf 127551335628820)) (node (lf 35737416622121) (lf 57731273252903) (lf 3195211) (lf 4026695688)) (node (lf 68723570860085) (lf 13503584176538181550126) (lf 1134993977180651550) (lf 96761587040268))) (node (node (node (lf 119857371906203) (lf 10335256602) (lf 119857371906203) (lf 119857371906203)) (lf 7449862223) (lf 16846119099) (lf 131956697792612)) (node (node (lf 125356406571176) (lf 15838576708) (lf 125356406571176) (lf 125356406571176)) (lf 53332690001951) (lf 3178765) (lf 12013142084)) (node (lf 434227) (lf 66527500738601) (lf 3375461) (lf 1062946276330831880)) (node (lf 4362592287) (lf 9372022478413690945710) (lf 131953476108340) (lf 122052099473420))) (node (node (node (lf 51129505521685) (lf 122056528871456) (lf 51129505521685) (lf 51129505521685)) (lf 14698602707) (lf 70927023726687) (lf 4026949640)) (node (node (lf 15637815465) (lf 9445732873716808532038) (lf 15637815465) (lf 15637815465)) (lf 70925010329693) (lf 3440927) (lf 140746078945331)) (node (lf 1466519) (lf 16040943843) (lf 3391859) (lf 130849266335752)) (node (lf 70922862469153) (lf 2007267) (lf 138551888052348) (lf 15838576652))))))
set_option maxRecDepth 524288 in
private def p14440 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xf62500c2610b2d27fe08d83ac92730de413383e1127127f61bc89c493f7275c00d49f9928627de4eb866c8a570884295866c855b0ab4157858c93eb04844f9c37d0236041a4f8c2b7081915a62b4853f065d27be23b89a9049525d6037897493db24ec00949df86f2047c4ef49eb81120a1c41a49e9823a0eb24f3c4730819279614382148abb07c422e84928a0f0cbc2ae850693c712c423c49e1847e091c1d6456d8ada05c24efc3e50759274613189d093bb0de41f083ac93b713a400949d98a7214ba4ebc121088927560f6858c884b109423c41b188be06c24e9c9430031034e19480d2929f09a44a749d1800a25422adc55b0ad1273e09089c6939b022400b49cb872208ec15f49b7850e08624ccc33d0441264e1c0898584ce24e61a583d88b3f001400c434782260052198c331068e0c922cbc0050035034e06981708b2b049c3364593813e25dc2c2c0010031160e1b881270779160600284df1286006a2bec253136515c61298270899b084426642f584d20bd22b1c42d130915862168938868b10b41a24341885a0d021a1c42d0685085610882148433084410c42178422085a148c42f052109e62178278887710a421d4439885210e221ec429087912062158480843b084c10e422184260882296c3590cc505a60af8168843f084c10f452584d22662289c52d0a2513e629684f88007149400144f18a4a13c211ec5950479034e2be80d28abb15f42b1455b8b2e15c229fc5970ac1143e2cb850e8a7b15742cf45238aba148a265c585099514ee2c2853a899f164c26744c98b26132228fc5930ab50fee2c183fa8a0f16041fd423d8a7e08f2267c53d047905c628f817081a7141c0694003899e000a265c4cb00051326264800292d3084419589b68cdb09744a340eb886a03aa1b2c4330cd906a60d4836492c310d44b441ab886206aa24ac43112c1111e2188446891b10cc246449388661252247c433091d11062188440887f10c421f44438866124a20dc431088505ae0b2816a86ab10d41aa4351886a0d4214dc41b05350d4e21a8352807b10dc01e429d886e0a72203c4071325111608e844493930a0c16949c78232041a4e2c267049526a615689a88af715742bd49c38232037a4e0c457021126fe26c84ed001e00640218093019926f61b883bc9377004400781970b1d26e613482a906260bc22b3c56701ed26de10b89b58ae60e3a26ec52509b926ce4d782709363023c10749af8a8626b6270801293230e044c849ab8202062a4d4c2ab081914860b8852d0a4113f62ca84fc92771364270c59509c107fe0ff88c28af3059c49d45578aae15e429a49a78242265a4d2c45b092115fe23583908a2b14540a241ef83d215fc05741b182ce07bc0d8458d82ce06c22bfc177040d07660fd81d88ad716342b545718afe0fea266c32b099913ce2b885950a8500c6018858509e515362c6854c8a0b15242928504932b02944ca42f589160bd24d1c48507b5268617f82be933f0ad403244e98a4a13a22aac5950aa926761c0824a93370aa417a49998552121418882f484eb0c3c13a49978702042a4cac2b500bd263e11c898e932705f42058352932304bc083498f802a263649f83909317248c185887e9313095412b892c92bf03d44af45178aba145a4aac24d12a9261e03d8012930b039449c4575861609d217bc55d0ae90bce17b824505e50f1e123824905e10f061e383c10495259e21981f112cd1246219849089d7003c275859309ad260e2988542930300544bfc26f12fb13a4292854892f707ac10444db8b0a136a4bcc5950ae1252e218894a92ef0a9c04f805692eb009c02b49738f620052298c5950a61252627d84de906b004c10a87b189d2149429b452b8a76161427745278a5614b42cc40eb81d60d52100c527040113de21881a909ed0d9621883650881166e21884f68b2307cc1ec458f81ee05c44a485088b17023441a451b81161ec2269c4d30a35161e2198451091914760b2819b084e05aa0ccc171087a14742cd858681f3066421480f88a5314a42c6858a8307071c0c1450d884611e2268c4d10b2103e607c843d0a1a15f42c7458982ca066c0b54183833210a40af8415087a05a4056c5190b1102ae0558183015925c627085950a05206640c8077106525be213847892db153c2b6c57d0ad925ae2188421033e11024b4c32306a914662cb851892cf117424844d589aa14740b844f5809605c44a484f489ef107422044d189a213da337c1670866117420645678ace166c284454b8b36152a336c451091d11161be8106841f0abc02f405388621112027c05302ee013a106c20f02e6083232ac6550cda127433741a7834e040a2b9c5730a67161429949658342040c4b1c1810411111e0d28446851710c40d4844685130a24200828a8a2315f428841ab8356111a222c1ab0889258620f843e92bf00544aec1430a2b13842ca851492b704bc1ec495984220cac10b44cd802a138c2668533042d255e2bc855692ab0df41254953856210324a8c1270035253e15a824a929b001c008494b883a110a29cc5930a7125262cd851c928f003400d494589be250e2c984ea89f7164c27d494189fa1654276493f8aea1574273427984f20a4249ec43501d6062a49dc1f108ba06c214dc18d02be071c0b4403d807a0a6a49cc31f0685) (q (ReplayFast.packedGroup 6 0x18561ad8a98887b063c21e456386b6158a20fc9b5042d0e0e1be8a7e86ff0e0c192433186fe0cc20d4c41f0351184e12383ae89af184c2f884a50c29132e4fb827080631bd43848031049a1ae436b87070422058c0b084450242135c265810f002a137c27084c90a86001433d82af13fa1c4452a868889971b0c33e82af000a255412884ca89af08440b181610d0e1b34373800501ea132426b80108deb04741be8031049a1ae419a844514fe27741d881ed08ee04dc0ba80fd0da705ac06f40318d721b5c01886d3021e0054270854314ea1bd235cc445089a048438882630dae084426580050d1229542a184e105d61ae24fbc983042d132e0b18161099613bc00d47098422058c0b0800d099613bc4fb47078e0e01d436b47078026137c2c98a450e1200c45568706948b08445228005001a1a1a556c265144d2aae086832707612976157808f05ad1ade0f381368d1b0dc41dd4679850616662cc82148577150c54d403180620224108816302c219e4264852f0a82085415d861f0d6d19e6002868c806308445228031000a19e2522c16302c2291400945918b220f52018c16302be297414380309423284452e4031811200c427149c9842a27240094549842220d2001c2590422058c0b0800504e2000c2a44a3f800e003a516c25315291ec63d889cc867b0cf43034a2b84ca092a26ec52f0a6e250c26e8a5e937f00144df495b801e0784071803513751d96162824a8c330df4515443984aa10e2294c00514410f7607a83dd12b100be0178618846f08dc137452787020fa44ad41b184b228fc51e405b80b606c221cc30504dd1056130801887bb28b429b435184ca09a41a843d787ba091c1eb40ad882a02b421c43d38112021c3b243cd879a0f4c125444d825e14a2101c2df152106560ca841103721134101852708d9105620a8168929712fc0d2894a93db07cc22149d384b2274c009420b800a27b40084191864e285a02bc19100ad07a60f4820a92f7067c0b544b984ba0e520c8c237003105160d284b912f5050e0a1819102892a9612c800501ea2a92542c94315091876130861c9547001c5518570948329041364aa98012026400c432386460d42553c259000a2a961388aa394760042550c0a300bd2a7e19b833308192a764bf8a5c95370bf412a8272949b09045264a9981ca2a5e18f8344946b150c2a085450a6214e426d8a35042d299612b827285e30974178437786e20ddc2834a058b3225621cac00d128614e4502801a80db0a94036805686e70c7c19583730ab61582178c539128600345328019051a0bc216cc24d04920e5416c4a95800e08824e4c06713912a4e089898e93b70cd41d54559857e276c2ac42d185520c441684a91807209e2547c97d0ae12a36002825909be138c4a184db00360064008800f006a0784071819709e92a2e0028259148f291c007464b92fe004a0ccc35f01e20662323c00504b213ae275859e8c8b01a40094643927e09c2310c25d14c9187e12c826e8c3b027c2cf42eb810e004a0fac2eb03ea110a0e4c1cd03a2070432541bd839206dc30e81b30c4106de0e481b7037a19120e4c61f0c860724323456f845e17ea289c5130add2a264c1826e950f096400d418b800a13ac00d4133826604d40c54a858a8209c22c9c4fb128609842c94a8380262a06270854314e929fe08e810894fb14cc2a28a748b33260c1384439882a10e2269c4d30b3118e61ae863892e725cc10a4a7b8492091453cc43508660f5253bc005002129d612c827094e700144d04977928225da538c6410cbe0d7c33144cf86e2095c26749d3800a274c26f42f181260bc2537c58500ad29b651e854314d714c44f24a698542095411e42db801a088216ac2d504820b6a533c9570585263623f82e2802f263400b4a65801a087a531c46b058129861be810894bf00142cb80190022003c0f080350276038c4dd4a5d8112004a20dc007043d0ece221848d02e60ff420d43ab8756090c1d94a5b81da0d4a4b4c18706a9114e2298455049514a61c089c6887b105421e443b83ca16320efc1df094a065421d8529040508e64ac89690a6608e42a282709343096413884f10035143e22884908a170a844d0411781ee045c287850a94b30aa452bc2690495295612b827094a715c4278866c94a3001c4ccc999149f24fc2b8456b83ea124a1fcc56b0a9a0d0c1fc82908a7f03dc29f832e949b09241d64a4b811e0abc169453f8a7e142a524c0830025291e51d826e948b132c2714a4384b228fc13744f189e21522520c4cf0a8128fe2a089430b3d28f6185826e947713742a44a35946a0882168c47505a124fe29d8544871f0e3c49f8014947315c451bc97d002928d61ad894c94670c4416b4a31856a02ba516c4dd002127664ec821685670acc5164a2f801a097400c4951824e007222ec26312a110e60c7843883e311740f8848e945b0e141254a2b849a0eb2514c371071d289e1548954944b01ec4f68a149333096c4cc4551809214842a84a238a2204b2510c261013a006250fc37d02360fb41d64a1d803225140094a1b86f2253a50cc005001d285e5068012942b01140074a138702253a508c7b1136d282e505866c941f0c5416b4a0d8f62085a505c4ed09c20052504c02700de25da503c3ef08ea0eba502c22102420cec1ec4a0392c2) (ReplayFast.packedGroup 6 0x1b6426e416d87da03fc19a886d0d9902e610586bb108200c4346816d04b202e41c486b1104613620b6c73d07121d1205cc2590d7a209c05c84d8822f151435a84db02da05bc08b8a768d7702c43468841006220c43a186bb1096023454680128d1b0fb412683351051082e105868d009a2422346c04d14ea150c27082eb1181011e37f8005008e29da070ca17106a004c27184db09be1064070420b809a213a070c00504162864023c029008e0382340c5310c3f00ac10a45f193821a2227ac197000a165c00c80e309e9142e08d83ae89f313e4025432188d2142a070c0e1064214fa1a2c015068a2a3227ac03503c213d22ebc47f0be113ae02688c089b326b426c40b984b202cc13780b5816a02e427545c5849a20a22b9c9430b2d147613182a7013e2632101c2db0c4228bc33680e70ac225b410144cd83d60f6a1cac82511710e2e12e826907290e262ba897d14910bde03d80810e7d04be0978996809b013417b895a809b0bdc026890685ef013417b8389099a0e241bb844d0f190e2608a80f90ecd0bde02682f7099a0ddc102844d111e0d1600a84e10a86137c4a182590dfe167c05b861e85ef0134226871881f30964502404d81f21de407c8205003e01345598005002a138c26d801101de139c17b878107e21a0207cc04d040a007c1a28ab506ae04e408680ff02b2055453a85430a62085c193832d0716037c28e85d70bfe17141b380e301f218421a2cab504b20134102801f06ae043407f815907d229d400185430a8e15042a280b30a6215ec4a184db042e297c1c483b90d9502ce12c85430a821514270894309b6004c2cf80b3143101360268779009a04841a2801509be250c2cb8263025e242a1a2cab3009b15cc0268377025e1e1a026c12106ae04540978344807700ec0264573824229ca28cc68d0af6151c52a438d8ae60e32100c51904010dfe4ab82c086930d241bf4205840a1bea14cc2990455081610281150db60cac10b85330a8a29d445c46db822a1134464826311721b6c36e8a750a8215144a184db14be1d9a1c6c37107191dfe04388c48b17162c42a46f79186021c42d44eb800a13aa1f5c93714a908161f582048d6b15042a2894309b6297a26cc4d909da297a1f5cab304b204541ab8a750a8615042a284e10a62250c26d8013042a1d8c0018a1914be00ac35a4205802a13842a18357040a04e437b844d14ea0faa37bcab50ded1a061ab813907d22ad41f588b908ce1a043bf83908f63021c04688568f0304640ac477d8e821ec43bd471582320422381c50f07b51bee1028ab50df51bfe00a893b14311bee48686f78ef222e42338681802a263c27384df05ee250c4e7839087d71e0437f8703124226ec00a42058d021c5410283eb12b604e437b877d0df6246c4dd8ab3002926ee131800509be138c4a184db0032006c4dd800e840b1c54340820492b72acc266420595661334102477f86e211343bf4205956608143be8015000a137c271894309b60044077844d1236098c558801a8d031c542268681022a096450287670e3309645028a750006150c2a385410a8a14c42bd894309b6085c52f838907721c62340c715089a096450281390d011c460e585c68d03005427184db09be250c12c83770e221e3438c80050b2e00644ad80108cff240c143884080cb0ae4032434584b20844340867f0ed20dc413889a10a86151c005800d0a6208f42bd8215042e09ec34689bd065a0ca41a2855b889e156a38ac715156e04543b14ab78e2a1de455ac259110d2ace08a88b88e2b11341f882050e2a045455a88b88e2b001407f83f106ae081409c801509be138c4a184db001e0044559825906ee1c5255ac10d14e604840ab80ef154d273e1b789cf0b2d26ee01a81e1025226ea38ac0190b2e1c4401a81e101c61c544dd4ab39216098c2cb8ab1824204640ab452784ce0d2c29349c989c214c44e443b9885610b41dc47898e960a1c3c44aaf80de004a54cc115112129fe4d78a5494cf09544434a6388ce22e2522c10f0226230251bc10f118101860478060946b0a1c1508a62802f02242328016805300a40074a33855e01924aec95d068d1a3612b868c86ef095c443437586ea0dda1c2c385020d27fe0b3899685eb0c4c15482f493ef0f241e8836a93e30444235839289e713cc1c949cb83ce0822022c0451081096e1b8825b0479159e23089ca8ac707ac22140498ac60394024856693d7299c29a434f869e08aa1fdc52104f60fea4eac0f10685272e1548a32936b0dc41c84569822211ac04289ca805300a4264435b86b60d0e18f8569068526ae11a85fa854b0a94267422d845a17ea20fc371083d260e182898a8aff04442bf4937899e150207ec0fd135501861578060911307f405d48258102021c412486d81be14740ae4241848209241d742d9849a0eac16c83b0904721b40468089104521b64368087104d21be437808d11111cee03a80870e75223612b82530ee91ec63d889e4910f28dc138482986fa27fa384c2fd06122232383c887011220a2309c23f0c251bd612d841a8daf001c51a46cd87da276a361c16700c51ae6182830f126d0ae615c89f08d1304244ea81068d0f27dc2b8467d842e07264c18a9a832b12940ca41b7839206da208c2531479077e20881de815b063c056467b842227aa16dc25d05b5))) (q (ReplayFast.packedGroup 6 0xc46188863d094618d2188c4a1095218da0dbc311036d0ce600283dc85af09a41f189a285930b243b242398962143a0d5c1a50881067e0f589a482d3105c0e5816882fb067c1ae4165884225ea029c1ab00a61074261414b85ae161c1d7410585420bf42ac405d928a105200dc05d003604340be405d803604340b2810507d20fc407f86c501be0c9c0a5805d0d5a1a6c3578699042e119c1c6414b8d3a013436f41058d76006c086840b0806059c0b28339020a037a097c5810029006e00d869d025e059c0b281190db61c540a586c506de0e3c06f41058296041200dc6c5003604bc11c8327083e18e211cc12f0c761b1402e869b04721a9a31dc16501fe270a31cc05d0d350e3e193838e8bcf179c00a401b80361c4a2f3c93b129904be00d86f10da204bc55a8674825f1b2412c88870d59006e0b3801b0d3a19d44d38a7280371b14097801b0bce1be435e895f0d15179e00d812f02ce18e43488347000a179c26f4639825e2a94347412f825e1b3c55a869680370fa41f3801a8bcf250c31c401b8d8a179c367869d0e021a2c00a800509be250c00d8a631525006e0b389a70035179e2f386a08c73269c54345e782ce265c090868f002a137c4a186d8836717840d985e68b93001412c82711342160c553854101c6065c4a186710032142426ac1e1006a1352176c2ed134912460f5849088b7116c4a945af84ca08c22c1c2590dfd14b6143881e8a3714b432f44d98b0621f21bdc8c3117a0c0c45c430986f60c221a7c267069d0d7621086d280e7146c039835d01121362039c51b00e50716044882e838716ac2d781c30b6907060e285e7038217420e2c1d7038a1722296c52d0cc1146e31c851b0f2201e43cf451b80e2146a31cc08706b9186e30d86390c7511ee22b844508f513ae3e884eb11651d9e044857c8e9315c449f86208c530a9c31445a38702168a3a1c00d13311cf64a28a208e330df408e8383075a0ebc19b83330be2115c20682b704951a265068014875310fc24a841d075115d612c809508b300644a185410ae90b5e22c848c836f09341548475036e0b5c14180670a91133e074813688bf117c344406d84b201b42ba417f899e05fa384c00d0871185e50489410c39068e00381a2805f185c015802e8c2f185c01686268ce3038c09d80f68caf12c42c346558cae1954338865888732884278843880f7020c03d88328caf11f432b4625849a18922c1c0b11305076e1858708832b076c0ca432584c6160a17ac3330649029e05382f48d9b047c3664199885206621b9c32d06e51c5e4b880128d7f094c35f85948407250c29c82028e1b024c4d8452b801a121413483db07aa048419d852a8e0f04844c9434d84b227ea036c54300da1502192c34d06491bfe1388a3b1431068e1298a46819f0f542c889a4819b098c4a84051819a033c0d180508caf195432b8671894219c232bc4990cad19c625286708df7051c0d089ca8c5325d44a48aae8c4b11d45074623811628d22d1c26907be0f6424283f4856b0ad4515406d89fa250c03642d189be250c4e889ba809f013c2d141bd814a26c203bc077002506de12682d0836b06f40db86290c4606d43124629838e06ec31440738fa61e5c03987aa86f70dec49482fd121917be24c85ee86f70bfc1818902861324bc482830912450c961bd83248dbb1b7438387ba8dbb1b74403807b10a91b7603f80830f450b9e17382e50495105600284148d0b293c516405d94ea15044a1825900ba1b1410286db0242165c34246db82ce1b0a36cc2590b2d1b2e08f80ff066a037a364ca5509e22742363c379049a2962362c5e30e191af609089fe8bc7059c1c145db82ce29820dfc25314d905f60be817b02ce04140848381026d01a62ed85e3037e17ba02ec6c900ba0254350806913a61a3a05ac25901662a0413780b50025017636286a100ba019c36584df09c2250c2a1868f04b200144e98a2101261b1c51e86bc8d97019c00946c782ce28ca361c11902091afe4a18541147905fe2a08a64825f059c097405d82f605fc0b3805d14621b0a35ec1670d8e267c38b46bb82ce046c53046b9849a27f235ac2af0d850b0e04282c28d63150c52a4301922a0c0448b468d93b2106a152c2a50a810aee53482ba8cc7001c2b88a3b1429190652887fc8b7b150c2a284e10a62136c0098215005628fa0fac60f03ea16f2161c46b05851716034801309c2150c21c4585861e09ca123c247047e281a26ec31d0cd51366037886086bb206403a808d1041038627085310026085c10a806701c10c3618586b885ef0c34487416f85ee05bc39e42d98cc619841ae864082db1cec3a7806f0e7d045e143892680db02542c2806c808f011c105890704b200c455a8a750a86138408b82eb117d045e3a486bf0d690386193828305b102e608f816c808f02e410583ed002a138c2998217064e038402385c50ef9011e07080b9002a138c299821712e601341088139008e2102070c0b91569011e20c801509c6136c02384de8173082c05c83ed009a04e433d81171172021c50b80e1064e17143bd4117822e02e20b7c2f7010e1d5a08bc67b041605bc3c18031009a04e408b80e18422038208bc2590cf604340268139010e045c52a8991118d05be0b78a83010e1d8a0b7c20b049a09641f68031150620a40438327042e) (q (ReplayFast.packedGroup 6 0x1dfc50b407780ee1e8c3f0880f050e26dc17e823680ef02b44738077107902b6508821703922162032c397074a0e644e28a7b00c901de044810480cb0e5c1d2827f138a115454f4053897e06aa017c03f01ba0e9c14480af129600bc45c805300c719fc46840538c9219340e3864e805f0e641cb8335074a02bc032894b00a600fc14480dd08c20c9c03182170a6e14cc274854500ee212c1cc83a5072e0374032803f051202bc4a5833508c2014c0318327042e14dc27485330a8a01dc056802f00ce004c3fc40ad807e0a241cc865a80ef02b403b865a80c7236441c82890fb602243b381051196236c15a809100c502be01f828901b60e6416c80af0cb602fc41c88d9070e1b141998335072e0e9423087db01121d9c08288cb11b60d441258353044902fe01f8397074a0c9c10b85370a6613a42a280bf109601de3ce807714aa14b454d8851129e213205fc287064e085c29b84e9007e1fe417588ba815f0a244688903108202b6143865a807f0ccc1cc80db02ce02b405782d9066a0e5c1d2843508460c9c1d3803f0bb626a4125835104a211c423a80bf05060b3c3178181031208642978943036a060c45c839500ea021c3a0881d000a1c3400c41838306230c0438852836b22f4043884c831306240da8183117a021c41d41b59172021c41b41899186021c41f418188e211d41d3839901b6059c05680af05b210d41998423074a0cd401f85db13520e5c1258351017e0b3c0c087d90fbe1f9c0c1c3030cb906061cc80db02ce02b405782d9086a00fc1998335072e0e941d38423064e176c4d482d3050608642978539030227140da418186761fc43968a2d0fd102be056803f02ce11c423a8065066a0e5c1d283a7064e02bc1548a590496094413281810bb62a7c4838183059e07cc0c487e1116a021c41e418385a60a04033828d0376285c2be88cc815f02bc21a8333072e0e941d384230306092c107c5db1351060e0c180af06660cd413381b594b611120c1c0af015a00fc0b3847500ca0ccc19a839707320c9c1aa832307b609440c1818983121ff2057c0ad007e059c238847500ca0cd41cb83a5074e0e6419380af036a092c1ea82ab0bb6060454f41b584a209ac1eb81210306085c29789430312251c3f54189808e285c01086f70bea180424f85fc83071f8447388d3116a06d447640af807e059c2388335074a0e9c19382270452099c12284370bb62a7c13e82d300ce02bc3f086e10ede1b8c47582d1002502be50b87fc807f11d419a8397074a0e641d48399066a0ccc06d847502ce0e5c164803f015e0b1c1628471074e0b6405fc43506660cd405f82810bb62a7a05fc22312d20a72057c351092a0b6201fc2cd072e0b241d3803f05d2083c2f8403f872e0e9c01f85f080c701bc017862a807f0b34162816708ea037406d8335074e017c01f80bf017a12540c1403f874e0e5c16282cd020e018c0f6805f058e0624057803f0501062616682c508e20e5c1d386b500c6017c54f810703da062405741f38c6218b4319849f126107ae461810f115906ee3f587330d1a1f820dac83d0606021c32541818d261b9437e86ab0d821c6c37485bd14a9059e19a8234815b11d419a8397074a0e641d44065874e176c05680dd01b60ccc19a8397074a0e9c2118399064e06ec0328167048a10cc38c4167938a08c2032c45108660adc2c3856b0926157423a84b500ca06040488073036a186c45a81670fa906ee219845b0b5e092a0b3c47508a210cc2b5855d00ca01cc50b40ad874e176c1d2816708a210cc06e80db06660cd41cb83a708460e640568a9e82cf11441998397074a0e9c2118167091612142ed838c82cf0e5c1d280dd01b60ccc19a83a708460e640dd82b705b2059c1b281eb03e6055c0108182856f12c42cd817306c906ee219840706a2116c125416788ea0e94219833308460e640dd81670cde116c38c82ef05120a020c1c5c10b9a17742fe81830bd106ee1d38a60815b114421981bb0cae161c2b584930aba125c23a84b500ca0604048807305b202b20ddc48f092e11d425a84b103760f3c12582b7012201cc31741bb85b206ec1e682b7012215e403980ad8c6206d4056862683770b6423d8157004217742f285fd0b9a06ec056448f88a20e3424881f302ae121e01085fa84ff099c112827f13f90e362878433091e116c52b4353886e11541c641818302121c1a9443d8226049c4ae44258e7a261a167c2cf084901fe411807b0f26022c3dc407b887a01ec03f87d2887b208c3da404b887a1344025419b833608221edc3d501da0f6a03fc07f010a1e5a31bc37907c20f5231ac259130116063338669094a194a2bbc97f068d01be037808710bd14d610288c089d70d1c4a2845c8987150c08680e0894701bc044886488b305dc0b980ae884f07940f3899682d7109c0b54421830205cc08142bd84b2116211bc5350a66255c2a282370579107e17e82a11481105645c802b80561d8a205c05f00e5100e0898a290aee13a41a3414d829a27ca1f8c11315690fa617e8a9c848f046c1238954805722cc41883e914fa0854015858287d31f441f488bb000a20c4512886b07e2217c04782590a92004c325828309c20bec52589bf049a13ac01043f195022aba1f4c67b10610e3e4bb861c85270a4c115438d84fe2a7a1aec10f10d5) (ReplayFast.packedGroup 6 0x34057821b006e02c4024810704420cec4d08121087204b44024107889a086c01b80b10092094c51e85410a720b6c19d89430cda048400680af08720d5c08385a30f8d041e10d8037016201241298a3d0a8214e44a1866d02420b6c2a189790aaa003418580af0872041c40885691179041e19d812c815f003401b809b087220140e4880d050209d204dc09b006d02861bc83e307a901b64cc880a806f01b4226803680db1f0c01b80650fb601b410d81870ae215044a18a2f012614e4310828d137210bc16d800d1342048c2a1825304261a7c3fd828f05c208f40dd84ca80f304744ee406d80ca003401b83b504a61fe43e1869f0fb61a8c2b889a10a86150409081230702041c4bc85390fa2043431082db08d615fc4f8827f047606ec101828f00f20282032c0ad0ffd00de40080370436061c148806500da1ffc52a85410a72250c1ab82530e5a001c20d828d134228bc05782790242024c3ef8313078e271a036c0370335019601b821b030e084c03687ff00ca00342b883eb1342150c2a0829f024225e44a18539145e188404982e1051a1f1c1898219078e0bcc11f8107021604342bc81f1136a023c2b3406d845a019403687c4845b003414187c882cb0084116403790020a4419a8037049a287c1488037049a0cd408e844507060df41d881ed08ee04dc26781750da500de14882a3006e0fb407f86cb066a094c222812102ca19b41b584ef067614ec54a40378546001c1c382830f8a00dc3df42a38e521cbc22281210cda1c7c53584ec852319043a18732849309a417c824907bd0a1604088c683371ffc0cd87f884f3094c10986850ae215044a185390cda28bc20d83b705be0b84520425b928613d2121c1cb0bb9087e23784c0837f023419041b186f20b5a0b1c113110d04b61ab85a28143250c29c80a0817f09a44ce838104d50286517866d05b618840f080e7007202841fc84fe817308c42e0409b84a6058a04cca3d0a82250c15e89a108722aa404d8279025a14442a7406d8162066a024c1870ff20c2c129800d00921aa43998411036210e42a185410132026c29889430a7219b420d8a2d01ce096c3f04049830e1fe405c800d00920e1c2ba824f00da1c8421c8a130e6101b6006830b04a610440d884390a86150404c809b0a62250c29c866d083628b4073842f04b61eb450987de80930034024873500da10e41bc83e10e421cc405f894e809300341da8411009210e42a087e3043e0de41f0838a817f090c11f80bf08210126208854509b6150429c85430a620c2c0038049042a28b410b8011050a275205cc18701720a44400829b0e5206fc38f429b815e198c3cc429190161f74057872e82c70a0451e40b9830e0a4405c87e10e12058c399429190121f8c0df87a48173061c3fc800d003e0a4435f843901721c940b187be852300343f287370872058a10fc7df02c7058c55140af80ca0dc41298a550a8e15ec1dc8003015d07fe0ff88ad03fa224210ec2690566087a0d1c42d085e0872024c007034628b40088049042d02be0068a550a8226844a180af145d096e10981a3042a05842a88a9083ff07e40ff421f84d229e44a9824a830f061c439419b86e20034129821314aa0a444d0841f0a861504095819b128614e41518a2f043e00e412d418785361edc0c3804d10e10a760ed888a830f1edc0c38868853702b44404291854a2952141c12713410a064fc854083930de40e4420384a6080c138427f865613cc13842038a8615042aa897905820afc101839283930f8c0e4426b88be0422057c68501ce2a8c2c18197015d096e05084ff0a9a0a420c3c35d147100de12985710dae094c2b88aa30996166434285410a8a1064143831f0a72136c197841b147e159401b819709f1058e12985710996166434285410a8a106418f80e50a72136c19783430dea28fc2af8037030d05860b08163099109461ae8014846f1274250861083ab26bc0da41d183aa07442e842298a2604b2110c25304410896538896105b104160e581048443190c1104223823a0ec206ec08301b9086617885410ae1082607483d8822f045c427417982f206141044105882e0414269846c840304f4100829a83e7114420e89e2830f152c13c417782ee061c08141e781d21ada0f2c43308b5014e20e8052833303cc0cc41c984ba14aa0ddc37106e506d612b85848337084c12d418f813e21720c4c1e50335060e0c1806f0f9a01c43d64183905e206c03a87988097063c016c02d009506060f384cc82d30e0c22b896e82cf05d44b14105831a05a2076c3c90889037604e8a1c817f12e42a040af89aa142407b40ad93ae294a03fc2af0d7101962ca803f89e22952017c335046a0e6406d803f005e0e9c05684bd05b2176c032407b80fe01ec040808500fa1e7a056c03f01b60cd41cb83a5074e0e642ed806507520b62032c065088901de1ed896107a90196199833514b603b40328960807f00bc17d803f066a118419380ad015e01dc4718935042e095454440af807e0cd419380ae815b00bc19a8461064e02b43f982fb108e234c044828713d626da056c03f066a2492017c03f066a0c9c01780ad0fe624444238a1111a502b6017803f066a0c9c05680af8ffa02bc46e8a110b16285a057c8e3100e215450b80670dba265425140ad88c201dc471880710aa)))) (q (q (ReplayFast.packedGroup 6 0x22b20a2c5ff0bd2073c2ee803d031a0f242e981dd040102fe1cd833706660f9400d803700220e1c0a2407f803600dc134801106f202fc0ca83e5004202e42f485ff02820e8c03f824b02d212741728600828317dc06f85cd12d605042fe835f113506561d5811f090d05160a281e5078102fe01b815f0736286c1ce80be82bf1134243403784a600da09ac24d06f20e0c222813507960ab412540e786b2039a085c8970f8222641c4886680ff23cc3f7810b119d00de1bc803700fe0cdc199801b006e08c4126844d00220e1c0a2843313520f042434145804204144b581ab007900de00d8231009208a401b801b089a0044082c1a901eb23cc3bb8901154a22b2074c76b119a03d44494069833a03a201bc01b046625ac00d844d002208a401b8967028a1774034815f0daa22e43e788b7117a22c406e8760806f08a401b801b089a0e1c1da8105034a06ac20783ff12ca059c4e583550bee02e42e980e306b617e2082c22912d60e1c01ec5ff0bba18042f48449093a041201bc01100360c9c0d38037046206541cd8229007a06a40cf83c0835306e42ff403d845200dc00d8231089a0e1c0d48967007a02c40c241a98452004400d8327034e00dc10f41a791e6068647d88cf0cfa23fa0cac01b031f11340b24037889a0cdc0d5896b003608c41938011004217fc2f48243006d061618d81030be905ee0d581a902b903f63f58047119900de45c88b7117a19f4458401b803605ec2f18267069618dc22883e106f2164453c833505ea00dc14c80fd06d61074149840c806f0f8413383790696164431b8a79066a24e417a850f006e08e425a89f7043203f414b822a82f7006c0bcc3e102ef04744ed407f849a088a00dc179023a006a01ec0210bca17a42ff81950bf9006e01e807f06f205dc12682f504ce0eb41d8801b13dd05de0c2817682f3047419b803d05ea05e40c2817b031d05e619b803d00fe0bd40bb820f0d7200f20bbc4050b1a0e0a081c179020605dc17b887882f307a4180887a82ef0c1c17f887682d317fc2fa84a70bd1040e18781db06062212074c42102ee040c49e80e907bd03b62e185cf02761752045c08b0c05032e184865c8117183c24d860c807b09241f1844d007a05e404540918382070a01ec03d04920e641f1844d0452022c2188433043e22b434a8705154a1c72045c03d04920e6c1ce801b066e0bd41bc81bb04d627f203dc1f1042501ce07685ea80b7016c0e885e103ae171a02dc5ad0b56074c2da405988420684104403d80b209241cf89fd007a08dc048403d849211340b48421045201641cf89fd04a60e84133845312de086c1458965011600f403985b10b6612842db403d8452094c226816912ca016412483a104ce0e7c229896f011610844fe821b08f210041458379129e016c03d80cb034e00f41a7407b80f60c6c18885b080b7016c1c1408b9186022c2d885ad038e16aa076c1c70bbd03562f5860b0942183a02cc22d089a094c0b4828b12ca08a41bc80d501220e0c02c80ed138a087c1d180d7118622b40e581eb0441072e2e587110ba10356116844d04a605a4145896504520354076821e81ab230c04582790b6216d406a81cb0b5909e6461808b0b6216d40e785aa84eb183430584a50bd508863fb8739154a20520b4c26702d208d4110822684b7022c4614169845a094c08e816901bd094e11483e31355092611489aa846f01641c1422d823a0eaa114c44d0041039e073834284430f14222421f89ae08dc2f785ec8437099c1e182ed045506e62fe84990c0106ce10f89e7098101a603481b30372072c2ec4219898e120c4f3420982ee040c49e820884271fdc48a88491422235a04cc0990fe5022e3d887a7011620320f8c1f1142e23a4472883f04aa0fa2101c2130406186a109c815008e23b2101c7b103e3204c3f3867d101907a6186829c83b3001421c41c993160bf426c41bb857227f20cdc09d0102041a0c7c9a90d71037612c800501ba0bf433d826f1516150412d8aa682e319ec1a2412d8a06140427e894314dd045622c81e88217096455a8aab099500462268010820f0c1c444409b823a17c41d5401181360042057c09d031d02b61bc811d088a0f2c1d6409b800e227c10d822f0042001c08e85cd021e22e204cc04711a501264b38382806f12cc2874011800e1fc2007c73f011a1d12006c11502262242003ca8f001a094c1388037002a001c12982130a8215144a1853902c2136c3368a2f03460044007813b01c600d40f08a5f032e05c45288a22801b1db40568049006e2ad4105800d01320a0c54c875e813300dc12985710b321a1c2a08419128614e43368a2f05b6078407383430ac2058c1144049806e02b41058253140a01243af4083956a058c54c406d88ce0762032c20b11bd017e0418284809300dc1298a37110d00de01b804900ca1d0c14d872c809320040248037001a01b2024c25304d2012413885410a720b6c19d8943145e024c00689a1024218841468249055208644ce89970596017c2bc406d88721fea024c0370162094c10d8049001a02bc03689991016205c1858a3d0a8608843a48555067e026c09c87d701320b0a04dc21b006e02c4024806d015e00344cc881704a6202c51e854312f2155418587cb0ad21f5a036c0af001a086c01b80b10092026c03640af889a) (q (ReplayFast.packedGroup 6 0xc842a9851f013a0b8a02dc3070022244c3fa82a1010a11a42ac404b809221d4011c04b0092004401181390606125c18e849700f5008e09c82550606125c01182730a86138412887bd08fe049c30789ed0ba9012e024805b00be125c00887cb08fe012c3d9802300d1017e03b805b0092017a025c303092e012a02fc11b092e0c0c008805f08fe0934039407f8c7e045432c407780b6012424b8011063601da03dc20d03fe194a03bc303092e017c23f804a80bf1ef439b8255060609bc2a089430a51016e02d804900be11fc12682550606125c00882730a86138400a810d00e7052c26e4069813a07d202fc25506060044441864b0102105202ec19b01021c5a02dc3030092125c008831b00b611fc33585630b0e160403483030d9a016202dc04904aa0c0c008805f0c95014e0eb81cd0955012e01e866b03ee161c1d985808083043c0204049892e00ba020c515002900f633585630ca500de02e801480670044485402f806e00440198383023a11140f684cf026e05d4017838308ae0474286816b01bd00de0198037023e00be0178618806f047c019803711860e0c222845712de143406f86fb029201cc2e74037823e004401985870706111422b8037009225bc28680de806f0e0c22b844512de11e4286841d1386052406a403382ee00cc126837d023a0eba019c0370066059c00886b7088900ce00880370ac6010408f83ab066e0c8c0d5803d0022047c1d58323064e00cc02588f312420cf448e404b800e0682019c317006500f60a9823105b2012a01bc11d008205941d58011070e08c401b815d02b603644f6803c806f0eac118803700220c8c02582d902921112025c0fd000e026201bc3ab066e0c9c1208037009605ea01bc01107560cdc220817302ea00da025c23100a6012c06380bd081618ba025c65d0ca2129c3324041823a0eac06d80110096158c03b816700421adc07688ad11220104048818900b501de1d583330c2600440258235044e296c0a68158809704740254069888612340b983fd0881014e12d807a80970eac0298021066e012c21f827480970eac0298021064e012c13c40538756036c00883ab0666055c52d89ed066e0c9c21f86551186012c10182128097019c03d4041818a03240454037826e1112019c6030c16127c3074011806e113400883870d8a0cc41f08357066a0de4034838300ee014c08e8445084e115c53c8a4d004201fc25a8473097e0284206809b020224f41b182070066028c55080b10b120304020827d0bfa17742d3804b0be5026e08e858901bd01fe0c486fb01bd01e612280ce80db0444036407786fa026a007c3d3001d017e02f886e80a708fc0564049828e079a016c32b0b91006e2098198802300b4363803707c20de4016826914f20cc419a838700361b1400881b1090a08bc029836d098206cc08082b1023a17c409980a9052a0be2008c03707c200b4134844d0042004400d833500ee012403c805300fe111203cc3e10c6e0d8406a4077806e0cd403b805313ee111203bc037089a0084008801b07c2014c06a804991e623ec3f788cf0eee1bb437581eb02e100b601b8335005a093403c402d80d20124029844d004201dc06b838700361b1401b8101088a0f841bc8335023a278453c81330be200b403fc3d1045e0da2016c033006e0f8419a89e1149a0d5c31b84c506c60c6414480b11542030c2d385e90bfa17742f98193005901de0298037066a0f8400d822f06d90126008801b006e1134029802107c20122034c179006d014e08e8037066a0f844ed89dd13c209340f9863706c205f406f404980a6012406a405391e61bb437588fb0fde233c3bb80dd11fd00de00d803707c6063a01bc037026a00dc126806906f227a201bc0110036032c03f83870d8a00dc03b8053046200842fe80b90bee02fc4b285c0817f0d7c47a40b986f20ccc19b8399074a087203fc3870022006c362803700ee01fc0298231004217f405f85f701ce259405c40e7885203a41af88f10ee61b9c47e87eb01ba23e205fc231073217ea03fc11f07ca01dc1c3801100361b1401b8379046203f403489e100fe06040a3870280ef01dc36380cb00ee01a41c3801100361b1401b8379046200842f480f502ca0e841cf80bf01ce13dc2fe40e7895212842fa82e70c01032e00d8231023e0f94034838700221b1401b80fd00fe13dc28d80eb07fe102423c407f81be25ac538407780d201fc12689df00ed01fe03f8077870e004400d86c5006e01dc27b80ef04621084010850f0bfa17a430084a111e62a9c3bb407f803608c41f28317019501de03483870022006c362803700fe0e8403b80bf846200842e081410bd101fe03b801b02c901de03483e5023e037c4b5801b0022055c098823100fd01a61c386c5005e00da02cc0230c0500de00d8379006e09a403b80bf003608cc0348447006e09a40088387076a016424380210bfa17dc082841307920f0c2e980e70bf101661f280fd00b229c205fc44d003608c405f848680b30de402c811f028e03ec50183aa80d300dc134801b06f201a403bc3e3090a01dc116407f844a03f2034c01b046201fc0af83e5017e00842fb8069023a1732034c03700361b1c2ff85e907ca09a40088379070e01a401e8145079202c42e9813d021501a64b580690bfa0f2425285d3027a) (ReplayFast.packedGroup 6 0xac01f802f0416007c39087230e6e1cd412c809514aa150c29889590e6629542a08943023203fc00e8121070a1b0c21d8154805f2ab4017803b0ead00be08d89890156007c01987210e461cc403582a7012e0c14017812d0b7616e405d82cd039e16fa019c73b0026137c027804d0eaa00cc3a9404d8026137c53f804c809f21742c9875a80771d3c39385c5117900ce18282570e76192a017c01f015616a405780330eb500ae01f802b011e0abc01d802d001a006401788bd01321c9c12a80110c4a1da4461837b08fe021413986350a8e14f4029402f80320034016803f005600ec048808f055e0044312811b06fa013c2468445005e053c0a880710e5a021c02f874a810f2ad453f8087039a175c3a640718e621e2c3a3808714fd00ae01d800d00561d3c45e8727013e18a439f402b805a003400c80a3007600fc016800d003201c439a8721049a02a401587388153004439b873104aa0c0c13685410a3e1472038c0710232082c126837d0be206441d8403b807e10540de8019005a00ec00680a3840a1cb201dc00d0f0a00fc0068011155a00ec038c16d0e4201c438f40998a6a1c9a01fc019001a00b401f809184161cb201fc00d00320044396800f007d01362c9878a807f152453f87888077001c3958a7f0ee900b6006875c804701244d5400d805a008c3e1800d1151008e0168011013200fc02680190076028c04d88ad00460fcc1ab809081471f1c0ec87b2813711d413884c3156900ee008803f070e00ec456802307e609c41ab854112860014553859f150e038c054409184e2151426d85411286150c2708031156a224417586b314bd00ee008803f049a0c5423a8a5d00761f1c3ca80910f5100ee01d831508ea19e416a40998022001c026802d01322ab444e4099813201340168019155a001c3e08187036e02cc0da88ac8133004401688ab009a0c4c154824d000e00b400c8aad0f82272435840918c3a009c04f84ed071e1a043234089890a0f9c1ea404d805a1f0c0168019114a19ec416403f84ae0954457402d803200b4026820b0022262401f404d809a001412c809904e1013600c804d010702843ff404d8032013403485271001013605187fe805b006404d804d005a001412c808301220222054c259154e160c00184cb0b32065c20c80f70a7e14241fb84d4809b0064054804d089a2002054c01901470dc412b8a550a8e15ec1dc8541128628140028aa70b06000c4d0859f006a065c09581290b1d00b6226802c814303e43fe402d803200b404dc20b0117096401fc005012100b64008019005a29542a089430116082a016c02d007d02662a0894313ea2a1a01fc03f0ffd0246542834c805b006402688010032013412c802d0b320a1c3ce402d86e229542a3857b077215044a1854312f2132c194832d0b3208443528005154e160c016859f150e0fac0cb839103c200d4094844b07f5006644a876d089a0062046c80f03b21eea036c7fb0c3a1eba015c47507de01b200cc0190fb602d4438401991c200ac46c80190fb5022e4eb86d8807f095c2228121007e165a00cca550a86138400985411286095c0028019012626c40c14089800e1fb2042c2570c95020e1328a270ffd01fe3fd800508721eda029c053082900ae015889480f7001c3ba4079800e1dc203bc0110f0901ce008878680db0df428540678046230a015c7db00ce00ac53f4067889a238200ac49707ce0052004c009068d017e53a897d05d500360068ab4809f06bc084404b821e0dda024c3f500220fca004c4e70012137a020c1fb0081005e0448465139a005c272823b06fd01164cb81ad00d900f612c8a1c8077019c4d9402b811a071200ac02b002a22a2015c015009200ec01587c28077005444f402b84aa020a004c5170af6250c00440158092005401588c10ffe043c533402b802a008402489ab000e00ac0888a670e5a1fa436480050096200200ac90900920054012803d08b2009443a88b903de07e4022803b0b4900f643a809d008a013a00ac90d009200f401087f104c20c54089801509be13844a187790c3a26fc0478862807b00f446f803d124e017c01e80490f0a1ffc387870b01b9017e01e890880b7188c2ab89e4807b00f4010856e807b016c127804900e6008403b803d0e5e0ce43648005100e012c405403d807a2a6c2a0851f04220aec1b782fd04aa02c44d5805f0c060a84133834b138a0f5403c847d097612cc25b82e30bd61834305846b03bd01de12a816280e7016c02480210b4201cc3ee872905fa0a8454d82bb000a05fc2a0836f0fca250c5438121130a26aa039c8d904aa0bf42bb405b80e601243f8834709ce137c28b857b12861de402d82610e0e165a039c235090d01a600387e880bf1fe4400837105750116022877880b71bbc37980091215012602488a680971c1c4d04049925624141f887fa807b0c640e480588013044c1b8812704c6100c21e845d064a165406681430776039430a800903c615b2019c0950ea5008e0118905004600cc45e803d010201f43d0403d804600cc008892d03aa1fea019c04910fe008e01180490096016c019849703fe11fc1838011063a00f202dc0110046012c02d80491172017c23f81fd092e046c12680110296027403f405f80ba1fd202dc04b004622e4481805b04be11fc18382a1010a))) (q (q (ReplayFast.packedGroup 5 0x241a00ec00111dd006e000877880330c4c154808f15420294028400f8002240a006c001113d002e0008874800f1fc4000c0010fb6001c00083f10031001e00380010ed9001e000808b11bd000e1348088800300040038259000609c42a184e1068e1cb2003c007000601da003c00300161e1a001c00b001e0034003801d003e01fc00f8a7d042e001412c82dd0ffe26840018aa70b0609c40918125027e151c2a0853d1286167c04988010a4a00d407986a300361edc4018521016e12bc256859d08c6120200ec00d0272003c0038025003e29f410b8aa5000a002c400802b011a000c553858313420054092831b02060614521805906ce00d400d8604800f0074006800f000e007c0058069003e04e4400826704b209c42a0894301060d2c00a82590b3e024c0028a8702420e041ef896700c201b200ec00d003e01a4005800d000a0964007800704e215044a18a87003e2004133801d0b3e024c0908583008604e4010824f070226740508267069600541ef8317033e0342003c00d14fa085c552800504b204e4003800b005e058c4d0832900062a9c2c182710246049407985411286167c04980350056008403488010a4a008c016842d0ada0d02015c00d005e09640b18a7d00560852017c00f000e23dc0068a7d042a085c20c8aa5000a096409c800b001e0074010893300062a9c2c1827101e215041a18943150e167c0928093006a00b42928022805b0d2c2fc860706ce006c304401d801e29f408b8214801700b40078001003a1cd433b8673024e03e400382570422295414183eb0a32151c005857b09961664192832d06522a5c13d855a803b003c0008a4506ed003e007808b00f1003e007808b00e5003e045872d001e000401882570272022c1c386c5042229541bb809b0096132c2cc85430a8e043455680670d060c9c20c857b01c201241a4847708e211141ab840d024209dc00e400f8116095c52a854309c21664007872f050e1c7a007c00f002500b6364800c80571e7414387f8803f2ad412c8a75154e150409d8572803b00741ba823d077a0eec227831f0a0d0076215842d077d000600e8007005600340008761000e1cac0c3803b00f50006015800d00661d6400088bd060a1da412b872702de192a000c019001a00cc016802b007e00043ac8091055e091c01e87370e621ce404e802f003d00f601d878b00ba1e3a01dc08114fd00ce01f802d001a00645568090805f020403e871e803f06d428281068003000400ec44d00590006003802b005a003400f8187111a1d44395876100ea191404a84df007a250c27d8001003a015409081ad0d85007e00c800d005a) (ReplayFast.packedGroup 4 0x400d801f06720112000c01b000e0054017820500420034014801d069600640078001002e000c0164019840a00341a384df09f6250c13480050626029c00c806f00be009c02b809313361494244802d0b1a10544d38040805f006c0038005144a002a00bc113002d0056017801b007200dc0248043089a00ec19c834700ba139400a8957007a06fc20a4039807e00de027802f001e016c20a402f806a001c00d80630672007c00d800700c600bc01b804e80530d1c27184db09be14e44a18113000a09745058a2f0c4204940918039005100de0898617006e024c4d8805e805308440b085390226179c3448973034600a407980d2805f006c0038005005e2894028402f80c60d1c26f894309ce148c09c8005084a2804090802e80c7018c102800c80c700140058425009d0116226800c805f0054017841500d20112001c38100050136026820500b10006000806280d300041ca40678002247a030c0011235017e000886280bb000442340598002246202ac0011211014e00088a280a3000443c404f80022412026c00111a5012e00088d08093000442240438002210a01fc0010f3500f6000884880770004415403580022102019c00111a900c6000890a805f000443d402d80022432015c0010ddd009600086f280470004450401f8002)) (q (ReplayFast.packedGroup 2 0x6a001c00306ae012c00280470019001600782630036049c097810f0829000e00189d70006000400d80050022004c0338033040a0f740294013824e00340328205009500460008059009a018427580228007006c001800f800200c2001c2630096165c0c584ed09c214c430f8012800300440258055006a) (ReplayFast.packedGroup 1 0x38035000200ac01280310096000c02a800904160032001c0030016261c26f8943000200c413189d70b2e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14440 : (runProg 6 (evenMask 217) (s14440,get4 s14440 0) p14440).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1366 := (m.upC 26 0 [27, 58] (by decide))
  have Z1375 := (m.upC 26 0 [18, 58] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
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
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [24] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [58] 0 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6191 := (m.poolC false [9, 29] [58] 0 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 43] [24] 0 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [58] 0 0 (by decide))
  have Z6211 := (m.poolC false [9, 45] [58] 0 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [58] 0 0 (by decide))
  have Z6505 := (m.poolC false [29, 43] [24] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 43] [58] 0 0 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 51] [58] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [24] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6633 := (m.poolC false [43, 46] [24] 0 0 (by decide))
  have Z6641 := (m.poolC false [43, 53] [24] 0 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6643 := (m.poolC false [43, 53] [58] 0 0 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6647 := (m.poolC false [43, 54] [58] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6695 := (m.poolC false [51, 54] [58] 0 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h7 h8 h36 h38 h44 h56 h66 h71 h82 h85 h94 h104 h108
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u68 := (R u82 (R u66 (R u65 Z64 65) 66) 82)
  have u70 := (R u82 (R u66 (R u65 Z67 65) 66) 82)
  have u74 := (R u82 (R u66 (R u65 Z69 65) 66) 82)
  have u98 := (R u82 (R u66 (R u65 Z71 65) 66) 82)
  have u18 := (R u82 Z883 82)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u7 (R u1 Z207 1) 7) 37)
  have good : Claims4 f s14440 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z7020 u44 44) u70 70) u108 108),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1627,(R u121 Z2933 121),(R (R Z4867 u8 8) u36 36)⟩,⟨⟨Z685,(R (R Z7471 u44 44) u108 108),Z685,Z685⟩,(R (R Z2112 u73 73) u97 97),Z3237,(R (R Z5987 u68 68) u94 94)⟩,⟨⟨(R u82 Z1030 82),Z7793,(R u82 Z1030 82),(R u82 Z1030 82)⟩,Z2439,Z3469,(R Z6626 u104 104)⟩,⟨(R u91 Z1387 91),(R u101 (R u85 Z2742 85) 101),Z3839,(R (R Z6862 u68 68) u104 104)⟩⟩,⟨⟨⟨(R (R (R (R Z402 u68 68) u70 70) u71 71) u104 104),(R Z7182 u74 74),(R (R (R (R Z402 u68 68) u70 70) u71 71) u104 104),(R (R (R (R Z402 u68 68) u70 70) u71 71) u104 104)⟩,(R Z1788 u36 36),(R u121 Z2976 121),Z5091⟩,⟨⟨Z747,(R Z7663 u104 104),Z747,Z747⟩,(R u37 Z2278 37),Z3271,(R (R (R Z6074 u44 44) u70 70) u108 108)⟩,⟨⟨Z1148,(R Z7817 u104 104),Z1148,Z1148⟩,(R u57 Z2497 57),Z3579,(R (R Z6715 u68 68) u70 70)⟩,⟨(R u91 Z1425 91),Z2794,(R (R Z4035 u8 8) u56 56),(R (R Z6912 u70 70) u74 74)⟩⟩,⟨⟨⟨(R (R Z560 u67 67) u73 73),(R (R (R (R Z7265 u44 44) u74 74) u104 104) u108 108),(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,(R u101 Z1891 101),Z3100,(R (R Z5378 u36 36) u56 56)⟩,⟨⟨Z815,(R (R (R Z7715 u44 44) u94 94) u108 108),Z815,Z815⟩,(R Z2354 u38 38),Z3312,(R Z6220 u74 74)⟩,⟨Z1212,Z2615,Z3689,(R (R (R Z6756 u68 68) u74 74) u104 104)⟩,⟨Z1508,Z2834,(R (R Z4789 u8 8) u36 36),(R Z6973 u70 70)⟩⟩,⟨⟨⟨(R Z668 u69 69),(R Z7347 u94 94),(R Z668 u69 69),(R Z668 u69 69)⟩,(R u37 (R u7 Z1973 7) 37),Z3158,(R (R Z5779 u36 36) u56 56)⟩,⟨⟨(R u27 Z938 27),(R (R (R Z7752 u44 44) u98 98) u108 108),(R u27 Z938 27),(R u27 Z938 27)⟩,Z2395,Z3373,(R Z6553 u98 98)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z2682,Z3776,(R (R Z6830 u68 68) u94 94)⟩,⟨(R u27 Z1570 27),Z2886,(R Z4836 u8 8),(R (R Z6997 u70 70) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z7024 u70 70),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1654 u94 94),(R u121 Z2939 121),(R Z4895 u8 8)⟩,⟨⟨Z689,Z7477,Z689,Z689⟩,(R (R (R Z2165 u74 74) u98 98) u108 108),Z3251,(R (R Z5997 u68 68) u104 104)⟩,⟨⟨(R u85 (R (R Z1093 u69 69) u81 81) 85),(R (R (R Z7800 u44 44) u104 104) u108 108),(R u85 (R (R Z1093 u69 69) u81 81) 85),(R u85 (R (R Z1093 u69 69) u81 81) 85)⟩,Z2449,Z3508,(R (R Z6633 u44 44) u108 108)⟩,⟨(R u91 Z1392 91),Z2760,Z3859,(R Z6872 u68 68)⟩⟩,⟨⟨⟨Z463,(R Z7198 u74 74),Z463,Z463⟩,(R (R Z1815 u67 67) u97 97),(R u57 (R u27 Z3003 27) 57),Z5127⟩,⟨⟨Z763,(R (R Z7670 u44 44) u108 108),Z763,Z763⟩,(R u101 Z2304 101),Z3283,(R Z6087 u70 70)⟩,⟨⟨(R u7 Z1167 7),(R (R Z7822 u44 44) u108 108),(R u7 Z1167 7),(R u7 Z1167 7)⟩,Z2547,Z3616,(R (R (R Z6721 u68 68) u70 70) u98 98)⟩,⟨(R u91 Z1429 91),Z2800,(R Z4751 u8 8),(R Z6920 u70 70)⟩⟩,⟨⟨⟨Z582,(R (R Z7271 u74 74) u104 104),Z582,Z582⟩,(R u101 Z1901 101),(R u57 Z3106 57),(R Z5464 u36 36)⟩,⟨⟨Z819,(R Z7728 u94 94),Z819,Z819⟩,Z2369,Z3317,(R (R Z6322 u44 44) u108 108)⟩,⟨Z1233,Z2623,Z3696,(R (R Z6760 u68 68) u74 74)⟩,⟨Z1512,Z2841,(R Z4801 u8 8),(R Z6979 u70 70)⟩⟩,⟨⟨⟨Z673,(R (R Z7427 u44 44) u108 108),Z673,Z673⟩,(R u101 Z1998 101),Z3174,(R Z5848 u56 56)⟩,⟨⟨(R u91 Z967 91),(R Z7762 u98 98),(R u91 Z967 91),(R u91 Z967 91)⟩,Z2417,Z3380,Z6588⟩,⟨(R Z1329 u18 18),Z2694,Z3786,(R (R Z6837 u68 68) u94 94)⟩,⟨(R u91 Z1585 91),Z2892,(R (R Z4849 u8 8) u36 36),(R (R (R Z7002 u44 44) u70 70) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u8 8) u36 36),(R Z7028 u70 70),(R (R (R Z164 u2 2) u8 8) u36 36),(R (R (R Z164 u2 2) u8 8) u36 36)⟩,(R u37 (R u1 Z1666 1) 37),(R u57 Z2947 57),(R Z4901 u8 8)⟩,⟨⟨(R (R (R Z722 u70 70) u74 74) u94 94),(R (R (R Z7636 u44 44) u94 94) u108 108),(R (R (R Z722 u70 70) u74 74) u94 94),(R (R (R Z722 u70 70) u74 74) u94 94)⟩,(R Z2193 u44 44),Z3260,(R Z6014 u68 68)⟩,⟨⟨Z1110,(R Z7804 u104 104),Z1110,Z1110⟩,Z2464,Z3540,(R (R Z6645 u44 44) u108 108)⟩,⟨(R u27 Z1399 27),(R (R Z2777 u38 38) u56 56),Z3863,(R (R Z6901 u70 70) u74 74)⟩⟩,⟨⟨⟨(R Z484 u2 2),(R (R (R (R Z7241 u44 44) u74 74) u94 94) u108 108),(R Z484 u2 2),(R Z484 u2 2)⟩,(R (R (R Z1867 u68 68) u98 98) u104 104),(R u121 (R u91 Z3029 91) 121),(R Z5154 u36 36)⟩,⟨⟨Z777,(R (R Z7688 u94 94) u98 98),Z777,Z777⟩,(R u101 Z2313 101),Z3291,(R Z6175 u74 74)⟩,⟨⟨Z1181,(R (R Z7829 u44 44) u108 108),Z1181,Z1181⟩,(R u82 Z2571 82),Z3633,(R (R Z6726 u68 68) u70 70)⟩,⟨(R Z1496 u94 94),Z2804,(R Z4757 u8 8),(R Z6926 u70 70)⟩⟩,⟨⟨⟨(R (R (R Z615 u68 68) u74 74) u108 108),(R (R (R Z7276 u44 44) u74 74) u108 108),(R (R (R Z615 u68 68) u74 74) u108 108),(R (R (R Z615 u68 68) u74 74) u108 108)⟩,Z1958,(R u121 Z3132 121),(R (R Z5713 u36 36) u56 56)⟩,⟨⟨Z828,(R (R (R (R Z7741 u44 44) u98 98) u104 104) u108 108),Z828,Z828⟩,Z2376,Z3337,(R (R Z6466 u44 44) u108 108)⟩,⟨Z1237,Z2641,Z3724,(R Z6770 u68 68)⟩,⟨Z1517,Z2850,(R Z4811 u8 8),(R (R (R (R Z6985 u44 44) u70 70) u94 94) u108 108)⟩⟩,⟨⟨⟨Z677,(R (R (R Z7446 u44 44) u98 98) u108 108),Z677,Z677⟩,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z3192,(R Z5871 u56 56)⟩,⟨⟨Z995,(R Z7772 u104 104),Z995,Z995⟩,Z2430,Z3390,(R (R (R Z6602 u44 44) u104 104) u108 108)⟩,⟨(R u27 Z1377 27),(R u37 Z2703 37),Z3811,(R (R (R Z6849 u44 44) u68 68) u108 108)⟩,⟨(R u91 Z1592 91),Z2903,(R Z4858 u8 8),(R (R (R (R Z7009 u44 44) u70 70) u104 104) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R (R u7 (R Z322 u5 5) 7) u8 8),(R (R Z7177 u74 74) u94 94),(R (R u7 (R Z322 u5 5) 7) u8 8),(R (R u7 (R Z322 u5 5) 7) u8 8)⟩,(R (R Z1737 u2 2) u38 38),(R u57 Z2954 57),(R Z4981 u36 36)⟩,⟨⟨(R u7 Z729 7),Z7654,(R u7 Z729 7),(R u7 Z729 7)⟩,Z2214,Z3265,(R (R Z6058 u70 70) u94 94)⟩,⟨⟨(R u85 (R u82 Z1122 82) 85),(R Z7812 u104 104),(R u85 (R u82 Z1122 82) 85),(R u85 (R u82 Z1122 82) 85)⟩,(R (R Z2483 u104 104) u108 108),Z3564,Z6695⟩,⟨(R u27 Z1403 27),Z2790,Z3879,(R (R (R Z6907 u70 70) u74 74) u98 98)⟩⟩,⟨⟨⟨(R u27 Z531 27),(R (R (R (R Z7250 u44 44) u74 74) u98 98) u108 108),(R u27 Z531 27),(R u27 Z531 27)⟩,(R u37 Z1880 37),Z3074,(R Z5183 u56 56)⟩,⟨⟨Z790,(R (R (R (R Z7705 u44 44) u94 94) u104 104) u108 108),Z790,Z790⟩,(R u101 Z2322 101),Z3297,(R (R (R Z6205 u44 44) u74 74) u108 108)⟩,⟨Z1201,(R Z2588 u98 98),Z3642,(R (R Z6730 u68 68) u70 70)⟩,⟨Z1504,(R Z2827 u56 56),(R Z4769 u8 8),(R Z6940 u70 70)⟩⟩,⟨⟨⟨Z654,(R Z7283 u74 74),Z654,Z654⟩,(R u37 (R u7 Z1962 7) 37),(R u121 Z3142 121),(R Z5749 u56 56)⟩,⟨⟨(R u82 Z924 82),(R (R (R Z7748 u44 44) u98 98) u108 108),(R u82 Z924 82),(R u82 Z924 82)⟩,Z2380,Z3352,(R (R (R Z6507 u44 44) u94 94) u108 108)⟩,⟨Z1250,Z2649,Z3749,(R (R (R Z6786 u44 44) u68 68) u108 108)⟩,⟨Z1524,Z2855,(R Z4826 u8 8),(R (R (R Z6993 u70 70) u98 98) u104 104)⟩⟩,⟨⟨⟨Z681,(R Z7463 u104 104),Z681,Z681⟩,(R u57 Z2067 57),(R Z3207 u94 94),(R (R Z5961 u68 68) u74 74)⟩,⟨⟨Z1014,Z7783,Z1014,Z1014⟩,Z2434,Z3439,(R Z6614 u104 104)⟩,⟨(R u91 Z1382 91),(R u101 Z2729 101),Z3823,(R (R (R (R Z6856 u44 44) u68 68) u104 104) u108 108)⟩,⟨Z1620,(R u57 Z2926 57),(R (R Z4863 u8 8) u36 36),(R (R (R Z7016 u44 44) u70 70) u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R Z7021 u44 44) u70 70) u108 108),(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,Z1629,(R u121 Z2934 121),(R (R Z4885 u8 8) u56 56)⟩,⟨⟨Z686,(R (R Z7472 u44 44) u108 108),Z686,Z686⟩,Z2117,Z3239,(R (R Z5988 u68 68) u94 94)⟩,⟨⟨(R Z1040 u68 68),(R (R (R Z7797 u44 44) u104 104) u108 108),(R Z1040 u68 68),(R Z1040 u68 68)⟩,Z2443,Z3470,(R Z6627 u104 104)⟩,⟨(R u91 Z1388 91),(R u101 (R u85 Z2745 85) 101),Z3841,(R (R (R Z6863 u44 44) u68 68) u108 108)⟩⟩,⟨⟨⟨(R (R (R Z403 u70 70) u71 71) u104 104),(R (R Z7191 u74 74) u94 94),(R (R (R Z403 u70 70) u71 71) u104 104),(R (R (R Z403 u70 70) u71 71) u104 104)⟩,Z1808,(R u121 Z2977 121),Z5115⟩,⟨⟨Z751,(R Z7665 u104 104),Z751,Z751⟩,(R u37 Z2281 37),Z3274,(R (R (R Z6075 u44 44) u70 70) u108 108)⟩,⟨⟨(R u7 Z1154 7),(R (R Z7818 u44 44) u108 108),(R u7 Z1154 7),(R u7 Z1154 7)⟩,(R u121 Z2516 121),Z3603,(R (R Z6716 u68 68) u70 70)⟩,⟨(R u91 Z1426 91),Z2795,(R Z4734 u8 8),(R (R Z6913 u70 70) u74 74)⟩⟩,⟨⟨⟨Z565,(R (R Z7266 u74 74) u104 104),Z565,Z565⟩,(R u101 Z1892 101),(R Z3101 u108 108),Z5431⟩,⟨⟨Z816,(R (R (R Z7717 u44 44) u94 94) u108 108),Z816,Z816⟩,(R Z2355 u38 38),Z3314,Z6245⟩,⟨(R (R Z1224 u8 8) u56 56),Z2616,Z3690,(R (R (R (R Z6757 u44 44) u68 68) u74 74) u108 108)⟩,⟨Z1509,Z2837,(R (R Z4795 u8 8) u56 56),(R (R (R Z6975 u44 44) u70 70) u108 108)⟩⟩,⟨⟨⟨(R (R Z669 u69 69) u73 73),(R (R (R Z7370 u44 44) u104 104) u108 108),(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,(R u37 (R u7 Z1974 7) 37),Z3160,(R (R Z5783 u36 36) u56 56)⟩,⟨⟨(R u27 Z941 27),(R Z7755 u98 98),(R u27 Z941 27),(R u27 Z941 27)⟩,Z2406,Z3375,(R Z6555 u98 98)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z2683,Z3780,(R (R (R (R Z6832 u44 44) u68 68) u94 94) u108 108)⟩,⟨(R u27 Z1572 27),Z2887,(R Z4838 u8 8),(R (R Z6998 u70 70) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z7025 u70 70),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1655 u94 94),(R u121 Z2943 121),(R (R Z4898 u8 8) u56 56)⟩,⟨⟨Z690,Z7478,Z690,Z690⟩,(R (R (R Z2169 u74 74) u98 98) u108 108),Z3257,(R (R Z5998 u68 68) u104 104)⟩,⟨⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),(R (R (R Z7801 u44 44) u104 104) u108 108),(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,Z2450,Z3509,(R (R Z6641 u44 44) u108 108)⟩,⟨(R u91 Z1393 91),Z2771,Z3860,(R Z6876 u68 68)⟩⟩,⟨⟨⟨Z472,(R (R Z7230 u74 74) u104 104),Z472,Z472⟩,(R (R Z1817 u67 67) u97 97),(R u57 (R u27 Z3012 27) 57),(R Z5148 u36 36)⟩,⟨⟨(R Z772 u71 71),(R (R Z7671 u44 44) u108 108),(R Z772 u71 71),(R Z772 u71 71)⟩,(R u101 Z2307 101),(R Z3288 u56 56),(R Z6088 u70 70)⟩,⟨⟨(R u7 Z1168 7),(R (R Z7824 u44 44) u108 108),(R u7 Z1168 7),(R u7 Z1168 7)⟩,Z2553,Z3619,(R (R Z6722 u68 68) u70 70)⟩,⟨(R u91 Z1430 91),Z2801,(R Z4753 u8 8),(R (R Z6921 u70 70) u94 94)⟩⟩,⟨⟨⟨(R Z588 u44 44),(R (R (R Z7272 u44 44) u74 74) u108 108),(R Z588 u44 44),(R Z588 u44 44)⟩,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u57 Z3111 57),Z5587⟩,⟨⟨Z824,(R (R (R Z7734 u44 44) u98 98) u108 108),Z824,Z824⟩,Z2370,Z3321,Z6343⟩,⟨Z1234,Z2626,Z3716,(R (R Z6762 u68 68) u74 74)⟩,⟨Z1513,Z2842,(R Z4802 u8 8),(R Z6980 u70 70)⟩⟩,⟨⟨⟨Z674,(R (R (R Z7437 u44 44) u94 94) u108 108),Z674,Z674⟩,(R (R Z2009 u71 71) u104 104),Z3178,(R Z5849 u56 56)⟩,⟨⟨(R u91 Z971 91),(R Z7764 u98 98),(R u91 Z971 91),(R u91 Z971 91)⟩,Z2418,Z3382,Z6597⟩,⟨(R (R Z1356 u74 74) u94 94),Z2695,Z3787,(R (R Z6839 u68 68) u98 98)⟩,⟨(R u91 Z1586 91),Z2894,(R (R Z4855 u8 8) u56 56),(R Z7005 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),(R Z7030 u70 70),(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38)⟩,(R u37 (R u1 Z1672 1) 37),(R u57 Z2948 57),(R Z4902 u8 8)⟩,⟨⟨Z724,(R Z7643 u98 98),Z724,Z724⟩,Z2207,Z3262,(R Z6016 u68 68)⟩,⟨⟨Z1111,(R Z7806 u104 104),Z1111,Z1111⟩,Z2465,Z3543,(R (R Z6646 u44 44) u108 108)⟩,⟨(R u27 Z1400 27),(R (R Z2779 u38 38) u56 56),Z3866,(R (R Z6902 u70 70) u74 74)⟩⟩,⟨⟨⟨Z512,(R (R Z7242 u74 74) u94 94),Z512,Z512⟩,(R (R (R Z1869 u68 68) u104 104) u108 108),(R u121 (R u91 Z3038 91) 121),(R Z5156 u36 36)⟩,⟨⟨Z778,(R (R (R (R Z7690 u44 44) u94 94) u98 98) u108 108),Z778,Z778⟩,(R u101 Z2316 101),Z3293,(R Z6187 u74 74)⟩,⟨⟨(R u85 Z1187 85),(R (R Z7830 u44 44) u108 108),(R u85 Z1187 85),(R u85 Z1187 85)⟩,(R u82 Z2574 82),Z3635,(R (R Z6727 u68 68) u70 70)⟩,⟨Z1501,Z2805,(R Z4765 u8 8),(R Z6934 u70 70)⟩⟩,⟨⟨⟨(R (R (R Z617 u68 68) u74 74) u108 108),(R (R (R Z7277 u44 44) u74 74) u108 108),(R (R (R Z617 u68 68) u74 74) u108 108),(R (R (R Z617 u68 68) u74 74) u108 108)⟩,(R u37 Z1959 37),(R u121 Z3136 121),(R Z5734 u56 56)⟩,⟨⟨(R (R Z852 u18 18) u21 21),(R (R Z7744 u98 98) u104 104),(R (R Z852 u18 18) u21 21),(R (R Z852 u18 18) u21 21)⟩,Z2377,Z3339,Z6469⟩,⟨Z1244,Z2642,Z3742,(R Z6774 u68 68)⟩,⟨Z1518,Z2852,(R (R Z4816 u8 8) u36 36),(R (R Z6986 u70 70) u94 94)⟩⟩,⟨⟨⟨Z678,(R (R Z7454 u44 44) u108 108),Z678,Z678⟩,(R (R (R Z2035 u8 8) u38 38) u56 56),Z3195,(R (R Z5953 u68 68) u70 70)⟩,⟨⟨Z1006,(R Z7775 u104 104),Z1006,Z1006⟩,Z2431,Z3415,(R (R (R Z6603 u44 44) u104 104) u108 108)⟩,⟨(R u91 Z1379 91),(R u37 Z2708 37),Z3813,(R Z6852 u68 68)⟩,⟨(R u91 Z1597 91),(R Z2910 u104 104),(R (R Z4859 u8 8) u36 36),(R (R Z7012 u70 70) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R (R u7 (R Z323 u5 5) 7) u8 8),(R (R Z7178 u74 74) u98 98),(R (R u7 (R Z323 u5 5) 7) u8 8),(R (R u7 (R Z323 u5 5) 7) u8 8)⟩,Z1765,(R u57 Z2955 57),(R Z5084 u56 56)⟩,⟨⟨(R u7 Z732 7),Z7656,(R u7 Z732 7),(R u7 Z732 7)⟩,(R Z2219 u108 108),Z3267,(R (R Z6062 u70 70) u98 98)⟩,⟨⟨(R u85 Z1125 85),(R Z7813 u104 104),(R u85 Z1125 85),(R u85 Z1125 85)⟩,(R Z2485 u104 104),Z3570,Z6696⟩,⟨(R u91 Z1421 91),Z2791,Z3881,(R (R (R Z6909 u70 70) u74 74) u104 104)⟩⟩,⟨⟨⟨(R u91 Z544 91),(R (R Z7252 u74 74) u98 98),(R u91 Z544 91),(R u91 Z544 91)⟩,(R u37 Z1885 37),(R Z3075 u44 44),(R Z5187 u56 56)⟩,⟨⟨(R Z801 u8 8),(R (R (R Z7712 u44 44) u94 94) u108 108),(R Z801 u8 8),(R Z801 u8 8)⟩,Z2342,Z3300,(R (R (R Z6207 u44 44) u74 74) u108 108)⟩,⟨Z1202,Z2594,Z3645,(R (R Z6748 u68 68) u74 74)⟩,⟨Z1505,(R Z2829 u56 56),(R Z4777 u8 8),(R Z6942 u70 70)⟩⟩,⟨⟨⟨Z660,(R Z7289 u74 74),Z660,Z660⟩,(R u37 Z1970 37),(R u121 Z3143 121),(R (R Z5757 u36 36) u56 56)⟩,⟨⟨(R u82 (R u66 Z925 66) 82),(R (R (R Z7749 u44 44) u98 98) u108 108),(R u82 (R u66 Z925 66) 82),(R u82 (R u66 Z925 66) 82)⟩,Z2381,Z3353,(R Z6517 u94 94)⟩,⟨Z1251,Z2651,Z3750,(R Z6788 u68 68)⟩,⟨(R u27 Z1554 27),Z2856,(R Z4827 u8 8),(R (R (R (R Z6994 u44 44) u70 70) u98 98) u108 108)⟩⟩,⟨⟨⟨Z682,(R Z7467 u104 104),Z682,Z682⟩,(R u57 Z2070 57),(R Z3209 u94 94),(R Z5965 u68 68)⟩,⟨⟨(R u82 Z1016 82),Z7786,(R u82 Z1016 82),(R u82 Z1016 82)⟩,Z2435,Z3441,(R Z6615 u104 104)⟩,⟨(R u91 Z1383 91),(R u101 Z2732 101),Z3824,(R (R Z6857 u68 68) u104 104)⟩,⟨Z1621,(R u57 Z2929 57),(R (R (R Z4864 u8 8) u36 36) u56 56),(R (R (R Z7017 u44 44) u70 70) u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z7022 u70 70),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1652,(R u121 Z2935 121),(R Z4886 u8 8)⟩,⟨⟨Z687,Z7474,Z687,Z687⟩,Z2134,Z3245,(R (R Z5990 u68 68) u98 98)⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),(R (R (R Z7798 u44 44) u104 104) u108 108),(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,Z2444,Z3475,(R Z6628 u104 104)⟩,⟨(R u91 Z1389 91),(R u101 (R u85 Z2746 85) 101),Z3854,(R (R (R Z6866 u44 44) u68 68) u108 108)⟩⟩,⟨⟨⟨(R (R (R Z404 u68 68) u71 71) u104 104),(R (R Z7194 u74 74) u104 104),(R (R (R Z404 u68 68) u71 71) u104 104),(R (R (R Z404 u68 68) u71 71) u104 104)⟩,(R (R Z1813 u67 67) u97 97),(R u121 Z2978 121),Z5116⟩,⟨⟨Z754,(R (R Z7667 u44 44) u108 108),Z754,Z754⟩,(R u37 Z2285 37),Z3277,(R Z6077 u70 70)⟩,⟨⟨(R u7 Z1156 7),(R (R Z7819 u44 44) u108 108),(R u7 Z1156 7),(R u7 Z1156 7)⟩,(R (R Z2537 u81 81) u97 97),Z3613,(R (R Z6719 u68 68) u70 70)⟩,⟨(R u91 Z1427 91),Z2796,(R Z4740 u8 8),(R (R Z6914 u70 70) u74 74)⟩⟩,⟨⟨⟨Z576,(R (R Z7267 u74 74) u104 104),Z576,Z576⟩,(R u101 Z1895 101),(R Z3102 u108 108),Z5432⟩,⟨⟨Z817,(R Z7719 u94 94),Z817,Z817⟩,Z2358,Z3315,(R (R Z6266 u44 44) u108 108)⟩,⟨(R (R Z1225 u8 8) u56 56),Z2618,Z3691,(R (R Z6758 u68 68) u74 74)⟩,⟨Z1510,Z2839,(R Z4797 u8 8),(R Z6976 u70 70)⟩⟩,⟨⟨⟨(R (R Z670 u69 69) u73 73),(R (R Z7377 u44 44) u108 108),(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,(R u101 Z1995 101),Z3172,(R (R Z5784 u36 36) u56 56)⟩,⟨⟨(R u27 Z945 27),(R Z7758 u98 98),(R u27 Z945 27),(R u27 Z945 27)⟩,Z2411,Z3376,(R Z6556 u98 98)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z2688,Z3783,(R (R Z6833 u68 68) u94 94)⟩,⟨(R u91 Z1580 91),Z2889,(R (R Z4839 u8 8) u36 36),(R (R Z6999 u70 70) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z7026 u70 70),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1656 u94 94),(R u121 Z2945 121),(R (R Z4899 u8 8) u56 56)⟩,⟨⟨Z691,Z7482,Z691,Z691⟩,Z2170,Z3258,(R (R (R Z6001 u44 44) u68 68) u108 108)⟩,⟨⟨Z1095,(R (R (R Z7802 u44 44) u104 104) u108 108),Z1095,Z1095⟩,Z2451,Z3512,(R (R Z6642 u44 44) u108 108)⟩,⟨(R u27 Z1395 27),(R (R Z2774 u38 38) u56 56),Z3861,(R Z6879 u68 68)⟩⟩,⟨⟨⟨Z475,(R (R (R Z7231 u44 44) u74 74) u108 108),Z475,Z475⟩,(R (R (R Z1865 u98 98) u104 104) u108 108),(R u57 (R u27 Z3014 27) 57),(R Z5150 u36 36)⟩,⟨⟨(R Z774 u71 71),(R (R Z7672 u44 44) u108 108),(R Z774 u71 71),(R Z774 u71 71)⟩,(R u101 Z2310 101),(R Z3289 u56 56),(R Z6094 u70 70)⟩,⟨⟨(R Z1170 u21 21),(R (R Z7825 u44 44) u108 108),(R Z1170 u21 21),(R Z1170 u21 21)⟩,Z2558,Z3620,(R (R (R (R Z6724 u44 44) u68 68) u70 70) u108 108)⟩,⟨Z1447,Z2802,(R Z4755 u8 8),(R (R Z6922 u70 70) u98 98)⟩⟩,⟨⟨⟨(R (R Z612 u68 68) u74 74),(R (R (R Z7273 u44 44) u74 74) u108 108),(R (R Z612 u68 68) u74 74),(R (R Z612 u68 68) u74 74)⟩,(R u101 Z1939 101),(R u57 Z3112 57),(R Z5608 u36 36)⟩,⟨⟨Z825,(R Z7737 u98 98),Z825,Z825⟩,Z2371,Z3322,Z6457⟩,⟨Z1235,Z2632,Z3719,(R (R Z6763 u68 68) u74 74)⟩,⟨Z1514,Z2847,(R (R Z4803 u8 8) u36 36),(R (R (R Z6982 u70 70) u94 94) u98 98)⟩⟩,⟨⟨⟨Z675,(R Z7438 u94 94),Z675,Z675⟩,(R (R (R Z2032 u36 36) u38 38) u56 56),Z3180,(R Z5869 u56 56)⟩,⟨⟨(R u91 Z980 91),(R Z7765 u98 98),(R u91 Z980 91),(R u91 Z980 91)⟩,Z2420,Z3384,Z6599⟩,⟨(R u27 Z1366 27),Z2699,Z3789,(R (R (R (R Z6841 u44 44) u68 68) u98 98) u108 108)⟩,⟨(R u91 Z1590 91),Z2898,(R Z4856 u8 8),(R Z7006 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38),(R Z7033 u70 70),(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38),(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38)⟩,(R (R (R Z1734 u2 2) u36 36) u38 38),(R u57 Z2950 57),(R Z4903 u8 8)⟩,⟨⟨(R u7 Z726 7),(R (R (R Z7645 u44 44) u98 98) u108 108),(R u7 Z726 7),(R u7 Z726 7)⟩,Z2209,Z3263,(R Z6028 u68 68)⟩,⟨⟨Z1115,(R Z7807 u104 104),Z1115,Z1115⟩,Z2477,Z3546,(R (R Z6647 u44 44) u108 108)⟩,⟨(R u27 Z1401 27),Z2781,Z3868,(R (R Z6905 u70 70) u74 74)⟩⟩,⟨⟨⟨(R u27 Z518 27),(R (R Z7244 u74 74) u94 94),(R u27 Z518 27),(R u27 Z518 27)⟩,(R (R (R (R Z1870 u68 68) u98 98) u104 104) u108 108),(R u121 (R u91 Z3040 91) 121),Z5175⟩,⟨⟨Z781,(R (R Z7693 u94 94) u98 98),Z781,Z781⟩,(R u101 Z2317 101),Z3294,(R (R Z6191 u74 74) u94 94)⟩,⟨⟨(R u85 Z1189 85),Z7833,(R u85 Z1189 85),(R u85 Z1189 85)⟩,(R u82 Z2580 82),Z3637,(R (R Z6728 u68 68) u70 70)⟩,⟨Z1502,Z2806,(R Z4766 u8 8),(R (R Z6935 u70 70) u94 94)⟩⟩,⟨⟨⟨(R Z639 u5 5),(R Z7279 u74 74),(R Z639 u5 5),(R Z639 u5 5)⟩,(R u37 Z1960 37),(R u121 Z3137 121),(R Z5747 u56 56)⟩,⟨⟨(R u82 Z920 82),(R (R Z7746 u98 98) u104 104),(R u82 Z920 82),(R u82 Z920 82)⟩,Z2378,Z3341,(R Z6499 u94 94)⟩,⟨Z1248,Z2644,Z3743,(R Z6777 u68 68)⟩,⟨Z1519,Z2853,(R (R Z4822 u8 8) u56 56),(R (R Z6988 u70 70) u94 94)⟩⟩,⟨⟨⟨Z679,(R (R (R Z7461 u44 44) u104 104) u108 108),Z679,Z679⟩,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z3198,(R (R Z5954 u68 68) u70 70)⟩,⟨⟨Z1008,(R (R Z7778 u44 44) u108 108),Z1008,Z1008⟩,Z2432,Z3432,(R Z6605 u104 104)⟩,⟨(R u91 Z1380 91),(R u37 Z2712 37),Z3816,(R Z6854 u68 68)⟩,⟨(R u91 Z1598 91),(R Z2911 u104 104),(R (R Z4861 u8 8) u36 36),(R (R Z7014 u70 70) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R (R u7 (R Z324 u5 5) 7) u8 8),(R (R Z7180 u74 74) u104 104),(R (R u7 (R Z324 u5 5) 7) u8 8),(R (R u7 (R Z324 u5 5) 7) u8 8)⟩,(R Z1786 u36 36),(R u121 Z2973 121),Z5089⟩,⟨⟨(R u7 Z733 7),Z7658,(R u7 Z733 7),(R u7 Z733 7)⟩,(R Z2221 u108 108),Z3268,(R (R Z6070 u70 70) u104 104)⟩,⟨⟨(R u85 (R u82 Z1128 82) 85),(R Z7814 u104 104),(R u85 (R u82 Z1128 82) 85),(R u85 (R u82 Z1128 82) 85)⟩,(R (R Z2486 u104 104) u108 108),Z3572,Z6700⟩,⟨(R u91 Z1422 91),Z2792,Z3886,(R (R (R (R Z6910 u44 44) u70 70) u74 74) u108 108)⟩⟩,⟨⟨⟨(R u91 Z548 91),(R (R Z7253 u74 74) u98 98),(R u91 Z548 91),(R u91 Z548 91)⟩,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z3076 u44 44),Z5191⟩,⟨⟨Z812,(R (R (R Z7713 u44 44) u94 94) u108 108),Z812,Z812⟩,(R Z2350 u38 38),Z3302,(R Z6211 u74 74)⟩,⟨Z1203,Z2600,Z3661,(R (R Z6749 u68 68) u74 74)⟩,⟨Z1506,(R Z2830 u56 56),(R (R Z4780 u8 8) u56 56),(R Z6944 u70 70)⟩⟩,⟨⟨⟨(R (R Z665 u69 69) u73 73),(R (R Z7300 u44 44) u108 108),(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,(R u37 (R u7 Z1971 7) 37),(R u121 Z3144 121),(R (R Z5770 u36 36) u56 56)⟩,⟨⟨(R u82 (R u66 Z929 66) 82),(R (R (R Z7750 u44 44) u98 98) u108 108),(R u82 (R u66 Z929 66) 82),(R u82 (R u66 Z929 66) 82)⟩,Z2382,Z3359,(R Z6519 u94 94)⟩,⟨Z1253,Z2656,Z3756,(R (R (R Z6822 u44 44) u68 68) u108 108)⟩,⟨(R u27 Z1558 27),Z2857,(R (R Z4828 u8 8) u36 36),(R (R Z6995 u70 70) u98 98)⟩⟩,⟨⟨⟨Z683,(R (R Z7468 u44 44) u108 108),Z683,Z683⟩,(R u121 Z2093 121),Z3211,(R Z5981 u68 68)⟩,⟨⟨(R u82 Z1019 82),Z7787,(R u82 Z1019 82),(R u82 Z1019 82)⟩,Z2437,Z3443,(R Z6616 u104 104)⟩,⟨(R u91 Z1384 91),(R u101 (R u85 Z2736 85) 101),Z3830,(R (R Z6859 u68 68) u104 104)⟩,⟨Z1622,(R u121 Z2931 121),(R (R Z4865 u8 8) u36 36),(R (R (R Z7018 u44 44) u70 70) u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z92 1),(R Z7023 u70 70),(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1653 u94 94),(R u121 Z2938 121),(R (R Z4894 u8 8) u56 56)⟩,⟨⟨Z688,Z7475,Z688,Z688⟩,Z2135,Z3246,(R Z5993 u68 68)⟩,⟨⟨(R u85 (R (R Z1091 u69 69) u81 81) 85),(R (R (R Z7799 u44 44) u104 104) u108 108),(R u85 (R (R Z1091 u69 69) u81 81) 85),(R u85 (R (R Z1091 u69 69) u81 81) 85)⟩,Z2445,Z3483,(R (R Z6629 u44 44) u108 108)⟩,⟨(R u91 Z1390 91),Z2753,Z3858,(R (R (R Z6867 u44 44) u68 68) u108 108)⟩⟩,⟨⟨⟨(R u1 Z411 1),(R Z7196 u74 74),(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R Z1814 u67 67) u97 97),(R u121 Z2979 121),(R Z5117 u36 36)⟩,⟨⟨Z760,(R (R Z7668 u44 44) u108 108),Z760,Z760⟩,(R u37 Z2291 37),Z3280,(R Z6086 u70 70)⟩,⟨⟨(R u7 Z1158 7),(R (R Z7820 u44 44) u108 108),(R u7 Z1158 7),(R u7 Z1158 7)⟩,Z2541,Z3615,(R (R (R Z6720 u68 68) u70 70) u94 94)⟩,⟨(R u91 Z1428 91),Z2797,(R (R Z4741 u8 8) u36 36),(R (R Z6916 u70 70) u74 74)⟩⟩,⟨⟨⟨Z579,(R (R Z7268 u74 74) u104 104),Z579,Z579⟩,(R u101 Z1896 101),(R Z3103 u108 108),Z5443⟩,⟨⟨Z818,(R Z7721 u94 94),Z818,Z818⟩,Z2367,Z3316,Z6270⟩,⟨Z1232,Z2621,Z3694,(R (R Z6759 u68 68) u74 74)⟩,⟨Z1511,Z2840,(R Z4800 u8 8),(R Z6977 u70 70)⟩⟩,⟨⟨⟨Z671,Z7425,Z671,Z671⟩,(R u101 Z1996 101),Z3173,(R Z5847 u56 56)⟩,⟨⟨(R u27 Z954 27),(R Z7759 u98 98),(R u27 Z954 27),(R u27 Z954 27)⟩,Z2416,Z3378,Z6585⟩,⟨(R u121 (R u91 Z1293 91) 121),Z2690,Z3784,(R (R Z6835 u68 68) u94 94)⟩,⟨(R u91 Z1584 91),Z2890,(R Z4847 u8 8),(R (R Z7000 u70 70) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u8 8) u36 36),(R Z7027 u70 70),(R (R (R Z163 u2 2) u8 8) u36 36),(R (R (R Z163 u2 2) u8 8) u36 36)⟩,(R Z1658 u94 94),Z2946,(R (R Z4900 u8 8) u56 56)⟩,⟨⟨Z701,Z7484,Z701,Z701⟩,Z2181,Z3259,(R (R (R Z6002 u44 44) u68 68) u108 108)⟩,⟨⟨Z1109,(R Z7803 u104 104),Z1109,Z1109⟩,Z2455,Z3528,(R (R Z6643 u44 44) u108 108)⟩,⟨(R u27 Z1398 27),(R (R Z2776 u38 38) u56 56),Z3862,(R Z6883 u68 68)⟩⟩,⟨⟨⟨Z478,(R (R (R Z7238 u74 74) u94 94) u98 98),Z478,Z478⟩,(R (R (R (R Z1866 u68 68) u98 98) u104 104) u108 108),(R u57 (R u27 Z3015 27) 57),(R (R Z5153 u36 36) u56 56)⟩,⟨⟨(R Z775 u71 71),Z7680,(R Z775 u71 71),(R Z775 u71 71)⟩,(R u101 Z2311 101),(R Z3290 u56 56),(R Z6098 u70 70)⟩,⟨⟨(R u85 Z1178 85),(R (R Z7826 u44 44) u108 108),(R u85 Z1178 85),(R u85 Z1178 85)⟩,(R Z2563 u18 18),Z3632,(R (R Z6725 u68 68) u70 70)⟩,⟨(R u85 Z1493 85),Z2803,(R Z4756 u8 8),(R (R (R Z6925 u44 44) u70 70) u108 108)⟩⟩,⟨⟨⟨(R (R (R Z613 u68 68) u74 74) u108 108),(R (R (R Z7275 u44 44) u74 74) u108 108),(R (R (R Z613 u68 68) u74 74) u108 108),(R (R (R Z613 u68 68) u74 74) u108 108)⟩,(R (R (R Z1957 u70 70) u98 98) u104 104),(R u57 Z3117 57),(R Z5708 u36 36)⟩,⟨⟨Z827,(R Z7740 u98 98),Z827,Z827⟩,Z2374,Z3327,(R Z6462 u104 104)⟩,⟨Z1236,Z2639,Z3721,(R (R Z6768 u68 68) u94 94)⟩,⟨Z1515,Z2849,(R (R Z4809 u8 8) u56 56),(R (R Z6983 u70 70) u94 94)⟩⟩,⟨⟨⟨Z676,(R Z7442 u94 94),Z676,Z676⟩,(R (R (R Z2033 u8 8) u36 36) u38 38),Z3186,(R Z5870 u56 56)⟩,⟨⟨Z989,(R (R (R Z7769 u44 44) u104 104) u108 108),Z989,Z989⟩,Z2425,Z3385,(R (R (R Z6601 u44 44) u104 104) u108 108)⟩,⟨(R u27 Z1375 27),Z2700,Z3792,(R (R Z6844 u68 68) u98 98)⟩,⟨(R u91 Z1591 91),Z2900,(R Z4857 u8 8),(R Z7008 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u38 38),(R Z7034 u70 70),(R (R (R Z272 u2 2) u5 5) u38 38),(R (R (R Z272 u2 2) u5 5) u38 38)⟩,(R (R (R Z1735 u2 2) u36 36) u38 38),(R u57 Z2953 57),(R Z4911 u36 36)⟩,⟨⟨Z728,(R Z7652 u104 104),Z728,Z728⟩,Z2211,Z3264,(R Z6054 u70 70)⟩,⟨⟨(R (R Z1117 u18 18) u21 21),(R Z7811 u104 104),(R (R Z1117 u18 18) u21 21),(R (R Z1117 u18 18) u21 21)⟩,(R (R Z2482 u104 104) u108 108),Z3550,Z6654⟩,⟨(R u27 Z1402 27),Z2784,Z3875,(R (R (R Z6906 u70 70) u74 74) u94 94)⟩⟩,⟨⟨⟨(R u27 Z522 27),(R (R (R Z7249 u74 74) u98 98) u104 104),(R u27 Z522 27),(R u27 Z522 27)⟩,(R u37 Z1879 37),(R u121 (R u91 Z3041 91) 121),Z5177⟩,⟨⟨Z784,(R Z7699 u94 94),Z784,Z784⟩,(R u101 Z2320 101),Z3296,(R (R Z6201 u74 74) u104 104)⟩,⟨⟨(R Z1199 u71 71),Z7836,(R Z1199 u71 71),(R Z1199 u71 71)⟩,(R u82 Z2585 82),Z3641,(R (R Z6729 u68 68) u70 70)⟩,⟨Z1503,Z2819,(R Z4767 u8 8),(R (R (R Z6939 u44 44) u70 70) u108 108)⟩⟩,⟨⟨⟨(R Z640 u5 5),(R Z7282 u74 74),(R Z640 u5 5),(R Z640 u5 5)⟩,(R u37 Z1961 37),(R u121 Z3138 121),(R Z5748 u56 56)⟩,⟨⟨(R u82 (R u66 Z923 66) 82),(R (R Z7747 u98 98) u104 104),(R u82 (R u66 Z923 66) 82),(R u82 (R u66 Z923 66) 82)⟩,Z2379,Z3351,(R (R (R Z6505 u44 44) u94 94) u108 108)⟩,⟨Z1249,Z2647,Z3746,(R (R Z6782 u68 68) u94 94)⟩,⟨Z1520,Z2854,(R Z4824 u8 8),(R (R Z6990 u70 70) u94 94)⟩⟩,⟨⟨⟨Z680,(R Z7462 u104 104),Z680,Z680⟩,Z2064,Z3201,(R (R Z5955 u68 68) u70 70)⟩,⟨⟨(R Z1011 u18 18),(R (R Z7779 u44 44) u108 108),(R Z1011 u18 18),(R Z1011 u18 18)⟩,Z2433,Z3437,(R Z6613 u104 104)⟩,⟨(R u91 Z1381 91),(R u37 Z2714 37),Z3817,(R Z6855 u68 68)⟩,⟨Z1606,(R u57 Z2920 57),(R (R Z4862 u8 8) u36 36),(R (R Z7015 u70 70) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z401 u68 68) u70 70) u71 71) u104 104),(R (R (R Z7181 u44 44) u74 74) u108 108),(R (R (R (R Z401 u68 68) u70 70) u71 71) u104 104),(R (R (R (R Z401 u68 68) u70 70) u71 71) u104 104)⟩,(R Z1787 u36 36),(R u121 Z2974 121),Z5090⟩,⟨⟨(R u7 Z739 7),(R (R (R Z7660 u44 44) u104 104) u108 108),(R u7 Z739 7),(R u7 Z739 7)⟩,Z2276,Z3270,(R (R (R Z6073 u44 44) u70 70) u108 108)⟩,⟨⟨(R u82 Z1134 82),(R Z7815 u104 104),(R u82 Z1134 82),(R u82 Z1134 82)⟩,(R u57 Z2490 57),Z3577,(R (R (R Z6714 u68 68) u70 70) u74 74)⟩,⟨(R u91 Z1424 91),Z2793,Z3891,(R (R Z6911 u70 70) u74 74)⟩⟩,⟨⟨⟨(R u91 Z557 91),(R (R Z7256 u74 74) u98 98),(R u91 Z557 91),(R u91 Z557 91)⟩,(R u101 Z1889 101),(R Z3099 u108 108),(R Z5309 u56 56)⟩,⟨⟨Z813,(R (R (R Z7714 u44 44) u94 94) u108 108),Z813,Z813⟩,(R Z2353 u38 38),Z3303,(R Z6219 u74 74)⟩,⟨Z1206,Z2604,Z3663,(R (R (R Z6753 u68 68) u74 74) u94 94)⟩,⟨Z1507,(R Z2831 u56 56),(R Z4782 u8 8),(R (R Z6972 u70 70) u98 98)⟩⟩,⟨⟨⟨(R (R Z666 u69 69) u73 73),(R (R (R Z7346 u44 44) u94 94) u108 108),(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,(R u37 Z1972 37),(R u121 Z3150 121),(R (R Z5775 u36 36) u56 56)⟩,⟨⟨(R u82 (R Z931 u81 81) 82),(R (R (R Z7751 u44 44) u98 98) u108 108),(R u82 (R Z931 u81 81) 82),(R u82 (R Z931 u81 81) 82)⟩,Z2389,Z3372,(R (R Z6538 u98 98) u104 104)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z2662,Z3775,(R Z6826 u68 68)⟩,⟨(R u27 Z1559 27),Z2858,(R (R Z4834 u8 8) u56 56),(R (R Z6996 u70 70) u98 98)⟩⟩,⟨⟨⟨Z684,(R (R Z7469 u44 44) u108 108),Z684,Z684⟩,(R u121 Z2102 121),Z3219,(R (R Z5985 u68 68) u94 94)⟩,⟨⟨(R u82 Z1028 82),Z7790,(R u82 Z1028 82),(R u82 Z1028 82)⟩,Z2438,Z3463,(R Z6625 u104 104)⟩,⟨(R u91 Z1385 91),(R u101 Z2738 101),Z3835,(R (R Z6861 u68 68) u104 104)⟩,⟨Z1626,(R u121 Z2932 121),(R (R Z4866 u8 8) u36 36),(R (R (R Z7019 u44 44) u70 70) u108 108)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14440 ok14440)
