import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s33017 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10469531676) (lf 57349) (lf 57349)) (node (lf 6912598055) (lf 9298167918430513791028) (lf 6912598055) (lf 6912598055)) (node (lf 106115288670369) (lf 129751768203276) (lf 106115288670369) (lf 106115288670369)) (node (lf 7315529777) (lf 8707854103567829532742) (lf 7315529777) (lf 7315529777))) (node (node (lf 11544002701) (lf 116559775957036) (lf 11544002701) (lf 11544002701)) (node (lf 59926672416781) (lf 806234502782550030) (lf 59926672416781) (lf 59926672416781)) (node (lf 1108003719927611542) (lf 8560181040999756775438) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 70926889492573)) (node (node (lf 837756402579759250) (lf 9150287705672744402968) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1466515) (lf 15972810803) (lf 1466515) (lf 1466515)) (node (lf 70925010329633) (lf 8560081971703559094304) (lf 70925010329633) (lf 70925010329633)) (lf 3293443)) (node (node (lf 8191075032088930599054) (lf 9371954881531346681884) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 68723570860061) (lf 122054918258696) (lf 68723570860061) (lf 68723570860061)) (node (lf 66527500755045) (lf 114361021104176) (lf 66527500755045) (lf 66527500755045)) (lf 3522875))) (node (node (node (lf 1335443) (lf 94568200896536) (lf 1335443) (lf 1335443)) (node (lf 57727649128457) (lf 9372062987713613070400) (lf 57727649128457) (lf 57727649128457)) (node (lf 127008023060679) (lf 8560289126291302236172) (lf 127008023060679) (lf 127008023060679)) (node (lf 2056403) (lf 9445804950002544263272) (lf 2056403) (lf 2056403))) (node (node (lf 14161240211) (lf 125356405981236) (lf 14161240211) (lf 14161240211)) (node (lf 1062952877965025444) (lf 990890334647713818) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 6241869907) (lf 8781388854094412939290) (lf 6241869907) (lf 6241869907)) (lf 139104664395965)) (node (node (lf 2214830093) (lf 8264925054926368129048) (lf 2214830093) (lf 2214830093)) (node (lf 2023609) (lf 1153057309192093790) (lf 2023609) (lf 2023609)) (node (lf 123710025113761) (lf 8117459193125526880288) (lf 123710025113761) (lf 123710025113761)) (lf 3162383)) (node (node (lf 10625756967207516209176) (lf 900825489865179176) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 103916399599773) (lf 8781695088973470040072) (lf 103916399599773) (lf 103916399599773)) (node (lf 1117020816129425576) (lf 8707854091473201627184) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3244363))) (node (node (node (lf 2617368583) (lf 123155772080156) (lf 2617368583) (lf 2617368583)) (node (lf 128105521225897) (lf 9371954913417183887446) (lf 128105521225897) (lf 128105521225897)) (node (lf 181426532859970) (lf 8707556835206096961550) (lf 181426532859970) (lf 181426532859970)) (lf 16712114357)) (node (node (lf 10268893331) (lf 14228717652) (lf 10268893331) (lf 10268893331)) (node (lf 131404458762415) (lf 936847139790258212) (lf 131404458762415) (lf 131404458762415)) (node (lf 138553499295956) (lf 127553684439066) (lf 138553499295956) (lf 138553499295956)) (lf 9445881518900173848766)) (node (node (lf 103914654638221) (lf 900812294920142876) (lf 103914654638221) (lf 103914654638221)) (node (lf 8120639529) (lf 6936669400828223897608) (lf 8120639529) (lf 8120639529)) (node (lf 1876069) (lf 7305703376888051138596) (lf 1876069) (lf 1876069)) (lf 3326235)) (node (node (lf 1008911880453062808) (lf 7084360466799689891884) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 4362592303) (lf 8559982881516640485388) (lf 4362592303) (lf 4362592303)) (node (lf 138554371768492) (lf 114362497499206) (lf 138554371768492) (lf 138554371768492)) (lf 3342685))) (node (node (node (lf 110511187370117) (lf 94569274638376) (lf 110511187370117) (lf 110511187370117)) (node (lf 1342130966965370914) (lf 806222408020246540) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 14430150867) (lf 7305703364793423233038) (lf 14430150867) (lf 14430150867)) (lf 113643749955258445950943288)) (node (node (lf 87971199107208) (lf 138553498501216) (lf 87971199107208) (lf 87971199107208)) (node (lf 106114751783085) (lf 13959618640) (lf 106114751783085) (lf 106114751783085)) (node (lf 12913288357932668993566) (lf 9445777885523826507802) (lf 12913288357932668993566) (lf 12913288357932668993566)) (lf 8657838145)) (node (node (lf 52229017165839) (lf 900818891990007836) (lf 52229017165839) (lf 52229017165839)) (node (lf 105016045559963) (lf 8117306057544056471560) (lf 105016045559963) (lf 105016045559963)) (node (lf 1099008067021611172) (lf 130852890460196) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3195179)) (node (node (lf 95119098552453) (lf 9298113870836938735660) (lf 95119098552453) (lf 95119098552453)) (node (lf 1581121) (lf 7305703363693911605260) (lf 1581121) (lf 1581121)) (node (lf 139654017630382) (lf 130856648556636) (lf 139654017630382) (lf 139654017630382)) (lf 3391859)))) (node (node (node (node (lf 155655) (lf 954848888547205148) (lf 155655) (lf 155655)) (node (lf 15503515811) (lf 1035937877941076026) (lf 15503515811) (lf 15503515811)) (node (lf 7121298999747529801888) (lf 8560181039900245147660) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 8657707057) (lf 8781641085360360095824) (lf 8657707057) (lf 8657707057))) (node (node (lf 148436083138566) (lf 138550008840236) (lf 148436083138566) (lf 148436083138566)) (node (lf 59927477723149) (lf 12013649934) (lf 59927477723149) (lf 59927477723149)) (node (lf 8120885333) (lf 8707800029585975410702) (lf 8120885333) (lf 8120885333)) (lf 114852675792889672658419772)) (node (node (lf 102265185853586) (lf 6420223625954293252120) (lf 102265185853586) (lf 102265185853586)) (node (lf 93091568025198314593337380) (lf 17181335680) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 70925010313297) (lf 8117414157129253093408) (lf 70925010313297) (lf 70925010313297)) (lf 3383707)) (node (node (lf 8191210140077751713934) (lf 8264898036627138740254) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 35738221912093) (lf 140746616209416) (lf 35738221912093) (lf 35738221912093)) (node (lf 8121032805) (lf 129754184122416) (lf 8121032805) (lf 8121032805)) (lf 3309885))) (node (node (node (lf 73733) (lf 116558433779736) (lf 73733) (lf 73733)) (node (lf 92919941079177) (lf 1035944475950366804) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912455614601) (lf 8707908114877520871436) (lf 114912455614601) (lf 114912455614601)) (lf 1728691)) (node (node (lf 5704491033) (lf 116560715481146) (lf 5704491033) (lf 5704491033)) (node (lf 3288719375) (lf 10737836064) (lf 3288719375) (lf 3288719375)) (node (lf 1810525) (lf 8117360110635189665818) (lf 1810525) (lf 1810525)) (lf 9445872513899808129212)) (node (node (lf 51129505521677) (lf 8412526029114077249560) (lf 51129505521677) (lf 51129505521677)) (node (lf 1564839) (lf 6493884492663606050824) (lf 1564839) (lf 1564839)) (node (lf 141302345474209) (lf 8191291205416773091360) (lf 141302345474209) (lf 141302345474209)) (lf 3326223)) (node (node (lf 106113677910169) (lf 1035937876733116456) (lf 106113677910169) (lf 106113677910169)) (node (lf 139101174472885) (lf 6051171644292049518604) (lf 139101174472885) (lf 139101174472885)) (node (lf 7449976939) (lf 108864268189756) (lf 7449976939) (lf 7449976939)) (lf 3178833))) (node (node (node (lf 11208302727) (lf 139648446742556) (lf 11208302727) (lf 11208302727)) (node (lf 8560081976655523119240) (lf 806222407751811080) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1712271) (lf 7674566188674247294990) (lf 1712271) (lf 1712271)) (lf 16443547861)) (node (node (lf 14429708439) (lf 15436677222) (lf 14429708439) (lf 14429708439)) (node (lf 8781505959783715618958) (lf 11811577904) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 138553297895580) (lf 7674737332057157451802) (lf 138553297895580) (lf 138553297895580)) (lf 8658083965)) (node (node (lf 990879889489084556) (lf 6641602571436743295004) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 16711622837) (lf 8559982879317617229832) (lf 16711622837) (lf 16711622837)) (node (lf 107598678076773038304280612) (lf 8707655926492527198244) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3211553)) (node (node (lf 11208532131) (lf 7084387488397454164012) (lf 11208532131) (lf 11208532131)) (node (lf 8523341871) (lf 87970325725196) (lf 8523341871) (lf 8523341871)) (node (lf 138554371768492) (lf 129755660517446) (lf 138554371768492) (lf 138554371768492)) (lf 3277151))) (node (node (node (lf 900812293645844612) (lf 13423149096) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 3288702989) (lf 9395658764) (lf 3288702989) (lf 3288702989)) (node (lf 1744981) (lf 8560136005003482988558) (lf 1744981) (lf 1744981)) (lf 1153058410315284712)) (node (node (lf 101165808427144) (lf 136354877866086) (lf 101165808427144) (lf 101165808427144)) (node (lf 864788446912544936) (lf 14764925020) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 17114587351) (lf 6936714450018637217824) (lf 17114587351) (lf 17114587351)) (lf 141304224751809)) (node (node (lf 88521357615255) (lf 7084387479601361141788) (lf 88521357615255) (lf 88521357615255)) (node (lf 1126003273486450842) (lf 96766150443016) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 131407277777123) (lf 8191246171619522560036) (lf 131407277777123) (lf 131407277777123)) (lf 3440943)) (node (node (lf 99517413499013) (lf 7896017207143898185774) (lf 99517413499013) (lf 99517413499013)) (node (lf 70922862567457) (lf 8560081960708442816524) (lf 70922862567457) (lf 70922862567457)) (node (lf 7449976881) (lf 130856782774366) (lf 7449976881) (lf 7449976881)) (lf 3449251)))) (node (node (node (node (lf 548883) (lf 954862082686738484) (lf 548883) (lf 548883)) (node (lf 8486285992611741450374) (lf 954873085050912832) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 9445602264933327044768) (lf 8191291194421656813580) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 2007267) (lf 9445777915210640457808) (lf 2007267) (lf 2007267))) (node (node (lf 11745353871) (lf 13423198254) (lf 11745353871) (lf 11745353871)) (node (lf 103915728511117) (lf 990890333842407438) (lf 103915728511117) (lf 103915728511117)) (node (lf 8120967253) (lf 8781713106670514438158) (lf 8120967253) (lf 8120967253)) (lf 139105067180221)) (node (node (lf 33537319477275) (lf 6641602569237720039448) (lf 33537319477275) (lf 33537319477275)) (node (lf 1098981675520925874) (lf 999907980940656710) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 6510223393) (lf 114359947362336) (lf 6510223393) (lf 6510223393)) (lf 3260681)) (node (node (lf 53328528793629) (lf 900822190659158046) (lf 53328528793629) (lf 53328528793629)) (node (lf 95507501207548606221221916) (lf 8560226073697495678984) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 128108608659657) (lf 8117459201921619902512) (lf 128108608659657) (lf 128108608659657)) (lf 3162439))) (node (node (node (lf 303109) (lf 92369446043676) (lf 303109) (lf 303109)) (node (lf 128104447402121) (lf 1117010368754810966) (lf 128104447402121) (lf 128104447402121)) (node (lf 114362699792520) (lf 9445804899425009385484) (lf 114362699792520) (lf 114362699792520)) (lf 8121131109)) (node (node (lf 10182981046451145162756) (lf 138550948364346) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 4228243471) (lf 936847139521822752) (lf 4228243471) (lf 4228243471)) (node (lf 68725718556701) (lf 103364428267546) (lf 68725718556701) (lf 68725718556701)) (lf 70927023726687)) (node (node (lf 6241624093) (lf 7822284261949826400280) (lf 6241624093) (lf 6241624093)) (node (lf 2023591) (lf 5682236760618164142088) (lf 2023591) (lf 2023591)) (node (lf 9445746397716005126304) (lf 8191345248612301635616) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3277077)) (node (node (lf 123705863938201) (lf 9150539916047970631720) (lf 123705863938201) (lf 123705863938201)) (node (lf 139100905906333) (lf 8117206980551277395980) (lf 139100905906333) (lf 139100905906333)) (node (lf 1941613) (lf 127555966140476) (lf 1941613) (lf 1941613)) (lf 3342673))) (node (node (node (lf 7305658333200028598407) (lf 105563719991326) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3959808045) (lf 9127223304) (lf 3959808045) (lf 3959808045)) (node (lf 1958111) (lf 6936714440123032567822) (lf 1958111) (lf 1958111)) (lf 1040503)) (node (node (lf 2214797321) (lf 123159530176596) (lf 2214797321) (lf 2214797321)) (node (lf 35737416622121) (lf 16577429564) (lf 35737416622121) (lf 35737416622121)) (node (lf 69825498701911) (lf 8191291202118238208026) (lf 69825498701911) (lf 69825498701911)) (lf 8658083905)) (node (node (lf 1302559) (lf 8264916049926136627228) (lf 1302559) (lf 1302559)) (node (lf 12416524441) (lf 6493974564656153624584) (lf 12416524441) (lf 12416524441)) (node (lf 134706081112293) (lf 8117414159328276348964) (lf 134706081112293) (lf 134706081112293)) (lf 3195173)) (node (node (lf 88253503491431971867082756) (lf 9298023798844391161900) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17114341567) (lf 6493992581253686394892) (lf 17114341567) (lf 17114341567)) (node (lf 7449960495) (lf 122059750096976) (lf 7449960495) (lf 7449960495)) (lf 3539297))) (node (node (node (lf 1155085) (lf 136350717116456) (lf 1155085) (lf 1155085)) (node (lf 7315234853) (lf 891811141905858572) (lf 7315234853) (lf 7315234853)) (node (lf 134155184283858) (lf 122055320911886) (lf 134155184283858) (lf 134155184283858)) (lf 1153058410315186360)) (node (node (lf 50031738724379) (lf 5829873772398985314328) (lf 50031738724379) (lf 50031738724379)) (node (lf 105564995944616) (lf 14899142750) (lf 105564995944616) (lf 105564995944616)) (node (lf 53332690051153) (lf 8191093047033168429088) (lf 53332690051153) (lf 53332690051153)) (lf 1157564759124410560)) (node (node (lf 88521357582479) (lf 1008916278163537948) (lf 88521357582479) (lf 88521357582479)) (node (lf 35738222026797) (lf 8707655911099364409352) (lf 35738222026797) (lf 35738222026797)) (node (lf 131407143297191) (lf 8191345250811324891172) (lf 131407143297191) (lf 131407143297191)) (lf 3391797)) (node (node (lf 8412526040113757855906) (lf 8264979113515059462196) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 106115691421857) (lf 7305757406889440149516) (lf 106115691421857) (lf 106115691421857)) (node (lf 8657952849) (lf 140753058660456) (lf 8657952849) (lf 8657952849)) (lf 3391869)))) (node (node (node (node (lf 1204357) (lf 1144037459110920259) (lf 1204357) (lf 1204357)) (node (lf 26940786647049) (lf 9150593972437638709312) (lf 26940786647049) (lf 26940786647049)) (node (lf 1468229559387742274) (lf 8560280119092047478796) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 2023651) (lf 8781695135152958406748) (lf 2023651) (lf 2023651))) (node (node (lf 221203) (lf 102266661453876) (lf 221203) (lf 221203)) (node (lf 130304812884133) (lf 806234503587856410) (lf 130304812884133) (lf 130304812884133)) (node (lf 1549291054145634328) (lf 7674584209669826576410) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 141304224653533)) (node (node (lf 6241361947) (lf 9297933715856727310360) (lf 6241361947) (lf 6241361947)) (node (lf 1515699) (lf 1112516665268830288) (lf 1515699) (lf 1515699)) (node (lf 123710025212113) (lf 129753110380576) (lf 123710025212113) (lf 123710025212113)) (lf 3244301)) (node (node (lf 10625612834976808796184) (lf 6420241649148895789096) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 106115557187757) (lf 8781641045777941495816) (lf 106115557187757) (lf 106115557187757)) (node (lf 128108608430249) (lf 8191291214212866113584) (lf 128108608430249) (lf 128108608430249)) (lf 3293511))) (node (node (node (lf 90169349832837) (lf 102265050841116) (lf 90169349832837) (lf 90169349832837)) (node (lf 101716168319113) (lf 1117019164847833190) (lf 101716168319113) (lf 101716168319113)) (node (lf 127557309112456) (lf 84671925010446) (lf 127557309112456) (lf 127557309112456)) (lf 7852564533)) (node (node (lf 10182981059645553180676) (lf 125357211287616) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 91277957943850287122137102) (lf 12013830180) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12839492372788973043740) (lf 108861986488346) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 141304358887615)) (node (node (lf 121506840682651) (lf 1117002668952191000) (lf 121506840682651) (lf 121506840682651)) (node (lf 3825639465) (lf 7674485120582419595272) (lf 3825639465) (lf 3825639465)) (node (lf 7181492323) (lf 8560289137286418513952) (lf 7181492323) (lf 7181492323)) (lf 3195163)) (node (node (lf 1008894837821505688) (lf 8486529186987256873000) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 9298023808194401632412) (lf 6936669403027247153164) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 68726792429613) (lf 8117459208518689669180) (lf 68726792429613) (lf 68726792429613)) (lf 3195229))) (node (node (node (lf 1188972292462395396) (lf 125354929586206) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1342104577880981538) (lf 999897532694511624) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 1712209) (lf 8191093037137563779086) (lf 1712209) (lf 1712209)) (lf 2089207)) (node (node (lf 2214797321) (lf 139652339056726) (lf 2214797321) (lf 2214797321)) (node (lf 4362477613) (lf 13288529990) (lf 4362477613) (lf 4362477613)) (node (lf 69825364418591) (lf 8707863086577828479002) (lf 69825364418591) (lf 69825364418591)) (lf 8658067553)) (node (node (lf 52229017165851) (lf 7822203199355556839452) (lf 52229017165851) (lf 52229017165851)) (node (lf 1531963) (lf 8560009900915381501960) (lf 1531963) (lf 1531963)) (node (lf 1099008067021611234) (lf 120957285662756) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3326245)) (node (node (lf 125905424130211) (lf 1035937877001551916) (lf 125905424130211) (lf 125905424130211)) (node (lf 12819226783) (lf 8117306059743079727116) (lf 12819226783) (lf 12819226783)) (node (lf 69826438291503) (lf 140751448047696) (lf 69826438291503) (lf 69826438291503)) (lf 3195245))) (node (node (node (lf 1206988891270258692) (lf 98967589650476) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 33538393350181) (lf 1071933684510515212) (lf 33538393350181) (lf 33538393350181)) (node (lf 6376054855) (lf 140747018862606) (lf 6376054855) (lf 6376054855)) (lf 16980598971)) (node (node (lf 10404368998033204142098) (lf 900805697581842456) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 417811) (lf 15570231400) (lf 417811) (lf 417811)) (node (lf 8657838175) (lf 7305703374689027883040) (lf 8657838175) (lf 8657838175)) (lf 3162371)) (node (node (lf 122606218076311) (lf 8265096193911231774748) (lf 122606218076311) (lf 122606218076311)) (node (lf 33539064504349) (lf 8781496930589865377800) (lf 33539064504349) (lf 33539064504349)) (node (lf 9076870068535266164902) (lf 9445732855025110859812) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3424567)) (node (node (lf 8412526040113757855876) (lf 954873084245606452) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 106115557171377) (lf 114358605185036) (lf 106115557171377) (lf 106115557171377)) (node (lf 7315726417) (lf 8117504250012521594950) (lf 7315726417) (lf 7315726417)) (lf 3383707))))) (node (node (node (node (node (lf 155653) (lf 783709902542848024) (lf 155653) (lf 155653)) (node (lf 11745435815) (lf 9371954894725486215220) (lf 11745435815) (lf 11745435815)) (node (lf 141300197695665) (lf 130851279847436) (lf 141300197695665) (lf 141300197695665)) (node (lf 8657903697) (lf 9445732873716808532038) (lf 8657903697) (lf 8657903697))) (node (node (lf 94568470126724) (lf 123156845821996) (lf 94568470126724) (lf 94568470126724)) (node (lf 33538124849165) (lf 792711603165724686) (lf 33538124849165) (lf 33538124849165)) (node (lf 1108007568553853078) (lf 8707754993589701623822) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 70926889492541)) (node (node (lf 86871888846994) (lf 6346391613663047041048) (lf 86871888846994) (lf 86871888846994)) (node (lf 1482805) (lf 15973376110) (lf 1482805) (lf 1482805)) (node (lf 6510321745) (lf 8707655924293503942688) (lf 6510321745) (lf 6510321745)) (lf 3318163)) (node (node (lf 8191210140627843104918) (lf 9150620974244193681436) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 35738221977645) (lf 127552476479496) (lf 35738221977645) (lf 35738221977645)) (node (lf 57731273498665) (lf 120958090969136) (lf 57731273498665) (lf 57731273498665)) (lf 3178813))) (node (node (node (lf 89070240841860) (lf 95667712540696) (lf 89070240841860) (lf 89070240841860)) (node (lf 89464347826477860678582308) (lf 963886881912307796) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 15503909063) (lf 8707863078881247084556) (lf 15503909063) (lf 15503909063)) (lf 2056371)) (node (node (lf 945853788618670227) (lf 138550545711156) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1062952877965025420) (lf 1112511164086730778) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 8255152219) (lf 96767358402586) (lf 8255152219) (lf 8255152219)) (lf 139104127525053)) (node (node (lf 4093911069) (lf 900818891721572376) (lf 4093911069) (lf 4093911069)) (node (lf 1564851) (lf 1112519965414375528) (lf 1564851) (lf 1564851)) (node (lf 141302345490593) (lf 8560181050895361425440) (lf 141302345490593) (lf 141302345490593)) (lf 3211535)) (node (node (lf 88521357631641) (lf 954873083440300072) (lf 88521357631641) (lf 88521357631641)) (node (lf 139100906021037) (lf 8781713103371979554824) (lf 139100906021037) (lf 139100906021037)) (node (lf 1049465172316979368) (lf 8781641067768174051376) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3260747))) (node (node (node (lf 4764852231) (lf 125354795368476) (lf 4764852231) (lf 4764852231)) (node (lf 128104984289417) (lf 9372063005305799114848) (lf 128104984289417) (lf 128104984289417)) (node (lf 1712327) (lf 6493974567954688507918) (lf 1712327) (lf 1712327)) (lf 16980549861)) (node (node (lf 10671562903) (lf 14362935382) (lf 10671562903) (lf 10671562903)) (node (lf 855780697969049742) (lf 1112503468176310308) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 123160135106716) (lf 129752707727386) (lf 123160135106716) (lf 123160135106716)) (lf 9408965512754617893054)) (node (node (lf 121506840682637) (lf 7822176177757792567324) (lf 121506840682637) (lf 121506840682637)) (node (lf 12953526453) (lf 84671522357256) (lf 12953526453) (lf 12953526453)) (node (lf 59930162520101) (lf 7674638258362913259556) (lf 59930162520101) (lf 59930162520101)) (lf 3440927)) (node (node (lf 1335331) (lf 900818893063749676) (lf 1335331) (lf 1335331)) (node (lf 4228341807) (lf 8781343810401557757964) (lf 4228341807) (lf 4228341807)) (node (lf 15906668716) (lf 120959567364166) (lf 15906668716) (lf 15906668716)) (lf 3162463))) (node (node (node (lf 110512261243017) (lf 95668786282536) (lf 110512261243017) (lf 110512261243017)) (node (lf 1417261) (lf 806229005090111500) (lf 1417261) (lf 1417261)) (node (lf 14295916691) (lf 7674638246268285353998) (lf 14295916691) (lf 14295916691)) (lf 141303956283625)) (node (node (lf 101165808427158) (lf 139653010145376) (lf 101165808427158) (lf 101165808427158)) (node (lf 106114751783081) (lf 16577593424) (lf 106114751783081) (lf 106114751783081)) (node (lf 17114603743) (lf 8781713113267584204826) (lf 17114603743) (lf 17114603743)) (lf 141304359002361)) (node (node (lf 17044242358287) (lf 7822230220953321111580) (lf 17044242358287) (lf 17044242358287)) (node (lf 138001528610971) (lf 8191093033839028895752) (lf 138001528610971) (lf 138001528610971)) (node (lf 1892455) (lf 140748495257636) (lf 1892455) (lf 1892455)) (lf 3244331)) (node (node (lf 125905692598437) (lf 9371909854331165917228) (lf 125905692598437) (lf 125905692598437)) (node (lf 35738222010401) (lf 7674638245168773726220) (lf 35738222010401) (lf 35738222010401)) (node (lf 7449976937) (lf 140752253354076) (lf 7449976937) (lf 7449976937)) (lf 3252619)))) (node (node (node (node (lf 286727) (lf 1134992876326379548) (lf 286727) (lf 286727)) (node (lf 11745419399) (lf 8412670162993851039802) (lf 11745419399) (lf 11745419399)) (node (lf 9445602264933595545776) (lf 8707754992490189996044) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 111830139851395718072385586) (lf 9445723872015111913552) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 148437156880390) (lf 139649520484396) (lf 148437156880390) (lf 148437156880390)) (node (lf 103915728511141) (lf 9530433550) (lf 103915728511141) (lf 103915728511141)) (node (lf 8120967255) (lf 8560280120191559106574) (lf 8120967255) (lf 8120967255)) (lf 114852675792889672658288700)) (node (node (lf 1286173) (lf 7822176175558769311768) (lf 1286173) (lf 1286173)) (node (lf 134702591025317) (lf 17181892736) (lf 134702591025317) (lf 134702591025317)) (node (lf 53332555735073) (lf 8560136014899087638560) (lf 53332555735073) (lf 53332555735073)) (lf 3178761)) (node (node (lf 1318945) (lf 6420241643651337650206) (lf 1318945) (lf 1318945)) (node (lf 68723839311917) (lf 8707754990291166740488) (lf 68723839311917) (lf 68723839311917)) (node (lf 7047258153) (lf 130853695766576) (lf 7047258153) (lf 7047258153)) (lf 3350935))) (node (node (node (lf 2483101701) (lf 123155503644696) (lf 2483101701) (lf 2483101701)) (node (lf 128104447402149) (lf 1117009269243183188) (lf 128104447402149) (lf 128104447402149)) (node (lf 128106595147913) (lf 8781695091172493295628) (lf 128106595147913) (lf 128106595147913)) (lf 9224480056518695862450)) (node (node (lf 5704687641) (lf 123157785346106) (lf 5704687641) (lf 5704687641)) (node (lf 7449485359) (lf 12013797408) (lf 7449485359) (lf 7449485359)) (node (lf 68725987057749) (lf 8191147086930162090010) (lf 68725987057749) (lf 68725987057749)) (lf 9335178535360133824700)) (node (node (lf 51131384602653) (lf 900822190256504856) (lf 51131384602653) (lf 51131384602653)) (node (lf 1564823) (lf 76974940848136) (lf 1564823) (lf 1564823)) (node (lf 141302345375905) (lf 8560226086891635212320) (lf 141302345375905) (lf 141302345375905)) (lf 3178773)) (node (node (lf 123705863954585) (lf 1117002670025932840) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115557073053) (lf 6493893502061884063756) (lf 106115557073053) (lf 106115557073053)) (node (lf 8255283307) (lf 114361826410556) (lf 8255283307) (lf 8255283307)) (lf 3211601))) (node (node (node (lf 13355786375) (lf 94568603549726) (lf 13355786375) (lf 13355786375)) (node (lf 8560118009301034123400) (lf 806229004821676040) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1827015) (lf 8117288046444081840142) (lf 1827015) (lf 1827015)) (lf 16443547829)) (node (node (lf 7895918115861830975622) (lf 16644636792) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1071961176664227982) (lf 12013928496) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1826911) (lf 8191246166121964421146) (lf 1826911) (lf 1826911)) (lf 70927023841345)) (node (node (lf 990895282853224602) (lf 6862963500321660567580) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 12953526441) (lf 8707556831907562078216) (lf 12953526441) (lf 12953526441)) (node (lf 130307766132963) (lf 8781442902787499622436) (lf 130307766132963) (lf 130307766132963)) (lf 3277089)) (node (node (lf 15235063971) (lf 900822191598682156) (lf 15235063971) (lf 15235063971)) (node (lf 12953575611) (lf 7674566187574735667212) (lf 12953575611) (lf 12953575611)) (node (lf 1957999) (lf 130855172161606) (lf 1957999) (lf 1957999)) (lf 3318163))) (node (node (node (lf 7379454317793297612932) (lf 123156577386536) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 7315267629) (lf 12013633548) (lf 7315267629) (lf 7315267629)) (node (lf 761941) (lf 108861181181966) (lf 761941) (lf 761941)) (lf 9445854497302812360888)) (node (node (lf 1269787) (lf 138555109113976) (lf 1269787) (lf 1269787)) (node (lf 97318457409704) (lf 16577691740) (lf 97318457409704) (lf 97318457409704)) (node (lf 1144037465621446814) (lf 90170691190816) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 141304224555201)) (node (node (lf 88521357615247) (lf 900822190524940316) (lf 88521357615247) (lf 88521357615247)) (node (lf 1126004372998078618) (lf 7305703361494888349704) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 128108608643271) (lf 8117504231320823922724) (lf 128108608643271) (lf 128108608643271)) (lf 3178801)) (node (node (lf 125906229502117) (lf 8412526041208705155118) (lf 125906229502117) (lf 125906229502117)) (node (lf 70922862469153) (lf 8707655913298387664908) (lf 70922862469153) (lf 70922862469153)) (node (lf 8657952873) (lf 140752387571806) (lf 8657952873) (lf 8657952873)) (lf 3187075)))) (node (node (node (node (lf 548899) (lf 1008911876090257472) (lf 548899) (lf 548899)) (node (lf 1384489) (lf 8265096213702441074752) (lf 1384489) (lf 1384489)) (node (lf 9445602263833815416992) (lf 8781587004781436207116) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 2007251) (lf 8781713142954398154832) (lf 2007251) (lf 2007251))) (node (node (lf 95668115988614) (lf 116559910174766) (lf 95668115988614) (lf 95668115988614)) (node (lf 130304812916909) (lf 1044933529370951694) (lf 130304812916909) (lf 130304812916909)) (node (lf 6510256153) (lf 87971265249306) (lf 6510256153) (lf 6510256153)) (lf 141304224719085)) (node (node (lf 51129505521691) (lf 900814493674995736) (lf 51129505521691) (lf 51129505521691)) (node (lf 1098979476296319140) (lf 1112516664597741638) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 8657838113) (lf 120957017227296) (lf 8657838113) (lf 8657838113)) (lf 3326217)) (node (node (lf 35736342749209) (lf 1035937876062027806) (lf 35736342749209) (lf 35736342749209)) (node (lf 95509714816837451367415836) (lf 8781587002582412951560) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 128108608659625) (lf 8191246178216592326704) (lf 128108608659625) (lf 128108608659625)) (lf 3211591))) (node (node (node (lf 9463472261) (lf 94568469331996) (lf 9463472261) (lf 9463472261)) (node (lf 101716705222821) (lf 1035951073020133472) (lf 101716705222821) (lf 101716705222821)) (node (lf 1044949476249747592) (lf 6051225688587089690638) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 8121131061)) (node (node (lf 10182981059645553180690) (lf 13423345728) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 7449600047) (lf 1062947929088426016) (lf 7449600047) (lf 7449600047)) (node (lf 12839492374438441861204) (lf 8117414153830718210074) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 115457138711704186634747966)) (node (node (lf 51131384569869) (lf 954873082366558232) (lf 51131384569869) (lf 51131384569869)) (node (lf 2023575) (lf 5903597689503081414664) (lf 2023575) (lf 2023575)) (node (lf 1153045214564843680) (lf 8560280130087163756576) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3293461)) (node (node (lf 123708011454621) (lf 8265105207707556298792) (lf 123708011454621) (lf 123708011454621)) (node (lf 7084401006900703232156) (lf 8190993956846249820172) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 8389501035) (lf 129754989428796) (lf 8389501035) (lf 8389501035)) (lf 3227993))) (node (node (node (lf 1122313) (lf 13423067166) (lf 1122313) (lf 1122313)) (node (lf 3959791651) (lf 12013600776) (lf 3959791651) (lf 3959791651)) (node (lf 1826959) (lf 90169483231246) (lf 1826959) (lf 1826959)) (lf 974951)) (node (node (lf 270361) (lf 125358553464916) (lf 270361) (lf 270361)) (node (lf 3288719401) (lf 891816092325429308) (lf 3288719401) (lf 3288719401)) (node (lf 53332690001951) (lf 8781587012478017601562) (lf 53332690001951) (lf 53332690001951)) (lf 8658067577)) (node (node (lf 18144022454295) (lf 9297933718055750565916) (lf 18144022454295) (lf 18144022454295)) (node (lf 16711622825) (lf 87970057289736) (lf 16711622825) (lf 16711622825)) (node (lf 130307766132901) (lf 8781496945983028166692) (lf 130307766132901) (lf 130307766132901)) (lf 3227941)) (node (node (lf 88255274378863047984037892) (lf 954873083708735532) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819325103) (lf 90169349013516) (lf 12819325103) (lf 12819325103)) (node (lf 8523735143) (lf 127557308317776) (lf 8523735143) (lf 8523735143)) (lf 3391845))) (node (node (node (lf 147336437276676) (lf 138549740404776) (lf 147336437276676) (lf 147336437276676)) (node (lf 4094009357) (lf 990890333708189708) (lf 4094009357) (lf 4094009357)) (node (lf 16376307922) (lf 127552879132686) (lf 16376307922) (lf 16376307922)) (lf 8523849851)) (node (node (lf 50031738740763) (lf 6420169582758764707864) (lf 50031738740763) (lf 50031738740763)) (node (lf 434227) (lf 16577708126) (lf 434227) (lf 434227)) (node (lf 70925010329693) (lf 8560027928508030550048) (lf 70925010329693) (lf 70925010329693)) (lf 1157564759124213952)) (node (node (lf 105014166282383) (lf 1117002669220626460) (lf 105014166282383) (lf 105014166282383)) (node (lf 35738222026781) (lf 103363220307976) (lf 35738222026781) (lf 35738222026781)) (node (lf 9076870068535266394310) (lf 8707854084876131860516) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3522869)) (node (node (lf 8412490009117514285188) (lf 9297996781644673400884) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 106115691323553) (lf 8117414146134136815628) (lf 106115691323553) (lf 106115691323553)) (node (lf 8657952817) (lf 130857722298476) (lf 8657952817) (lf 8657952817)) (lf 3416479)))) (node (node (node (node (lf 1335429) (lf 85772107743256) (lf 1335429) (lf 1335429)) (node (lf 57727649128485) (lf 9298167925027583557696) (lf 57727649128485) (lf 57727649128485)) (node (lf 1468220762288046086) (lf 8707854071681992327180) (lf 1468220762288046086) (lf 1468220762288046086)) (node (lf 2023635) (lf 8781713149551467921500) (lf 2023635) (lf 2023635))) (node (node (lf 679955) (lf 105565196386356) (lf 679955) (lf 679955)) (node (lf 130303739076749) (lf 846775146571595802) (lf 130303739076749) (lf 130303739076749)) (node (lf 1549304248956272664) (lf 8117306067439661121562) (lf 1549304248956272664) (lf 1549304248956272664)) (lf 141304224653501)) (node (node (lf 33537051025421) (lf 9371720692151699734552) (lf 33537051025421) (lf 33537051025421)) (node (lf 1564857) (lf 1062963873282097232) (lf 1564857) (lf 1564857)) (node (lf 141302345490653) (lf 130852622024736) (lf 141302345490653) (lf 141302345490653)) (lf 3260685)) (node (node (lf 10625756950164884652056) (lf 900814494748737576) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 106115557187741) (lf 8707863076682223829000) (lf 106115557187741) (lf 106115557187741)) (node (lf 136904835899593) (lf 8560226095687728234544) (lf 136904835899593) (lf 136904835899593)) (lf 3342663))) (node (node (node (lf 1006706695) (lf 105563585773596) (lf 1006706695) (lf 1006706695)) (node (lf 128105521160357) (lf 8412724220483030745172) (lf 128105521160357) (lf 128105521160357)) (node (lf 745539) (lf 7305604285601620901902) (lf 745539) (lf 745539)) (lf 16980582645)) (node (node (lf 2080579607) (lf 136352327729216) (lf 2080579607) (lf 2080579607)) (node (lf 97318524477583) (lf 11006828580) (lf 97318524477583) (lf 97318524477583)) (node (lf 12839492374438441811996) (lf 114359544709146) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 9445881521099734106334)) (node (node (lf 103914386186381) (lf 1135017067461705752) (lf 103914386186381) (lf 103914386186381)) (node (lf 8120639541) (lf 8190993954647226564616) (lf 8120639541) (lf 8120639541)) (node (lf 15504023779) (lf 8781650066171335786528) (lf 15504023779) (lf 15504023779)) (lf 3244315)) (node (node (lf 8265006124671624773784) (lf 9150611973642008690728) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 9298010295745849426076) (lf 84671790792716) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 13429788191944845590572) (lf 8560181066288524214332) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3244381))) (node (node (node (lf 9740061028098481635332) (lf 136350046027806) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1342130966160048162) (lf 1062947927477813256) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 22549364817) (lf 8707601871202370748430) (lf 22549364817) (lf 22549364817)) (lf 2023655)) (node (node (lf 88520954929289) (lf 125359358771296) (lf 88520954929289) (lf 88520954929289)) (node (lf 4362477609) (lf 16577511494) (lf 4362477609) (lf 4362477609)) (node (lf 12913288357932669026390) (lf 8781650062872800903194) (lf 12913288357932669026390) (lf 12913288357932669026390)) (lf 8658067521)) (node (node (lf 18144022421519) (lf 7895990175650529263644) (lf 18144022421519) (lf 18144022421519)) (node (lf 4094124059) (lf 6493992579054663139336) (lf 4094124059) (lf 4094124059)) (node (lf 1062977070778040484) (lf 122056797306916) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3375401)) (node (node (lf 99517413499043) (lf 1117002670294368300) (lf 99517413499043) (lf 99517413499043)) (node (lf 17114325167) (lf 8707601870102859120652) (lf 17114325167) (lf 17114325167)) (node (lf 13503584176538450182190) (lf 122060555403356) (lf 13503584176538450182190) (lf 13503584176538450182190)) (lf 3342701))) (node (node (node (lf 94568470126724) (lf 102266124582956) (lf 94568470126724) (lf 94568470126724)) (node (lf 26941055082509) (lf 1071955127001006092) (lf 26941055082509) (lf 26941055082509)) (node (lf 122609976631495) (lf 7674737325460087685134) (lf 122609976631495) (lf 122609976631495)) (lf 17114816699)) (node (node (lf 10404369013426501156891) (lf 7822122132363240767512) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1482931) (lf 16577790056) (lf 1482931) (lf 1482931)) (node (lf 6510338081) (lf 7674638256163890004000) (lf 6510338081) (lf 6510338081)) (lf 3195139)) (node (node (lf 105014032031887) (lf 9150539909450900865052) (lf 105014032031887) (lf 105014032031887)) (node (lf 68723570860085) (lf 108860778528776) (lf 68723570860085) (lf 68723570860085)) (node (lf 9076870067985174806694) (lf 9445804912619148918820) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3522871)) (node (node (lf 3154452519) (lf 1008916279774150708) (lf 3154452519) (lf 3154452519)) (node (lf 106115557105825) (lf 120955675049996) (lf 106115557105825) (lf 106115557105825)) (node (lf 7315726385) (lf 8191291226307494019142) (lf 7315726385) (lf 7315726385)) (lf 3408255))))) (node (node (node (node (node (lf 286725) (lf 774704902311346204) (lf 286725) (lf 286725)) (node (lf 15503532199) (lf 8265006138411358617658) (lf 15503532199) (lf 15503532199)) (node (lf 141300197695649) (lf 140746884644876) (lf 141300197695649) (lf 141300197695649)) (node (lf 8657903665) (lf 9445777909713082318918) (lf 8657903665) (lf 8657903665))) (node (node (lf 1171471) (lf 125355869110316) (lf 1171471) (lf 1171471)) (node (lf 59927477723173) (lf 792711607729127438) (lf 59927477723173) (lf 59927477723173)) (node (lf 9076798001593970114710) (lf 8191291195521168441358) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 70926889361469)) (node (node (lf 102265185861787) (lf 8264852997332330070040) (lf 102265185861787) (lf 102265185861787)) (node (lf 4094107701) (lf 15972884590) (lf 4094107701) (lf 4094107701)) (node (lf 8657838173) (lf 8781442900588476366880) (lf 8657838173) (lf 8657838173)) (lf 3326211)) (node (node (lf 8191210140627843104910) (lf 9298275991627431346204) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 35738221977629) (lf 129751499767816) (lf 35738221977629) (lf 35738221977629)) (node (lf 8121032807) (lf 122057602613296) (lf 8121032807) (lf 8121032807)) (lf 3195197))) (node (node (node (lf 1089541) (lf 105563317338136) (lf 1089541) (lf 1089541)) (node (lf 89464347826477860678582280) (lf 1008922878186094676) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1035945575462789254) (lf 8781650055176219508748) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 1859795)) (node (node (lf 1946361875) (lf 105565599039546) (lf 1946361875) (lf 1946361875)) (node (lf 1062952877763625100) (lf 1062947928685772826) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 6241869851) (lf 7305703371390492999706) (lf 6241869851) (lf 6241869851)) (lf 9445872513900345131196)) (node (node (lf 6241394717) (lf 7822230218754297856024) (lf 6241394717) (lf 6241394717)) (node (lf 1466535) (lf 1153057309863182440) (lf 1466535) (lf 1466535)) (node (lf 141302345474257) (lf 8707755003485306273824) (lf 141302345474257) (lf 141302345474257)) (lf 3244303)) (node (node (lf 106113677910173) (lf 1008916278968844328) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115557138605) (lf 9445795890026731372552) (lf 106115557138605) (lf 106115557138605)) (node (lf 1117020816129196200) (lf 8781650074967428808752) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3293515))) (node (node (node (lf 9597689991) (lf 136349911810076) (lf 9597689991) (lf 9597689991)) (node (lf 128105521160329) (lf 9150621013826612281444) (lf 128105521160329) (lf 128105521160329)) (node (lf 1827025) (lf 87970459942926) (lf 1827025) (lf 1827025)) (lf 16980549845)) (node (node (lf 14429659287) (lf 15034024032) (lf 14429659287) (lf 14429659287)) (node (lf 1071953480082833550) (lf 990890335318802468) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1135030266232471708) (lf 130852219371546) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 2105473)) (node (node (lf 121508719763613) (lf 8486258964412544385052) (lf 121508719763613) (lf 121508719763613)) (node (lf 12416622761) (lf 7674539163777948139528) (lf 12416622761) (lf 12416622761)) (node (lf 59930430971941) (lf 8117360116132747804708) (lf 59930430971941) (lf 59930430971941)) (lf 3490079)) (node (node (lf 303139) (lf 7822230229749414133804) (lf 303139) (lf 303139)) (node (lf 4228341791) (lf 9445426597056309575692) (lf 4228341791) (lf 4228341791)) (node (lf 16913375404) (lf 122059079008326) (lf 16913375404) (lf 16913375404)) (lf 3211615))) (node (node (node (lf 756688309476966532) (lf 98967321215016) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 3288703013) (lf 1112473779751305228) (lf 3288703013) (lf 3288703013)) (node (lf 14430134419) (lf 8781442890692871716878) (lf 14430134419) (lf 14430134419)) (lf 136905641238713)) (node (node (lf 101165338640520) (lf 126459138850916) (lf 101165338640520) (lf 101165338640520)) (node (lf 106114751766697) (lf 14764703795) (lf 106114751766697) (lf 106114751766697)) (node (lf 15101321375) (lf 9445804907121590779930) (lf 15101321375) (lf 15101321375)) (lf 141304359002305)) (node (node (lf 52228882915343) (lf 7896017197248293535772) (lf 52228882915343) (lf 52228882915343)) (node (lf 855787295844221082) (lf 8707601867903835865096) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 61029942616135) (lf 7674737337554715590692) (lf 61029942616135) (lf 61029942616135)) (lf 3309867)) (node (node (lf 125906229469349) (lf 9298167914032467279916) (lf 125906229469349) (lf 125906229469349)) (node (lf 35738221944865) (lf 8117360102938608271372) (lf 35738221944865) (lf 35738221944865)) (node (lf 8657952877) (lf 127558247841886) (lf 8657952877) (lf 8657952877)) (lf 3408249)))) (node (node (node (node (lf 548871) (lf 864785690951942188) (lf 548871) (lf 548871)) (node (lf 15503581351) (lf 9150539925943575281722) (lf 15503581351) (lf 15503581351)) (node (lf 9445602264933595545760) (lf 9445624755439914237964) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 2023669) (lf 8560289163674697580624) (lf 2023669) (lf 2023669))) (node (node (lf 148437157003279) (lf 98967723868206) (lf 148437157003279) (lf 148437157003279)) (node (lf 97318390243469) (lf 16577052686) (lf 97318390243469) (lf 97318390243469)) (node (lf 6510272537) (lf 8707854072781503954958) (lf 6510272537) (lf 6510272537)) (lf 141304224768237)) (node (node (lf 2214830107) (lf 8412471985918548705304) (lf 2214830107) (lf 2214830107)) (node (lf 846777897163571364) (lf 936857586157355078) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 70925010313249) (lf 8781496943784004911136) (lf 70925010313249) (lf 70925010313249)) (lf 3211529)) (node (node (lf 18144022470681) (lf 8264916051025648255006) (lf 18144022470681) (lf 18144022470681)) (node (lf 33538661785629) (lf 8117504215927661133832) (lf 33538661785629) (lf 33538661785629)) (node (lf 66527500738601) (lf 140749300564016) (lf 66527500738601) (lf 66527500738601)) (lf 3440961))) (node (node (node (lf 106501) (lf 125354526933016) (lf 106501) (lf 106501)) (node (lf 97318121824393) (lf 1144030867007455316) (lf 97318121824393) (lf 97318121824393)) (node (lf 128107132035209) (lf 8781713105571002810380) (lf 128107132035209) (lf 128107132035209)) (lf 2007157)) (node (node (lf 5704687645) (lf 125356808634426) (lf 5704687645) (lf 5704687645)) (node (lf 61026184060943) (lf 16577200160) (lf 61026184060943) (lf 61026184060943)) (node (lf 53332555767837) (lf 8707655920994969059354) (lf 53332555767837) (lf 53332555767837)) (lf 9445872510601273245884)) (node (node (lf 4093878285) (lf 7822257240352062128152) (lf 4093878285) (lf 4093878285)) (node (lf 2023615) (lf 7674476113383164837896) (lf 2023615) (lf 2023615)) (node (lf 1153045214564942032) (lf 8707800039481580060704) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3195157)) (node (node (lf 123708011454623) (lf 7896161319033439420456) (lf 123708011454623) (lf 123708011454623)) (node (lf 139101174472861) (lf 78074720927756) (lf 139101174472861) (lf 139101174472861)) (node (lf 893035) (lf 120958896275516) (lf 893035) (lf 893035)) (lf 3244369))) (node (node (node (lf 11208351879) (lf 95668115193886) (lf 11208351879) (lf 11208351879)) (node (lf 8560118009301034107016) (lf 806241099449761800) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1958087) (lf 8781370833098833657870) (lf 1958087) (lf 1958087)) (lf 16443416757)) (node (node (lf 1253401) (lf 16913072252) (lf 1253401) (lf 1253401)) (node (lf 1450033) (lf 11812134960) (lf 1450033) (lf 1450033)) (node (lf 53332690034775) (lf 8560181047596826542106) (lf 53332690034775) (lf 53332690034775)) (lf 8658083961)) (node (node (lf 990895282651873420) (lf 7084324429206577840156) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953526425) (lf 8781343808202534502408) (lf 12953526425) (lf 12953526425)) (node (lf 128108474425509) (lf 103365099356196) (lf 128108474425509) (lf 128108474425509)) (lf 3326241)) (node (node (lf 1351717) (lf 9297996777246626889772) (lf 1351717) (lf 1351717)) (node (lf 12953575599) (lf 8117288045344570212364) (lf 12953575599) (lf 12953575599)) (node (lf 7449960551) (lf 140750776959046) (lf 7449960551) (lf 7449960551)) (lf 3342687))) (node (node (node (lf 900812294652502150) (lf 125355600674856) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 4094009381) (lf 9396215820) (lf 4094009381) (lf 4094009381)) (node (lf 134155184283858) (lf 114358739402766) (lf 134155184283858) (lf 134155184283858)) (lf 1153058410315284664)) (node (node (lf 32437673631771) (lf 139654620758136) (lf 32437673631771) (lf 32437673631771)) (node (lf 105564995961004) (lf 14898937907) (lf 105564995961004) (lf 105564995961004)) (node (lf 1843297) (lf 7305649331493499338784) (lf 1843297) (lf 1843297)) (lf 141303956119745)) (node (node (lf 105014166282395) (lf 7822284264148849655836) (lf 105014166282395) (lf 105014166282395)) (node (lf 1548349) (lf 7674638242969750470664) (lf 1548349) (lf 1548349)) (node (lf 131407277777063) (lf 8191291207615796346916) (lf 131407277777063) (lf 131407277777063)) (lf 3211569)) (node (node (lf 125906229436549) (lf 8265096203806836424750) (lf 125906229436549) (lf 125906229436549)) (node (lf 96718788228421268019740704) (lf 8781442889593360089100) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7449944145) (lf 129757942218856) (lf 7449944145) (lf 7449944145)) (lf 3219847)))) (node (node (node (node (lf 9518817198302440767492) (lf 123158724870211) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 22542605918217) (lf 9298113881832055013440) (lf 22542605918217) (lf 22542605918217)) (node (lf 581699) (lf 9445669791436188024844) (lf 581699) (lf 581699)) (node (lf 2007219) (lf 8560289170271767347292) (lf 2007219) (lf 2007219))) (node (node (lf 1204243) (lf 117659421818926) (lf 1204243) (lf 1204243)) (node (lf 130304007577741) (lf 1062947927880466446) (lf 130304007577741) (lf 130304007577741)) (node (lf 8120967193) (lf 8560009910810986151962) (lf 8120967193) (lf 8120967193)) (lf 141304224719069)) (node (node (lf 1946378253) (lf 7822194189957278826520) (lf 1946378253) (lf 1946378253)) (node (lf 1098981675319574692) (lf 1062958375723958342) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 70925010214945) (lf 122056528871456) (lf 70925010214945) (lf 70925010214945)) (lf 3178765)) (node (node (lf 53328528793625) (lf 9150539910550412492830) (lf 53328528793625) (lf 53328528793625)) (node (lf 95509714830349899516968988) (lf 9445669789237164769288) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 136904835915977) (lf 8560181059691454447664) (lf 136904835915977) (lf 136904835915977)) (lf 3227975))) (node (node (node (lf 11074084997) (lf 95667980976156) (lf 11074084997) (lf 11074084997)) (node (lf 97318121808009) (lf 1117015866312949856) (lf 97318121808009) (lf 97318121808009)) (node (lf 127556839325832) (lf 6493947546356924235790) (lf 127556839325832) (lf 127556839325832)) (lf 8389566549)) (node (node (lf 10182981059645284696068) (lf 116561118134336) (lf 10182981059645284696068) (lf 10182981059645284696068)) (node (lf 7449468943) (lf 846775147242684452) (lf 7449468943) (lf 7449468943)) (node (lf 12839366271999406669852) (lf 8560136011600552755226) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 141304358985967)) (node (node (lf 88521223397517) (lf 963880281621315608) (lf 88521223397517) (lf 88521223397517)) (node (lf 9076653869361316282518) (lf 78074452492296) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1153045214430625952) (lf 8707854082677108604960) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3326229)) (node (node (lf 123708011454617) (lf 9150548923247225389096) (lf 123708011454617) (lf 123708011454617)) (node (lf 9298023808194401697964) (lf 8559928838321111941132) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 8389501029) (lf 130854501072956) (lf 8389501029) (lf 8389501029)) (lf 3277145))) (node (node (node (lf 9740061028098481635332) (lf 117658348077086) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 7181017123) (lf 16577003528) (lf 7181017123) (lf 7181017123)) (node (lf 1958031) (lf 7674584203072756809742) (lf 1958031) (lf 1958031)) (lf 974935)) (node (node (lf 204809) (lf 138552693194836) (lf 204809) (lf 204809)) (node (lf 4362477615) (lf 13288128563) (lf 4362477615) (lf 4362477615)) (node (lf 69825498701855) (lf 8707854079378573721626) (lf 69825498701855) (lf 69825498701855)) (lf 70926889590881)) (node (node (lf 18144022454287) (lf 9371720694350722990108) (lf 18144022454287) (lf 18144022454287)) (node (lf 16711622809) (lf 7305631303900850290696) (lf 16711622809) (lf 16711622809)) (node (lf 134705812644005) (lf 108862657576996) (lf 134705812644005) (lf 134705812644005)) (lf 3260709)) (node (node (lf 88255274414894044026257412) (lf 963880282963492908) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12819325087) (lf 7305649320498383061004) (lf 12819325087) (lf 12819325087)) (node (lf 7449927727) (lf 129756331606096) (lf 7449927727) (lf 7449927727)) (lf 3408231))) (node (node (node (lf 147337511018500) (lf 139649252048936) (lf 147337511018500) (lf 147337511018500)) (node (lf 7315365933) (lf 999897532962947084) (lf 7315365933) (lf 7315365933)) (node (lf 134155184283858) (lf 129751902421006) (lf 134155184283858) (lf 134155184283858)) (lf 8389615675)) (node (node (lf 50031738707987) (lf 6641530511643681980440) (lf 50031738707987) (lf 50031738707987)) (node (lf 483379) (lf 15570108467) (lf 483379) (lf 483379)) (node (lf 53332690051105) (lf 8781388857392947822624) (lf 53332690051105) (lf 53332690051105)) (lf 1157564758855778496)) (node (node (lf 122608365609119) (lf 1135017067730141212) (lf 122608365609119) (lf 122608365609119)) (node (lf 68723839311931) (lf 8117414143935113560072) (lf 68723839311931) (lf 68723839311931)) (node (lf 9076870068535266394278) (lf 8781641061171104284708) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3359031)) (node (node (lf 8412526037914533249156) (lf 8265006135112823734324) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 141300197744817) (lf 8560136003903971360780) (lf 141300197744817) (lf 141300197744817)) (node (lf 7449747505) (lf 140753327095916) (lf 7449747505) (lf 7449747505)) (lf 3441021)))) (node (node (node (node (lf 1204359) (lf 86871619387416) (lf 1204359) (lf 1204359)) (node (lf 31338833158153) (lf 9371954901322555981888) (lf 31338833158153) (lf 31338833158153)) (node (lf 1468229558381068294) (lf 8781641047976964751372) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 2023603) (lf 8781713150650979549278) (lf 2023603) (lf 2023603))) (node (node (lf 10403111059) (lf 13423247412) (lf 10403111059) (lf 10403111059)) (node (lf 130304812884109) (lf 12013748250) (lf 130304812884109) (lf 130304812884109)) (node (lf 1549304248956256280) (lf 8191093043734633545754) (lf 1549304248956256280) (lf 1549304248956256280)) (lf 141304224522429)) (node (node (lf 51129237069837) (lf 7084333434206809341976) (lf 51129237069837) (lf 51129237069837)) (node (lf 1515687) (lf 1062970470351863900) (lf 1515687) (lf 1515687)) (node (lf 123710025212065) (lf 140748226822176) (lf 123710025212065) (lf 123710025212065)) (lf 3293453)) (node (node (lf 87046201075363972919820312) (lf 900818892795314216) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 139101174472891) (lf 8781650052977196253192) (lf 139101174472891) (lf 139101174472891)) (node (lf 136904835899561) (lf 8781587024572645507120) (lf 136904835899561) (lf 136904835899561)) (lf 3162443))) (node (node (node (lf 4764803079) (lf 13423050780) (lf 4764803079) (lf 4764803079)) (node (lf 128104447385737) (lf 9150593983432754987092) (lf 128104447385737) (lf 128104447385737)) (node (lf 876611) (lf 7674539167076483022862) (lf 876611) (lf 876611)) (lf 16712114405)) (node (node (lf 5838675991) (lf 138551351017536) (lf 5838675991) (lf 5838675991)) (node (lf 131403519221927) (lf 16577232932) (lf 131403519221927) (lf 131403519221927)) (node (lf 139103322218709) (lf 120956614574106) (lf 139103322218709) (lf 139103322218709)) (lf 9445881521099734106302)) (node (node (lf 121506572230797) (lf 8265096191712208519192) (lf 121506572230797) (lf 121506572230797)) (node (lf 4362543145) (lf 8707502788712033533960) (lf 4362543145) (lf 4362543145)) (node (lf 15504007331) (lf 8781713116566119088160) (lf 15504007331) (lf 15504007331)) (lf 3277083)) (node (node (lf 1008911880453079196) (lf 9150620980841263448104) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 9298023808193998979228) (lf 8117261023746805940236) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 139104127590573) (lf 8560280145480326545468) (lf 139104127590573) (lf 139104127590573)) (lf 3277149))) (node (node (node (lf 1188972293469052932) (lf 138549069316126) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 1342130966965370924) (lf 1112518859460280328) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 15101206729) (lf 8781388847497343172622) (lf 15101206729) (lf 15101206729)) (lf 2023639)) (node (node (lf 101715631349897) (lf 126458870415456) (lf 101715631349897) (lf 101715631349897)) (node (lf 11215908654132681343016) (lf 13959299123) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 12913153249393756520478) (lf 9445732849527552720922) (lf 12913153249393756520478) (lf 12913153249393756520478)) (lf 8658034785)) (node (node (lf 52229017165847) (lf 6862999529118679597084) (lf 52229017165847) (lf 52229017165847)) (node (lf 8254890043) (lf 90169080578056) (lf 8254890043) (lf 8254890043)) (node (lf 1099005867797004452) (lf 127554355527716) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3424553)) (node (node (lf 125906229436579) (lf 8265096202707324796972) (lf 125906229436579) (lf 125906229436579)) (node (lf 17114325151) (lf 8781388846397831544844) (lf 17114325151) (lf 17114325151)) (node (lf 17114718439) (lf 127558113624156) (lf 17114718439) (lf 17114718439)) (lf 3285391))) (node (node (node (lf 10470137988) (lf 105564659515436) (lf 10470137988) (lf 10470137988)) (node (lf 59926672416805) (lf 1071933685114978316) (lf 59926672416805) (lf 59926672416805)) (node (lf 1108007568553951430) (lf 8117459183229922230286) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 139654890217658)) (node (node (lf 10404369013426366930962) (lf 7895909108658213191704) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 1532083) (lf 15839158380) (lf 1532083) (lf 1532083)) (node (lf 70925010329681) (lf 8117360113933724549152) (lf 70925010329681) (lf 70925010329681)) (lf 3227907)) (node (node (lf 122606218076303) (lf 8265105201110486532124) (lf 122606218076303) (lf 122606218076303)) (node (lf 33539064438813) (lf 114358336749576) (lf 33539064438813) (lf 33539064438813)) (node (lf 1908841) (lf 103365904662576) (lf 1908841) (lf 1908841)) (lf 3359035)) (node (node (lf 6912548903) (lf 1035937877538422836) (lf 6912548903) (lf 6912548903)) (node (lf 141300197728433) (lf 122055186694156) (lf 141300197728433) (lf 141300197728433)) (node (lf 8657936465) (lf 8560226107782356140102) (lf 8657936465) (lf 8657936465)) (lf 3441023))))) (node (node (node (node (node (lf 548869) (lf 810733699330375708) (lf 548869) (lf 548869)) (node (lf 11745419427) (lf 9298023806540972556346) (lf 11745419427) (lf 11745419427)) (node (lf 141300197630113) (lf 7674737324360576057356) (lf 141300197630113) (lf 141300197630113)) (node (lf 7047094321) (lf 8191345275000580702288) (lf 7047094321) (lf 7047094321))) (node (node (lf 25840603750407) (lf 136350985551916) (lf 25840603750407) (lf 25840603750407)) (node (lf 59926403915789) (lf 9529876494) (lf 59926403915789) (lf 59926403915789)) (node (lf 6510272597) (lf 8560226076996030562318) (lf 6510272597) (lf 6510272597)) (lf 68726792364093)) (node (node (lf 102265051635858) (lf 9297870665461944008728) (lf 102265051635858) (lf 102265051635858)) (node (lf 4094074917) (lf 16577839214) (lf 4094074917) (lf 4094074917)) (node (lf 6510321697) (lf 103364830920736) (lf 6510321697) (lf 6510321697)) (lf 3547567)) (node (node (lf 8191210140627843072142) (lf 7822176178857304195102) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 68723839311925) (lf 130851011411976) (lf 68723839311925) (lf 68723839311925)) (node (lf 7047274537) (lf 127555160834096) (lf 7047274537) (lf 7047274537)) (lf 3277117))) (node (node (node (lf 872488965) (lf 13423018008) (lf 872488965) (lf 872488965)) (node (lf 97318121824421) (lf 1026937276695609428) (lf 97318121824421) (lf 97318121824421)) (node (lf 128107132035271) (lf 9445732841830971326476) (lf 128107132035271) (lf 128107132035271)) (lf 1859763)) (node (node (lf 3556974611) (lf 13423296570) (lf 3556974611) (lf 3556974611)) (node (lf 1433647) (lf 806234503990509600) (lf 1433647) (lf 1433647)) (node (lf 6376087579) (lf 7674638252865355120666) (lf 6376087579) (lf 6376087579)) (lf 9445872513900345000124)) (node (node (lf 33537319477261) (lf 7896017195049270280216) (lf 33537319477261) (lf 33537319477261)) (node (lf 1466519) (lf 5239505895649074839560) (lf 1466519) (lf 1466519)) (node (lf 123709890896033) (lf 8117504229121800667168) (lf 123709890896033) (lf 123709890896033)) (lf 3260687)) (node (node (lf 123705863954589) (lf 1026930677478359080) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115557138589) (lf 9445804897225986129928) (lf 106115557138589) (lf 106115557138589)) (node (lf 1117020815994978472) (lf 8781695110963702595632) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3342667))) (node (node (node (lf 10134560903) (lf 138548935098396) (lf 10134560903) (lf 10134560903)) (node (lf 6789194545579406164104) (lf 9372081032898448162936) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1958097) (lf 7305631307199385174030) (lf 1958097) (lf 1958097)) (lf 16980549813)) (node (node (lf 14429642899) (lf 15302459492) (lf 14429642899) (lf 14429642899)) (node (lf 1071961176731410574) (lf 1062947929356861476) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 138553499295900) (lf 140747824168986) (lf 138553499295900) (lf 138553499295900)) (lf 70927023841401)) (node (node (lf 121508719730829) (lf 9150341751067296202780) (lf 121508719730829) (lf 121508719730829)) (node (lf 12416622745) (lf 8191047997842755108872) (lf 12416622745) (lf 12416622745)) (node (lf 64328745918501) (lf 8191147092427720228900) (lf 64328745918501) (lf 64328745918501)) (lf 3178785)) (node (node (lf 319523) (lf 9297969755648862617644) (lf 319523) (lf 319523)) (node (lf 4228243487) (lf 6936696424625011425292) (lf 4228243487) (lf 4228243487)) (node (lf 138554371768492) (lf 127556637229126) (lf 138554371768492) (lf 138554371768492)) (lf 3244383))) (node (node (node (lf 900803497552822404) (lf 105564391079976) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 4094042157) (lf 846775145632071692) (lf 4094042157) (lf 4094042157)) (node (lf 117661972979858) (lf 103363622961166) (lf 117661972979858) (lf 117661972979858)) (lf 141303956185273)) (node (node (lf 828750302635278472) (lf 136354743648356) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 864788446912544936) (lf 14765416540) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 140202833862815) (lf 6493992592248802672672) (lf 140202833862815) (lf 140202833862815)) (lf 141304224751841)) (node (node (lf 86441664369572614550798358) (lf 9371756723147742019612) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1126004373065261234) (lf 8781388844198808289288) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 108203214782563847118798886) (lf 8117459195324550135844) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3326251)) (node (node (lf 125905424130181) (lf 9371954890327439704108) (lf 125905424130181) (lf 125905424130181)) (node (lf 70922862567473) (lf 8191147079233580695564) (lf 70922862567473) (lf 70922862567473)) (node (lf 7449976913) (lf 129757271130206) (lf 7449976913) (lf 7449976913)) (lf 3424633)))) (node (node (node (node (lf 286739) (lf 1144008871808360492) (lf 286739) (lf 286739)) (node (lf 15503515783) (lf 9298167921729048674362) (lf 15503515783) (lf 15503515783)) (node (lf 9445602264933595480224) (lf 8117504218126684389388) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 2056437) (lf 9445732879214366670928) (lf 2056437) (lf 2056437))) (node (node (lf 1215997190170861574) (lf 105564793733166) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 130304007577765) (lf 891811142040076302) (lf 130304007577765) (lf 130304007577765)) (node (lf 8120885273) (lf 8707863079980758712334) (lf 8120885273) (lf 8120885273)) (lf 139105067180253)) (node (node (lf 18143888236557) (lf 6420241640352802766872) (lf 18143888236557) (lf 18143888236557)) (node (lf 9002857885867424759972) (lf 990900781685899334) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8657838161) (lf 108862389141536) (lf 8657838161) (lf 8657838161)) (lf 3227913)) (node (node (lf 35736342749213) (lf 7822230222052832739358) (lf 35736342749213) (lf 35736342749213)) (node (lf 68723570810925) (lf 8191291192222633558024) (lf 68723570810925) (lf 68723570810925)) (node (lf 8121032745) (lf 7674737344151785357360) (lf 8121032745) (lf 8121032745)) (lf 3547567))) (node (node (node (lf 2483134469) (lf 86871887822876) (lf 2483134469) (lf 2483134469)) (node (lf 128104984289447) (lf 1008923977697722454) (lf 128104984289447) (lf 128104984289447)) (node (lf 127557309112518) (lf 9445795892225754628108) (lf 127557309112518) (lf 127557309112518)) (lf 8389599349)) (node (node (lf 10182836931263069306884) (lf 136351925076026) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 3154436111) (lf 891811143248035872) (lf 3154436111) (lf 3154436111)) (node (lf 68725987057693) (lf 8781442897289941483546) (lf 68725987057693) (lf 68725987057693)) (lf 2089087)) (node (node (lf 6241361933) (lf 900825488791437336) (lf 6241361933) (lf 6241361933)) (node (lf 1368215) (lf 8781280757807751200776) (lf 1368215) (lf 1368215)) (node (lf 1013431976714698912) (lf 9445669802431304302624) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3227925)) (node (node (lf 106113677893785) (lf 8265096200508301541416) (lf 106113677893785) (lf 106113677893785)) (node (lf 139100905971869) (lf 7674485122781442850828) (lf 139100905971869) (lf 139100905971869)) (node (lf 909419) (lf 122058407919676) (lf 909419) (lf 909419)) (lf 3260753))) (node (node (node (lf 13355835527) (lf 102265185058846) (lf 13355835527) (lf 13355835527)) (node (lf 3154485283) (lf 846775145363636232) (lf 3154485283) (lf 3154485283)) (node (lf 1630351) (lf 6493992582353198022670) (lf 1630351) (lf 1630351)) (lf 991351)) (node (node (lf 18143619768329) (lf 17047289982) (lf 18143619768329) (lf 18143619768329)) (node (lf 3288719405) (lf 12617932860) (lf 3288719405) (lf 3288719405)) (node (lf 53332690034719) (lf 8117504225823265783834) (lf 53332690034719) (lf 53332690034719)) (lf 8658083937)) (node (node (lf 990895282853224588) (lf 7822194192156302082076) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 16711688377) (lf 9445426594857286320136) (lf 16711688377) (lf 16711688377)) (node (lf 130307497681061) (lf 7305757420083579682852) (lf 130307497681061) (lf 130307497681061)) (lf 3178789)) (node (node (lf 29140078370853) (lf 900825490133614636) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953575583) (lf 8560009903114404757516) (lf 12953575583) (lf 12953575583)) (node (lf 8523735147) (lf 120960238452816) (lf 8523735147) (lf 8523735147)) (lf 3514795))) (node (node (node (lf 900812294652502148) (lf 126455112319016) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 3020201997) (lf 16577036300) (lf 3020201997) (lf 3020201997)) (node (lf 14765695186) (lf 120955809267726) (lf 14765695186) (lf 14765695186)) (lf 1121531563521933496)) (node (node (lf 50029859676187) (lf 139654889193596) (lf 50029859676187) (lf 50029859676187)) (node (lf 105564995961000) (lf 14899634270) (lf 105564995961000) (lf 105564995961000)) (node (lf 6510338141) (lf 7674584212968361459744) (lf 6510338141) (lf 6510338141)) (lf 1157564759124410592)) (node (node (lf 122606352326811) (lf 954873082634993692) (lf 122606352326811) (lf 122606352326811)) (node (lf 35738222026805) (lf 8191147077034557440008) (lf 35738222026805) (lf 35738222026805)) (node (lf 128108608413863) (lf 8781587017975575740452) (lf 128108608413863) (lf 128108608413863)) (lf 3309873)) (node (node (lf 6641602578041397330052) (lf 7084387492795500675124) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 106115691421873) (lf 103363488743436) (lf 106115691421873) (lf 106115691421873)) (node (lf 7449944113) (lf 130857453863016) (lf 7449944113) (lf 7449944113)) (lf 3375485)))) (node (node (node (node (lf 1106053) (lf 1008922871206674499) (lf 1106053) (lf 1106053)) (node (lf 26940786663433) (lf 9371900858127027437632) (lf 26940786663433) (lf 26940786663433)) (node (lf 1630279) (lf 8191345237617185357836) (lf 1630279) (lf 1630279)) (node (lf 2056439) (lf 9445732885811436437596) (lf 2056439) (lf 2056439))) (node (node (lf 188435) (lf 123156980039726) (lf 188435) (lf 188435)) (node (lf 103915460010125) (lf 1071955127135223822) (lf 103915460010125) (lf 103915460010125)) (node (lf 1549304248956272724) (lf 90170288537626) (lf 1549304248956272724) (lf 1549304248956272724)) (lf 141304224719037)) (node (node (lf 4093878299) (lf 9150359763266782461976) (lf 4093878299) (lf 4093878299)) (node (lf 93696104730989123072213014) (lf 999913478498795600) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 106390194929471084095471648) (lf 127554087092256) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3195149)) (node (node (lf 53328528777241) (lf 8412724190796216795166) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115557187765) (lf 8560280116893024223240) (lf 106115557187765) (lf 106115557187765)) (node (lf 136904835915945) (lf 8117504237917893689392) (lf 136904835915945) (lf 136904835915945)) (lf 3260743))) (node (node (node (lf 11074117765) (lf 98966515908636) (lf 11074117765) (lf 11074117765)) (node (lf 128104984289445) (lf 1117018065336205412) (lf 128104984289445) (lf 128104984289445)) (node (lf 1044949476249747592) (lf 6936669404126758780942) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 8389566517)) (node (node (lf 10182981059645553131524) (lf 123158187999296) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 61026049777679) (lf 11006271524) (lf 61026049777679) (lf 61026049777679)) (node (lf 12839492374438441861148) (lf 8781496940485470027802) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 141304358887647)) (node (node (lf 103914654638235) (lf 1008916277895102488) (lf 103914654638235) (lf 103914654638235)) (node (lf 4362543157) (lf 7305550239107557474312) (lf 4362543157) (lf 4362543157)) (node (lf 6913040483) (lf 8781641058972081029152) (lf 6913040483) (lf 6913040483)) (lf 3162395)) (node (node (lf 864779649745649816) (lf 9150593959243499175976) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 9298023808194401697948) (lf 9445372553860781031436) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 8389500973) (lf 140750105870396) (lf 8389500973) (lf 8389500973)) (lf 3178845))) (node (node (node (lf 1188963496369373188) (lf 123155906297886) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 7181131821) (lf 990890333439754248) (lf 7181131821) (lf 7181131821)) (node (lf 1071978771065127054) (lf 8117306060842591354894) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 2040055)) (node (node (lf 31338296188937) (lf 123159664394326) (lf 31338296188937) (lf 31338296188937)) (node (lf 3288703017) (lf 13289021510) (lf 3288703017) (lf 3288703017)) (node (lf 52232909938719) (lf 8560289133987883630618) (lf 52232909938719) (lf 52232909938719)) (lf 70926889590849)) (node (node (lf 34636831121435) (lf 6641611578635998052380) (lf 34636831121435) (lf 34636831121435)) (node (lf 9150449853405299277976) (lf 7674566185375712411656) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 134706081079461) (lf 114360215797796) (lf 134706081079461) (lf 134706081079461)) (lf 3309861)) (node (node (lf 95119098552483) (lf 1008916279237279788) (lf 95119098552483) (lf 95119098552483)) (node (lf 17114325179) (lf 7674584201973245181964) (lf 17114325179) (lf 17114325179)) (node (lf 8523735087) (lf 130855843250256) (lf 8523735087) (lf 8523735087)) (lf 3539303))) (node (node (node (lf 147337511141389) (lf 95669054717996) (lf 147337511141389) (lf 147337511141389)) (node (lf 7315234829) (lf 1112516660705427468) (lf 7315234829) (lf 7315234829)) (node (lf 16376365269) (lf 130851414065166) (lf 16376365269) (lf 16376365269)) (lf 17114833147)) (node (node (lf 10404224882845128286226) (lf 7084252369413516525592) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 417827) (lf 15570722920) (lf 417827) (lf 417827)) (node (lf 6510338129) (lf 96767761055776) (lf 6510338129) (lf 6510338129)) (lf 1157563659344150720)) (node (node (lf 87421577519247) (lf 1144024266984898588) (lf 87421577519247) (lf 87421577519247)) (node (lf 33539064504365) (lf 8560136001704948105224) (lf 33539064504365) (lf 33539064504365)) (node (lf 9076843046387410583718) (lf 8781650068370359042084) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3408183)) (node (node (lf 8412526040113556504708) (lf 9298023803242437673012) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 141300197744801) (lf 108861046964236) (lf 141300197744801) (lf 141300197744801)) (node (lf 8657936489) (lf 140753461313646) (lf 8657936489) (lf 8657936489)) (lf 3539325)))) (node (node (node (node (lf 1335431) (lf 92369177608216) (lf 1335431) (lf 1335431)) (node (lf 57727112224777) (lf 9298276011418640646208) (lf 57727112224777) (lf 57727112224777)) (node (lf 12027736550504384708614) (lf 9445723834631716569100) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 2056419) (lf 9445795937305731367006) (lf 2056419) (lf 2056419))) (node (node (lf 14161207443) (lf 123157382692916) (lf 14161207443) (lf 14161207443)) (node (lf 846773498580074636) (lf 16577151002) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 6376104027) (lf 8707601877799440515098) (lf 6376104027) (lf 6376104027)) (lf 139104664527069)) (node (node (lf 51131384569883) (lf 7822203197156533583896) (lf 51131384569883) (lf 51131384569883)) (node (lf 1515671) (lf 1112518865231642718) (lf 1515671) (lf 1515671)) (node (lf 141302345490641) (lf 7674737335355692335136) (lf 141302345490641) (lf 141302345490641)) (lf 3326221)) (node (node (lf 10625756967207516225564) (lf 7822257249148155150376) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 139100906021045) (lf 9445732839631948070920) (lf 139100906021045) (lf 139100906021045)) (node (lf 1117020816129425608) (lf 8191345257408394657840) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3195211))) (node (node (node (lf 1543626759) (lf 116558702215196) (lf 1543626759) (lf 1543626759)) (node (lf 101716705222793) (lf 9372081013107238862932) (lf 101716705222793) (lf 101716705222793)) (node (lf 876635) (lf 8559982882616152113166) (lf 876635) (lf 876635)) (lf 16712114389)) (node (node (lf 5838725143) (lf 139650862661696) (lf 5838725143) (lf 5838725143)) (node (lf 105015240155279) (lf 891811143516471332) (lf 105015240155279) (lf 105015240155279)) (node (lf 139103322218653) (lf 122056126218266) (lf 139103322218653) (lf 139103322218653)) (lf 9445881521099733975230)) (node (node (lf 121508719730843) (lf 6346391615862070296604) (lf 121508719730843) (lf 121508719730843)) (node (lf 3825541145) (lf 6493947543058389352456) (lf 3825541145) (lf 3825541145)) (node (lf 126459139874978) (lf 96768029491236) (lf 126459139874978) (lf 126459139874978)) (lf 3293467)) (node (node (lf 1008911880453079192) (lf 6862999537914772619308) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1564735) (lf 8191048000041778364428) (lf 1564735) (lf 1564735)) (node (lf 16913375460) (lf 8707908141265799938108) (lf 16913375460) (lf 16913375460)) (lf 3293533))) (node (node (node (lf 110511187370119) (lf 139648580960286) (lf 110511187370119) (lf 110511187370119)) (node (lf 1342130966965354530) (lf 1071955126732570632) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 15034097864) (lf 96766553096206) (lf 15034097864) (lf 15034097864)) (lf 8658034793)) (node (node (lf 828750302635278472) (lf 136354475212896) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 97318524526761) (lf 13960110160) (lf 97318524526761) (lf 97318524526761)) (node (lf 12913288357932669026334) (lf 8781695098869074690074) (lf 12913288357932669026334) (lf 12913288357932669026334)) (lf 8658034753)) (node (node (lf 34636831121423) (lf 7084360458003596869660) (lf 34636831121423) (lf 34636831121423)) (node (lf 94905178124558541550665754) (lf 7674584199774221926408) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1099008066820260004) (lf 129753378816036) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3162411)) (node (node (lf 99517413531813) (lf 8412670155297269645356) (lf 99517413531813) (lf 99517413531813)) (node (lf 9371810785588751483038) (lf 96766418878476) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 17114718383) (lf 129757136912476) (lf 17114718383) (lf 17114718383)) (lf 3309935))) (node (node (node (lf 11543879812) (lf 13423181868) (lf 11543879812) (lf 11543879812)) (node (lf 33538393350157) (lf 1153019920293822476) (lf 33538393350157) (lf 33538393350157)) (node (lf 1108007568553951382) (lf 8191246159524894654478) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 2072701)) (node (node (lf 10404369013426501148690) (lf 8264843990133075312664) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 1466531) (lf 16577822828) (lf 1466531) (lf 1466531)) (node (lf 53332689952801) (lf 8191147090228696973344) (lf 53332689952801) (lf 53332689952801)) (lf 3260675)) (node (node (lf 7010483411371519295630) (lf 9150593952646429409308) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 68723570860077) (lf 120955406614536) (lf 68723570860077) (lf 68723570860077)) (node (lf 7047274597) (lf 108863462883376) (lf 7047274597) (lf 7047274597)) (lf 3506491)) (node (node (lf 3154436131) (lf 8265096207105371308084) (lf 3154436131) (lf 3154436131)) (node (lf 141300197728417) (lf 127552744914956) (lf 141300197728417) (lf 141300197728417)) (node (lf 8657936433) (lf 8560280150977884684358) (lf 8657936433) (lf 8657936433)) (lf 10201096216))))))
set_option maxRecDepth 524288 in
private def p33017 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19a632b86688d83196436040a38602028a188c2fb062115de32d85769c47196c712457b8cb615ea2b9c65b0ae5167632d8e228aeb196c2ba45798cb615e223ec65d08f9121632e848488ff197423f44838cba120a2b0c59d0ac11f263ee87c89d23045404c8e9100f13d5e06a8717804e00ec02b87170e193d5611f822d02da05a419a4f5381ba08fc0324f5188f2110420d879f0fda1e4a7a7c16b020606f400e809d07e6100404982bb06691f7e3e587de8e2f1fb438b4f4d88023d1205ec043082a1c34391879300ae0164044808b083602f41e381fb067d1c5e38b8f489e971c343918057011203340a881b89e8b011c7a24f4984ee01d27a3c3f305820bba7a2c04906690cfe769805704470cfc1114f4384ee01e279bc0291e6d3d060a18ee89e7f03543d880570e271e2c3894f3d8f563cee79180729e7301cc38b87ed0e1a3cde06a805680df090c036c06d002e01ba79ac687096d392601e8ed28eef00f4789460b862e182c724877683f308ec19a41f183f2006c0f84f3382ee0cd2798c00f01f9091612283349e5f1c0c39f47d18fa21dee18b878f0ef51ce63f687389e5b0d2c2044f2b8b4e169429d857a9e531d240d04f278cc61bda792c70d1e471fb438b4f2183c6092278fc0291ca53c7601e8f1b80523c4a78ccdad0d0236da78bc3eb1b6d3c5623580b09e230f3c78881869e27036402b4f11863e102239bc73701621fac3954f0f825a04c460747e18fc2182a786cf0d01f91f3e00f81f28e8b1f3c3a24f0d801e097a785c46b09693afe0618ebe9c83043c0ac84fb1c813c26069802901613c1e06981a09e0b1ee43d54f03825a01da780c4090656039277fc70d0e5b1fb43964efd8656102277dc0d301611cbe3f1872e9df3026407e4ef781aa0176014805c86cf0bf41b34ef58e6e1fac3a3474d8f161d32779c3e5033d3bc676583350cce1bda777c099015d3bb601a80dd047201ba775c67906cd3ba6019807c8f0b1fb43c24eb180b61d7e758875e9dcf0d342044ee589e612da3c3c7dd0f0d1c7e3c5871e9dc7046c03b474b8fba1d2a3dcc7ed0f71120632e84809dc31ef425b4edf8c8a1a9276ec12700ed3b6e0a1807c9db3009c03a4ed7828a070276ac30303e93b4e01380588e7b1f7439e4ed18a063b3e2888d129d9b0a2c1734ecb87ee101419a4ec986020bfc0114ec78a0614446984ec58a0631ba3b7c7cb0edd385e3d8845a9c173b1470584f70a06385a705cec51c1613bc7074ec589f2143c2828e069d8700640414ec1805a04840394ebf80d2019c1a880e29d7b05c40b9833483c307f40f04ebb818e11fa3bac65907ae1dd235fc6590d7d3ae61d186790d493ade17d834706213ad60e28e2c9d67015c390c7211d631fac3854eaf863e0c6c0c44ead8a3a131a755c03b1d5301d438b87ed0e1a015a3d3c7a708813a9e03a8ea588b63a8e38f878b0f6119b632b866c8e1f1f8c38746718cae19c23ecc7ed0fb1393e32b8e4e9d430d54727435f8186038a17ac2f501da0d7a74fc2f506bd3a7618d80e286a7195c1a9866a9d37129c0b280f89d330cac2084e978366103a74ac09901f13a4e35184c69d2303e4747ce330e291fe63ca87e30e491df63fc877c9d1b0e7c1b44e8b840a15da723c3cd1c8d0c3e321834b05f60ea40f2830e9d13152c3154e7b8cae0d4c73d4e4784060b8c1614bbd8cae39ea111c223062e391c3ad477382622ef2383c7070ee53a1e32c86770d753a1608c8c928fcf0bec1d483430c8e0c423b8c7e90fcd0c5617d8314830b1dc43f2418183020cac0c24e8383363a0638b87ed0e9139fe32386a69cfb195c32083490cd51e3629d85768ee31fcc3b847758cf61afa384c7090eea0c5a3aec78d0fd21d7273dc63b0cd539e631183349cef192c1894e758cb20f6c35f86c10c460af419a4e7385f60c3a189c2fb06252fae137827117d535266a4827717a10b1e33b86bc858b0b1419482c6935f0304072473183920842356c7dd0e610c3617d830c8d531ab430786a886d30bf433c83688ac3195c31e89b286cb0bf41b2455b8cae26ba209c65b041214f42ba40e98ab618442b040e181d20c7c070440f88260c6c2074e718d321bdc26083530c7e19ba737c40307ea0cd2736c29b006e01fa735c34b049626de194840a8ed30d3c33842b985720c5c3b487e90ef111de32b83530ce111be237861308ed26d6146807e849b08142bc424984920c7412649b386a619ba4d8c3550ce126be1aa866e935b26b44da89b7090e26c24d6c9ad136612244d749ad891612444d64e69841a14ec2ba4e678c7a19a2732c7eb0ebd398e1a1840c9cc31c6c3dec7dd0f791d96015821f00b11c0e38187649cbf0d2c12347578f961d5a72ec44708920b2a3b0c7ed0ec1396e0218e59855a022a72bc08b1c5f38bc3b04e2d805e38b403a4e558432394e01e80589ca316bc155825a9c9f18ec3364e4d803e006c725c24300d139263f987e08f231fac3c84e478ff21dd2722c3cd0595390e11a80689c8303440cd4e3f8ebe1fac38a4e3d8086022a71dc23d00d138e638a8e378fd61c8271ac0db066938ce3f587369c631ce4717c7ed0e4538b60e98e2b8e321d4e3f187529c53196c10283349c4f0d340d780e29c4b08342bd49bd8afe162c4de4e23840a15d2117c241045e0cd20f0c5370acd075e0eb81e10045) (ReplayFast.packedGroup 6 0x1e7a860c72920d542fe2d6879ca17b0ab404650bb855242e62d6825aa0c3041c8308102a16f00cc85250b5801e096a286c6810a1a12ea859ce37215d42c619d864ea15f0ad471e50ad8162002402b467b8132420a1ebc67b07ae1af2855cf6b20a21c92854c3e105dd429e72b8f8ca14b04f403e50a3852a01fa850c2b51f7141ce0b084f520e5427e01e80291ef63f34789509d8f7a110284dc7290f8142667c68e2f1c79425e014803b1e261c2c71b906e9d7f3afc0334487890e106a84ac09506b2041a849d07101193f0e3ca873a848b105402181550df63f0a064c0c9090508c611882449f37129484184f51c663e6a848c4a70dfd423e39a87c0a11b01147bb508b806a0114721508988ca1202843c777007a3e8e23c8fa2a10b1c347918f72a0af009c82b8776a1070564840c4a701f1402e090900b1e2541fe2d7825a9e6705ec799507d894a055407c907b9dea066a7e2c4a502aa3f1407c475b803e07d2384c7090eb6089277dc46b1df541e6717808ca0ef05840cd507582c213ec839d06b033641c63a58726a0cf034c833506f82aa0222836c099016141ae0b08088a0d30f541b3506781c2209a832c04302aa043c831c0891c7201ca830c3d50f15417e07080d11035417610f8e52a0b70d1c073505981b23de282bd0530e19415639190539e463b02828c70f1e25413e3818700a09b071413281d1014e1bf2825c29b006e020a824c2950101411e397873aa08b09ec03a50438d32393a80dc641203519860b28660a0831904188503f88f240da81ec01f206140ee0b2808ca07314a426350378aca106281acf2300e940ce04c81151d3540c60f781f30aae0c42817c6990b8940b61548e3d0e463c8c1348f80a0571d847c650298f2a1eea813c479083540963b0902384de3e362d781c51f191c7e13485af1db21c7c3d350218f3a1f1280fc5af0f3940767ca872100a914fe0e5856b0a7d17262a9828f046e17242d381f10d3e1a6480dc3490cd940661248868a02f00840f9501586920c42809c27b04323c9676c8f251da5404601387231e46401e13480748f6700ec01390068a931f543d98548a01f0f4c3c54e95822a3a52806c03d1e73009c0978f38a0173c940395009851e170a803c2b51ebe0354759500582ca0222801c26f1db21c5471b8f62a0031f2c38a4fff8e061cca7fecf2300f13fee349862a9ff31a642df47d38e3a1c543818e370fa53fde01781c500f23fd671f8e509ed30a3c7b44ff38f1e1c8c79180769fe31be47f54fef805e3f827f6c6c30de53f860e28fe09fd71c5403c4fe98ac60c227f3c3d70cf61b0a744c5511d113f9629d85749fc71b8c3534fe180f238fc12d4ef78e321c3c77b4fdf806601fa7eec73d08813f6e3268eb69fb33dfc3db4f69806a08d41758f4705e20af47b48e3581ba38d27d8c49f1f613f5e38f80729fab197c51e4fd38aa6170a7e8c4dd1f9f1f243cb4f3b9e761e4a7e6c7910e153f2e01b828d00f53f2604c811901f13f1e71b80889f8b1cf439380889f871c8c0444fc182da041c7dfc3670f163ef63108fbb8c1e11cc2644fb9811e38bc12d4fb7828602027dac01d00cd3ece0e2825a9f6313bc25a4faf8df21c2c02c4fad9c62023a7d5c04b00453ea613582a91eda1c8c0454f6d8ec216b41548f6d0f393e9e25380991f4b16b40e287058e0a1e9a7d1c70b0f22106a7d0c2a91cae1fca7cfc7a30f753e767cb825a9f371edc25a4f999e8a01927cbc7670f4d3e5601d8e589f270a941784569839615a27c8c407037d3e3e12182ee9f1b0ad412d4f8b880e0bba7c4c43f096d15c62b887309f0f1adc3794f858d723e0e06d87e29eff38cc2528f7f01f13e0609780768ffb0c5c3fe4f7f80221bfa7bec4a51df13dee2b283089eef00d47bb4f798076015a7bbc23500c93dd61ac825e9e9b0fcc7a64f73804e01ca7b8c4790fc13dbe25386609edb004c12d4f6b807602227b4cf4d00c93d9e1408f589ecb09dc76c45698a9a15a429f4f6380763d8615a808a9ebf00ec0454f5d8e463d6e7918f59805a01d2775c0750002022a748c2a901191fce2d682a904b91fc633d83d706cd1fb60b28e9b0fd7002404447e98016023a3f1c22d047e0cd23f0c04308351f7601d87151c6e022a3e9c08b0016096a3e5ce370f1f0aa471e46b38552022a19fc027067d19860168e9083c3194c0f0465184ca2faa2b3c6530acd193e3278660883f1944359441d882a107a20cc41508310c2620a841c85e70bcc184441b882a106a3c5c2fd1dd51e063c78780862f1fa418b47058f161c123b3c78b0ecd1d663c587588e831e2c3a047358f161cd2394c78b0e511e763f6879c8df71fb437d47518fda1d423e1c7f30fc11ed63f987f08f671fcc3e947898f961e223d2c7dd0f691bf63f186fc8f471f8c3d947958fc61e5237fc7eb0dfd1be63f586f88f431fac3e144418f4611023cfc7a108811e763cf84408ef31e9422046ff8f3a110218bc779062d005637f80148df71bec00a47058e0a0052380c70100291bf637e80148df31be400a4ebb826a01f2750c6571d413a2e32d8e8a9cd3119475d42c78cb20b1a3c6c65b0f1926c632b89b09ccf195c73347698cae1da24d9c6571365389632d8e68849b196c12646bb8cb21aea1b5c2fd06d51b0e32c86c28d7b196435e466f8cae19ba335c6570cd5)) (q (ReplayFast.packedGroup 6 0x483e1a3830ca41b034c0cd520b809601a2904c0431ef5068e0228ee90346024a0c9c0990e5a1ce43c280af01ee064c1c8520788d6224a902c4a523c142ae01d90aaa40718843078472a4033b0c08151ff8a0611ac512415b807e056c04451fd8c823ada886d10d00ad47ee2298de6a3f300ec78d51f7980209cc6d951f582aa330a3e7c0170f9d4176015905c947b14ec2b9497b947a06c44bd51f384de408c71f8f8080b7016c77f80aea3e31eac7918f60a3df41443d64fcd805e3d8613780749d7b1c2c729ce371ec108fe01e8e531f9a3dea116c045047e08b475e8092a3db09a460051eba28e1c8a76bc3fb1dad47a623c8964887b10ec008843d23c20d6c8f3c73f23cb1c0c12f51e382820a4403d51e186b6047c07e51df82aa424c0cf51dd813a05a408151db868a0c328ecc14100f5475e0958ef2a3ab08a40e481eea3a7047407c51d19cc201da8e7c23505e147362ab854f0c55472e15a8eb2a39310e42218434a38f0d1c0724dbf82c236fa8e2c51101b246528e1c6a30a4e051426351c18aa60a6c2e151bf8b5a09d41ad84410ef21cf438180fd001e452a8dec29d010143067b8804321821e6a8ddc03d08f23f4420d51b9894a044c07c51b7825613d48dac49f1e6946ce287845a861300f418451b1850201d28cec3eb233946be2a985c09faf12dc7eb87c088f711ec8d6c0a108cd46ae06c8820a3533a3c03951a78d3617028d2c3f904660bc28d1c51b21c545a68b4807687870f0c12f51a1804e4652305c13d09851216221844509090d761ae860aa01700ec805519f82361fb28cec51303411ebe3d7845aa3373a94039519980763cda47ac30711e9465e195831b01cd465601d9115a22a015a8c9c03b1d53009c7545191908a1244420518f860e22728c6c10720d341a4081518b8a22116a8c4c02103e9461e27f845a8eb71d6c032517381a620a24e0c371113525360b28f6a929304b4240c28300f111fe6298c750a8a31ca1c6c14701050e26240844b08fd0df61c4838d06fa27ba1c2c38506e625241b7894c86e70e141b98379138128e651c89ab0b0a26a2793c28f0b8936fe01d910d00b1272613b82731b7d26460b2835b132126fe27b845a92730264016893901f90e164a589bf070a27224e8c2fd05f645ca34ac6951e4d27360a283b8938f461c4e889c706de27328c3d18713920dec4e0518786ea0e1c4df5185822e328a759c03b1d66022a8c1c58f10d946060a2869d098945ce0a283ff0d3a0eda89cc54517fd1fb67198e370fd928d639e87ae946340ec8b8872300063ff2517d1730132330a49cc73d0e3601e249ac64d06251fee33991390d161ed43fd449587820b440fd8224891f12542478937091624e2247c48f091a28d224aca2f126a1254518517f8086023a8becdd102ca31b2858c63321611c1e38387f6a2f71df43f74a398b1e161c51c4b6b808600ec5b55179805645de01d8058a2e7330c6d98de722e631d28bac545157145ce08b9171a07628de7188e9a934f269c2c5858f146d269e4d58589134d45be235916aa2db16a437f4fc780763f1c38a516b825e45148b4ce610969459e3d59160a2cb127c3ce516380860c228b0c50308b545367918e37229a01ca770cee10881457e01990a2a2bb1ac426f515b828e45661488080a2af006403e515587f60bb28a9c13902053f262528fc89f6311ac7d851518e821f028a7c093057638d27e0cfc1020545360008088a29716b412f514988b61eac8a3cf23228b00b40978072a28700f420d4225867a08923aec20d0ae90fb61978576844b08943ae83ec883f0f2420f51418556097289fc49f0ef144f60a184c2a2771bd4379863b136544e6339841ea26f183430d8472a26b19dc35f4ee5893e3b92899c165094e43340445131805e0a1c03a50e7882a439a79ec1291e7a43a2897c3dd0d8544b633f85c4a25704f404049b5806e26d27a7c1391e9d44a609c84c2a24f0a9c71e5125812a040a829d0530f55448e3908f6aa243144488a8f129d47447c75190e8a23f009c88ec12900e5446e01390fca23300a488bc5110eee4456872845aa227050c82451118e1e3cda887c03d1e6d44367e3870a9eeb1d8479185ad04ee01d40028f75020d03c63b08f230b5a09dc3ce807700ea03c4002825ea21711043de84b2a213195c2d05107846e441614782f09fe309bc0e28ff0a20700b408a809900e61c5438c87910e5e440276ac1391da9440620d8487091a02c284ecfb1093e427287fc4071dab05bc0de40b59daa02d287ec07521ef3c8c87b87ab08b543de01e87150e321e4438790f6a1f7071437d4f3f80523cfa87cc0d5016143de02b848d083543d620382f0a1e70554878d0ed08b543be39487b0a1db1ea471b8f6aa1d702642528fa4848b026412250e98a16116a3edc7590fb5439e7bd85a90f3d439638987b09d6b09bc75a500b804e402a871c69909814386386870b0ea21e440e9857f0611437e38e87150eae1e4418485870afe074a86ec1c503a5435e013903521ad436e3ca87aca1af00f4386879321ad436601e80730e2a1c643c8870f21af0c242c38e48a1ab12943ce505180524142869ce370ed543461a380e2a19f38dc8614fa184d63e82866c7290f4d432e7ee80fca19300ac84350c788f213721e1c3c30571431610982eaa187010c044479f8f2a) (ReplayFast.packedGroup 6 0x33247b78dfa9a5737f4695905717212b0608791a9210508c65608ac30461420e08790828aff15fc385879106114d360a284c4a6970d0c19a4e3b806a38ea8ecc03723b14d0e9a18ebaa693002c85c534781aa0464058534586b645029a1c01902d604d4081534184ca35ca99fd0db204d476614b91d8a67b197432c84eaa6770aac2d781c51f394ce6343811f096d4cde37282c6a66b05ac8a953338c960c42998cfdb0622191c26252cf806a0374967530b879a102a777c11101a20c1c7774ef58b5249a23e1c1110f863bd4985532f8e72420a996c3e525ff034c97f532b87a21b0296ac2a70bc11f5608887c386b64b522a4c30703a1085e10b85370a92159a0f0c7c30faa078298ac7030f224c5412d5021894e408497d532981c60192993c49f237d45b624f916ca64b129c86553238e5e02ba990c0331dd201fc0a382a0a63f0bec17f86150c4e15640fa531d865e0c740714ebf885e3afa98dc23904520cd298cc2a726254c5e23c92faa62b002c813530b82b24c2a989c5ad04e23eca988c4a5023e46fa987c4ff1d8d4c3601081eea617044477944b5894a12d23edc7db0b754c2600780b6896b044c25a5307818602740815305a4fa1edc8db41f9845607e2981c09d02114c0609e84c8a5ff048c0d047318ada1cc239bc0d10cf6043404c8736a5fb099c088835b22823cbc96a52fb82b2129c26e52f9894e3f7433d52f7822246fa97ac13d02094bce093819ea5e30fa40cf52ef808a00d476450178032405a472c8e50b0a239a976c4a5023a12da975c3fb07794ba60b581049a1304bc0968d089f7705ac09c8103020a0074050817306ce1e2c7dd4d5384de09cc6a94173857e05cc04952e78802090417852e585264b8e35185c0a5c304bc69952df885e01a296ec293249541fe0e2907ea5b72d1433d8b8ea5b3127c2d786fe9ef700f47bd52d7894a127c66852d5894e056407d52d385f60bf41dd52d186020bf408352cf84720192966c64908e54b2e32f849ca593191c1884e738c9639ca963c60f0c3e1572884c65b2211175e4b385d712ad4b1635181451d594b0e1fc82f0a4c710bc84551e1a4fa1ea21c9c27307253fc60178ff09f8b044c7e2507d822641f27b6c26b1ed9474e7439262a0f30ad483c50d984ce47821bec11d23a50dce1be83728cc3129c3304939822a24e27fbc02721b13e860218fa09f37044c7cd4e4b84d23fda19dc42d1c95061619d8184887b004c21e4ee385123b8a3f9c26b0fe539362168e4ca3ab00d48ea51818a5246027bec1191ef907862c181e0a5831b9c7504935868e24d2734c65d1cd14afe2d7825ea57b13b426348ef91da22fc36b88eea5770fec17852b9862207c2721c04b0852390a858c2b521614ade2a99008a56b04e426352b38356454a958c7ab23154abe3518f82a55b08f403652ab82a20422954c5d709bd4a9e1378f9ca54b1bf4392525b806a496a92bc42d00de090c92b845ea54705b41f981bc8b3b14ec2c9859ca5431c0c8a5529f8d5a005294ec03300f53e0e09f84c880cf4a740338f8300d14a7602480471c6a1f8c036529b82de04dc0815299853a01fa94bc0090e921cb405850c789f6431a721c0351c854a5633686110c7a15ec2d1529386aa19b2948c511241928d68c38a350cf545c61569170a51f0aa444847cb8f961ea2946c7530ec53d2e01d8f4aa51713c422d5289807641aa943c49f096d19ee086867aa50b02b449152839c2e1c4c39a90aca5030344836c10d20d949fe15390c4a4fb1054934527b8e1e1eb48b05279807a409a888d1110e3149de38a8791204d1ebe25a87bd0f5d49d62819148a4e73c8c8b350eda1da43a2938c219007600ac9378058a247448c78d526f8e1638dc359521d8076487472c526d88f2010c20a85a9093e13bc3d384410f3a1ca43e4879309b610742ec808aa1cf010c873526b88c211f2934c49f0dfd499e13d8078a4cb0ab491c51b5813248e2858c16120f1403e1d1900e8c67112c2288572830b18cc0c290b0a1970d6c2d790caa2db13c48b687b72369498e360877507a20ee2345c6750d15193e08a8119183518c6318858d06830d04327526187a60b0a319c63305e5497e3238e72a4bb1ba41a78e4ea4b708d40f952598c7619a292bc1b505e149561ed86c09f8f3f1c7b950eb806243aa929ce651c663cc612e8259087e3cc283cd0791f1938ae71581d49dd71eac3d48f231c6e3baa8e9c4a523a63a3c03b52518d3a131a927c32f05954216013803b210a0162189c3450c96079418943498c820d24337478786921904739439382360d6c03c83930f0e1c6a926c69b0b89095e1378ea684a7094c12b8704a4971a8c2e24ff384d23fca780c34d035e3c02924c12100ed491e32f88dea48b18fc2ad52439b9237b4920ce5b00861fe47bd523f936211dc036523d8e4a1e547b8523b8e521f3291cc1651d3638c48bf51e1894a0d6c8f08f2f228148de3c78d88a46b2e14919c1351dd148c60948076a45f3f7c5c2522d80664762915c02d200d48a60a39214a44f04f40415225838a3942822c02f2089488e22a8c74809f013c01152218ab6070290fc4471be548768888724a433045c0aa83e501a2486290dc4511bcd485601b9214a43306648388f6aa42f00dc03e5215852e020a8a0c5af2281484e2288df2a4230d44072832f048d))) (q (q (ReplayFast.packedGroup 6 0x375468c94151801027618381d48123011481082430306482c03280c3057602745e98bc90b5e024418f92c317de048c183826d08a60afa048c045089202745fc824303060194061920b2042114c0608090813b090c022818300ca030c153902128020274961941519d6341c67485af025a3f8204ec04520425004121818300ca030c9058453013a03060718f330a8203042e18211201e16fa0c1ce6f0b5e11245fc8bc917a640841218183063e0c749618bef02460c1c1368453089e0afe5fb8bc901a6090c5fe848308f20afc1538fb30ec61cbc3ca93e3015d0afe15f80c305de4d2c4934e6fa04239bca00c0450892090c6888d5704de048406980790e3a1c6c381874b20fe0a9c04982ef08a605441f08dd109f60672737d0210486060c18f831d258650546758d0719d204b403c871d0e0641fc2f882a71cde3472961c29325854086016803117a5060e0128453089e02442a081831e673ccc5fe8bc917ee2eec2d7841525f13ccea0a8d1519d6343c64985af04de1d3e20a93588307006c00c845304860afc02285c30b7e0a4c3c582110212500417781831e6502462278453008a090c04e8bfd17a62f245fb84ff08f216bc20a902117761d3c0488bee8e9f16bc0e28479060e09b40ea874f1cca1e4412d85d50831027604e9415a0a6462a04ec5af08a601141218d1519d6343c13781c5082a4d646498e2b1a0e0246149809d01220baa715c12d060e38ac03c47c788f2056497d84a702221f143e387390f2a4f8c07c532782324c9a116c033064e0ccc11682df00fd504e11a908d08fb0aec23e541184ea4e92a07cf2f01ed503614882eaa8171ef47d8540980660114227842f00fe0b7c0344ebf808a113c75f8092a7f701140b9816b02124fec96386790b7d29965328a630669032e022816b0126032c0375407806a4edaa02c26d17e1500e39c87c509bd0e6e1cd814f02051d563568754a803090c061806ca6530a9c83f409d85260e6c1788019013a0fe4994525fa56e497c845539fa41e01b2778cbf502222f3a15fc045057e024c1e782ee996704546594edf808a05cc9d0918113a21a7429482bb226e3bc273ccedf2406130a2cdc16b273d11f6022809303520bba065c2bb04860114032801927ae10ac95b817308a605ac10893fb0f16188430785c50b7e11f418a82e10b36032c1ab8e78a7ff101c29481c0a7fb1ac44714ac784de2b1a92fc44f085d1646739925f0b81103614993b8842302440844183879e0cbc18e8211030610342c885bf0f161a640a78106a7f70424081813706cd4fe61ea836aa6c71a8c9b153f78b5e4d629facec11c7e41fa1d0c69d26c50e6e084810307360e841785307827e4c1a73cc6171cf13b7e2618edf098d030e022809305de030c9f9c34d01c52b16553812915894fc641d86d110912d060968115168103ee07b80fb001e10fc12f52cb8a0a4b2a9f7c09525354e369c681ee846708cc11383348fd705543f591b8a7db054488653eb9c7e3e329f4c7950ec54f9e0a283fb05261a8c1de92e506264aea9f2c5bf2582169a711c2eb0b8617142a592c11c461692674c27319d14f8e0049026a7c309cc6db53df85d24f6e18e93da873f07c480b839ea7bb09cc6d54ea19d4249740e053db86360b2a9ecc33105954f5e121829325754f568e4845ea7a70d6495f4ee58d0a3b929e8c4310b4d4f3e972878b0b7d290623c84f90d6229029e6c293234d4f2e1e582eea52b117c9dd8525088e4a5479553c9a56201ca0cbc191032e44329e3c68d0c5533a61378ce8a78b45dc93f8f5ea5db186c23645098a121c6c3de92eca2bb129c0b2915ca787058486153c186aa038a96ac56325a94efe80d866d0c7a07d2958cf2325614ef628f845ea777196c32b85a4a7730ff417853b785f60bfc0f753b59c7a17548b153b3814218aa9d8c21f21b94ebe727866d0c7e13229d6c3f905dd39be73782eea6970bec9a553ab8e263de20cac0751e461eac38a8e371d563dac0ca845aa7531e4438a53a782364e961ad914b001e03da0c6c7ab0f521eb47918e370e1e3dcc7b5818d1ef14e8e11a803525bd4e862038f8ea73f04dc0db539d8f22450a9cdd0910f514e3e2f3938ea7334b640998fea9d9b0fec7665397886221fa9cac1c51f714e4e0a88104a7231f7476c538f8bc61794708538d8c963ada9c5c4410f7a12e27eec4a71fba40ca9c4c237006a482a1efc04b084905b60b683dea70f149c2635385825a36f29c1c12d1b55443601d910ca70319642f0439f873e041a9bfc52108bd4df63108472a6f70a9c173536987f64da29bcc6570cb21bd215bc03b0e2a1c6471b870f0112022c15b8056a6ef4ddc0e04571857a15c29bbc0c303794dd61c38878a6e70ad43e9c7d300e94dc6295845ea69301d438e87150e0638dc9a4536f885a117a9a4d34901154db618e82caa41710ac905536b9c6a3e629b4c28b05e10cfe19f86430b4d15562aa864703e114ee16086b90bc10cfe2d385a50a76157a15bc0bb078e0adc19f536786b6046c9298feaa6cb0c740725363827e131a9b0c3e103414d7e28c84c0a6bb0454039535b860607ba9acc11521223faa9abc4fb262d02d600781c301694d56087819aa50f13d4943535386b6494a9a8c139020906ee1ff813703754d3e0de91a987960e743c5508382724ba26fdc15102d6) (ReplayFast.packedGroup 6 0x4b7c95b8afe8ffb179c2ecc17108922b8a0b8c09102e24bbc270c091211a01140b994131c6905c604889b50bb202440b884e108b2497c60045d98bce13860b880910bb2138472189b517ed17660b887fd082e17623fec091006a011419d84e1936a2fe20b8c17108b20244270941524be3462270c5e702e305c422480ca87c70f8c3fe417182e213822ecc44924c60242270c4491f2505c620b8091211605c4224842e82e3024401a8045067634440b88277256e37520b8c4fb0b5e01140b8809302a249242d784790e3a1c5438187910f42409c20c84e10016176412d4171854e00b409080790e3a4c5438a409188aa02440b88b068c334ac47e641718122113c56d841508922b8c0b8845315e61864537915f00663d048f1934315fe2bac5688a9f023245b230cc09102e211245718abd0c3217b457d4619805e114c579844f15b6105432c861b0c1a0ccc32e847308f216bc13793591bf62a7c57590831f764f5c76f8f8316163ae435889e282e3024422486190c1a2ab40b88a6f22be157c571915f15fe47c42fc8afaa3e3090c8844171812205c42298af282e302442248ae3157a00bc8f89186812311540488b0302e14be601791f1137d05c60b8809125871154854c44f1b95403e3a78fff22953afe183835b12b933ce854867a8fc7150486e417188aa024420a81711806457c0198df30fc6346c2298f4123c64d0c6f48de11b6a4c9c66247e388aa457c6f987e30b5a105497c8cc5216e378493e87b7236e3ba409d8db482e3112422a80911ac2375c137845519e6346c2298de902e237846fdc12f1f02166ea05871a82e311542298de9008a05cc2cd8cc5094e3dbc49c815106b6024c0b88db48b37166c7dd4cf388aa3b0479187ab230e1f8e2298de8812302443f1844f15ad1f8e0228ab908921f8c53580331d911f8e56f87e31583114c57747e3882a0bf418087e3153a2b045738cf3155605ac0844cf3882a3b0496c871495830bf4807908315551f8e01885af04de4d62240c11b034508b62538159021e2b0403980110e2a1e8484885cf09bd068e017848082ef14bc4624091808a05dc0b98091006608b40d18064845b01140b9822d0fc50246224809085bf045465e42119e5e3be2048c09119e63afc0bb80910bda00c4022845317f216bc0e2826f042201e438e870304b60a9c2278dfb0125084609681151b56166c65d4091812217b475f40918122355a0b8c2bb07f6051471a81b6812302440bb8417085e3afc02292c3042205c404942118aca105c022817308aa0aec71a857900da0b7c13789d882e301140bb817302e21f8c108806ca58717b45fc4ebf9d7e02442278dc69d7f024475f8d5ca54f16bc0e292a6a3cf12fc2e245cd8b9a106275fc415082e3afc022817702e6114c048902117fe37b46f2842f00ce00642d7826f26b24fec6604ebf8122179c6e94177889202440bb803328123afa0bbc44902ee02440bd8bf8a1534bec3e6c7410f9933ce2278d5482ef05dc04890a90bda33ca854cd5702ef09bc0bb4cf3a82a33ca807cec109fe3a92737d2b100e905de807809102ee05ee2f68bfe82ef403c0488e6f0bda0114049815108a6345c6f281211d8213fc7b7871b19821d2c0bd8177033e1f8c8544e6f854e17b4737500f889e2fe468880912042403c6e0514f8b160742807c4531ba204844938dd29f27114c6e84f3384e209dc5e94e6f97fe35749fa8d16924f11e403c93a9206d030631086a4812301141218091006601940608173034738d415d81a28183024401980c104c601fa061c2711aad03061218045012200cc03280cd2416457c0608d5f1b92346401880c30b5e0714153825b0ec61cbc3ca89270e9e36cc148915b00f6377c0858f148e9f00c4091874e924f002481391fa8183024401980c1052201fa060c091008a00cc19d82432416019490785e701811d3e18380ae818b031424140c18b52355c6e08dab082a0c1c2298d111ba213ec97c8cbb216e14bc2378dcf08d627fa048c0910892249c0488277012203042248453089e16a48108e6f0b36179c6e88dc10e9e32ea2cdc3fb008a05cc0b5914f0b3539be06080910b623ccc22485e71cdd3cce12184071f25030604880c11e653f862278bf69e671124493c5e717f103062248091204203044938d5699d3071495f492788920a1c688812100f21c7438189271b56112467483fd1cdf17946ec4ce984864ca4177492781a60a1c09080790e321cbc38a8791060e02bc00484531ba2409c065c44f1b8103062f38091808a4084121809108a6113c0608d5f1802379c6e48211082a019400c80cb1b660fec2cd92bb1986098c9fb40cb882a11e4141812d00f21c5438d87910f7a10647d88ddf0b9a4cd48488cc28183114c12193d70422032c0608bbb17a62ff45f785d7894e045c1ad847d838a16bc136847c8183090c10880cb27ae112422982bf0182355c6e88dab197607142d7812d094e0d6c23ed1e71df10846022817308fa38d2060c04527ae114c22781732042030415382bb1c6a032c15f8211025a01e438e870326ce41fc64b40c184860bbc20080c0857f09cc1378d4c842336bc6588da90b5e1d3a060d3d7061a01140b984530486115404982eb05de4e840a8816b04c6069436080c1025a175c18381838be2358a060cdaf1ede32c2048c4490122)) (q (ReplayFast.packedGroup 6 0x2b5aa0bce37280702240a893c9a83a2a727b5c28d27f5213e5328e37109e11049e48a5728063daa9e4ca652792505c01d8a52a82f38dc17e8301280d4f262208a4b237300ec8f74a658f52213c8748ae69493071404ec0310139213e535844126522a72220c84f088229cc2d9ca650f5243a2220c1551492043404c8ae70a1612947e291b9001a1cf471984410f6e16ca891c0331f552c763dc850b022612943ce85b38b6612da569ce3715431ea48c54a49963a026484b8fc514b6010c0198fab1629213e191832701d605fc535915b02aa0bf45248033109e26d47d5835b156a2b4c0e28a6780620912524c15514920d6c5278f6b14c71c9c3a58a61821a4a42524c1551541094655585d915960c8c19382fd05f6448c53180eb02fe094453081551492299c14986a307760ed408583e107fa29fc28a819f0e8e38dca0d4a6794ce0d6c5504a4982aa03ac5398113029220ba128c251021e4f247528a48a793043ca098a81005e4f22550c2fd109d09460878323064e03ac0bf825104c61c12128c155021e3b0438a8e371c660234044800901ee09444254a659c6e38cc3f54a63a2462aac532941714c63b0479187ab283e43a4550541f82a2507617e83010211298e0a882fd060204245315417a82e29aaa0dc08d21860ad4538844d14f5505e090941aa19f1a6c1da4a658bb22aac8918a6525a204fc8679416a8373b04a0cc71b0e964a42a0bca8914d62c0c567802d056a16bc13987d2a19f0c0417e810902a211345448a6b15ae433c7604a65864a0c8c18c8327282a2992a09c28f27f5433e8678714a817009c8e251238bb22aac8918acaa8070544a015123a2be2a24529803b2246502617e830102a205540848a9ca80f4aac044540385fa0c040848aa0a80338dc3d49160a76f08dc9db53c5804e1c5438c8e370e1e4f129fdc235280d17662ec8aaaa7ef49d45734ea58a223a922ecc5d915954fd618393e386b622622ecc091064e0c6406f844f14a6034422c85d8a7330c1c567533188a62c428cdc02d23353a967528f729f570bfc1808faaa65304f49685327807a47be8f790e8a62b00a48e2517388d645ca97dc13f25a14b4e28888b6a53f22ac44f836f116d49fe14e8082a4c702647e24a5f828e1a8c14e92d2949b29342fa8a5ea2db38cc902513f84e64e621d7c293046e154c8d783af03e13efe14586a3235d138609584e09e2b04945fd4d2b801e3c52568c15106de0662065c0c3019512ee73084ba925700bc79e482b84e62dca382d2b100ed09361268a3d082607ca061c09101862d4c4158d2b018645b4675802b007a10547df85af038a0204495915b0276344c6498099094a1c12495c5af1a0e0c1c136892b1a26114c68a8ad1227d3efe14a8d1887ab04f485280190206041c1ea8fbe93c7178c68b492ba2b6020409e8d0714de324a061c0c3012224ac4f180911f2717b45c14eb984da21fa4f1c0d113c524ae69580c310563ae48b68f9301222dfc0929263170a114c4958b80a4c702449314f93807a10540148f1b0e1a1c2c38787910f5a0c248748d590b5e17543b081c504b61bec13680991b5a32f46ef813b23793ae675c882b1a563e4a931c29517093e4e20b809116ba456c2e58f9316e60c1c0488431113949261368878a2db179c0614eb981a202444f14a6f838a29ba061cd2b0186355a695c9b5105720ac6958bf89d530d1c9984d2b905602445be8ea91056105c0488d11213e34aa754c82b01222df482b882b1d724adc6968277007a0354754482b812249248b6882b1656427c5ff482ba49220ac92fc091165520ae8b692491d724adc04880e1007a034478d870b0e1e1e443d6882aa49350548b651f1804e445a8b6d16d0bce34628b6c5ed1d72423695b8d16985f1a642e0482b8bce17c48748c1b185e14448138c230a3620aa83fc5d520fd422e04c8ff0a107056433d84a728053e4e18a864b0f0e0c5418683450b42184418e857a845b13fc1164f8386b204227b7c1591edd3ae60488eb916ba33ac82b8bd29d7340840488eb9007a030c7c18bc901a2015c38787ad21d22fec2f88c051792034420b80e10862144484389370a362ff27c1d0211dbf43dc7b04eb981222df45a9941516552bae2f88b88953f11e493c86b10f2e1f2426d4a6f81320d6c37e876319d1150e13685428187030c20a80911baa34445be803d14de0a5404081c5153e373c688810b08a624ac6e84ad1838a1d5c38181d124fe41fa55ec879241e2082495c415225a24aa54fc02b22b604f46d58cbb1dde026494f4a6f81222fe40b8c1711a2108fe015823e906f20dc907881a93c7105c07085d98862209a2a1c35b19d10d762f28dea847f087c11f42b3882a127c3cf9278842b003c130409b852204ec0404097860e071401887330e561d5c38186f903aa074498992bf0136025c2a18547042a0874159835c8187030c2ec493b8262138634384ba8187138404880e1082e1124061492ba5b21edc94347fd8c8e0c52061c0911aae10c45fc80d30186244c1488dab060e248c18a830d0686183c323831b125e0d9c49d83751255138627085d988923442270c091089205c682b8b7c812311540b88b07012205c422a8b0309c102462ec81710122115468d9415136a300a2ecc17108aa11246eb41718ffa176422c8171089e024411a8035008a) (q (ReplayFast.packedGroup 6 0x15da4b4c155218525767c485ba9173099499d486788f23f443f04537869e18f4376866c83c3194c29b81e0870b0e1413f827b1a990e166be82831a7d0dce1c2837310ce25741b8895e90cf0e0c1bb896890cb21944338a190da2290a433c6cf0dc22882432c6df0dba1b3450e476797e604645dc4741865e4d92249c49325c22f3a249c12502423062232c11d00e50eee23280c701450b5643382d510c50ed63a087671e190df60438ade81df03bc01c85e7160503be077803901e317f458440ef9512021c07780f10f562a7452d83bb15ce4a2c57740f180720c042498a9c81df00e404383b504ee03c439180ef0e3a1c543818e3310ca022404693a7001200ec153837d2742295c4e88a4e90cb059454740ef81e21c8c2d682771e9201dc0028001000e022407680ef1f2e452a284c2771eb1124e791827700ee042c7ba40f19e463d2400380f0876b00e42fc8af6876702dc24980ae852f1ce407c40e78132071437e873b240900e657e8087007229ac0278acb0766294c7748e6d05fe04d455c8acf01ce2a72027c04f05fa412414a8141026a21ec14b8ace8767014c192831905f60b347368ab9048e086443282ff2731013e0278acb04ca099c55c8acf03ef0504825404fa09239b40a08ab904da2b3a01ccafd010e0bf417d803904c609a4139826f15962b3c55c941303ee0fec1d98a5315ce0ed445c810b026e009c33f8b0900e6142454e403995fa00e45448f591e461eac22d8a6515721c74381871520462c0c027844d15ad013e3c88e370086106c861845109a62bba01cca6515723d6438a87910e3a1c0c0388a7f14a600e40278ad70612115483f8b0294ff024456585f508aa2c0a532ca7f1606021c9fb8a5b153a2994567835b1272129c547c45115dd29fe53f85f515952a060028e5094ff0bec53985ed15ed29ee2288b0294eb1b7c0c243b385fa0bec1fd8293076507de14981f687770bf418083ba94e70a3c11b855303e129c6351934c94cb0a640fb4a5fa1de42ba17fc1412379013e17f8301009d296e09c92d08c730bf417d82910c712966154898b80520354759489f9156227c1bd88e091730bf417d8293219d21be453889d06de22ca40fc5850b1e21ba355c2cb05cd18e61fd83b28bb30a4c8aa43bb82de04220fbc2fd05f61a8c0a283ba81cf0bf417d93f4810f039c57e8601010d039e04380e703ee4bec2ec8455103e2aac2268a9d15ae2a240878ff28bb3021c2fa8b0286f31b0c37741f7810e17d458181f71e461eac55590e906f2021c40f844d161e3fcc22a8a9086f3207c0908aaa83ef207c07381f7010e0b3403b904502162b1414c86aa842f434c16e40e7810e0b34191831908122aac1928acf07ca085c073844f0586223c2fa844d05522a5a073c08715560f940fb80e714e2049c03b8f230f560de48c3933086f30b3419283230586213c5474217810e2aac56783e501ce0b344c5829f06460c64204832505fe0bec10b803525de0b0c2ec888f0b7a07d411e860705522a4a10bc08715562b3c1f280e7059a262c14f81cd06460c6420482fd05f6176444d88a50b7a22e431c8379010e17d4304867f1556039c10b8a7f14f6114434c8a7514e64a1c526cf0521d1085e0fb80770e2a1c6479187910e1e1eac04386070bea2aac2d882cd230e2934724821706112936526845114b1262e5678087155607dc1668323063210241f2887c83ef07dc40fc0e714d507de134808681cf021c40f80e7154e39b43008ab281cf039c532912303ee262c52d8a5f15ae2a2454e8ae70086498a4c5c1f7010e0b34192832301ce207c53282c3063210244c582a915022a5614d8fde931739b454c8ab483ef021c0738a65224607dc3008b1483ef07dc3008a94903f039c043898b103d2a6e019929893170994166832506460c9c5558a6515120b0c15494091536296c14e817f13152a6e55582cd06460c642048acf15330f944474a658066299240fc0e7224600cc0438aab15fa2b5c2d6881f151229960228ec8903f09940e282a92812010c7dc41f795a61e3a073ca5303ee2ae40fb808706320c94166824704322aac18c832701ce207a355c32306320bf417d83b307761a6c20841f7810e0b34191831903ee1024311861505fa39b45558acf07ca22942ec86ab26520a5e1ad8a9c83ef00dc17d82ff052e07bc0fb83250632021c166824b0aa6180457e4a5b82764b42525ce2f2625207e06c881e909f0aa444745d985fa0bec2acc89b114a0dec45e444186f6452a0c6c6270c2a0bfc17d828d006e06342ac81f684a3413c8a54087959617645558251010d06567f485e0810f021c544418d851a00dc9db40878882021c0aa810f23161eac8a687a8810f11040438043031a213c0ca8a5b1495213e0c684412562213c03b810b25a1296e17e830125a2042c03b87151c6e501a0c6c44104c6063413b8a5b27f62b1a0c6c027031a4f1422d81971ee5021e220808714ca502c5254a6588824b440858ec10e361d2ca0e8151252106560138194810f11040438715109e4b44085807300ee009401782631f564fec55f484f954a44c454c93fb0516098c76e8a9a810f38dc73294030882002c5328151010e213c13b90b894cb11049e4800106460c9c0bf92d102165064039484f85fa0c040848aa4888311045358a65109e00cc7d594170086) (ReplayFast.packedGroup 6 0xfcc9a582331c4e3f2c080804d03d20b844a2894683d3072417581e90045013617d93b71d6e183432586470c82389c7ed822701be083424981a902020fcc9a58233080e117c30880cd0092082c10787cf051e01344ba44939c4e3f2c0bfc4931079037e11393b7068e08347138ea91f9606d406f8091046a3dd40bf8103021e20f2255c27313a901367e582fb0cb2207c119804d05d6098c4bb8ddd17822fd408f84aa92eb08342f08fcb12ea27244c1934b009a25da4c1cb25164617c458c4977a78a2e0a4bacc29271e30aa106c2370b4e16940f5820d05d5136647188d709b2215a087c10f1de22f02087c10f196a049c64a410f8236043c6854971998236c408d8bfe92d7154c2d346838d063c646d946838d0a1a0c6ef44ab92de25d42558970929725ac4b989770d9a33824a3cdb117fe4cec139894a928b33046ee811f1b61089e2be8349044d2396472858f0b0a2512472c9470b0e260a0bfc3cf02fd083e32d820f269615dc1f9804b232d207e32c83d12695089e40f920f11ca0bac11381eb230626f240fc9bd11ca207c106c3cd0cb608349a548e98b0e23a20bfc10702fd26f61138eb70c96239a472d20f046a416c90781e5044e0d1c17d83f31c522392113d20f068e26f411393c707e62fac9e4c60d06214f1e4de920f046a416a4dec9bd21a1496e13a8bee8ee704b408b8772948b0d1c17d831101ca183471a81c924b526f60d781a907e6150490793b7068e26e432d934b041a072410782eb03d2008c08289bb8622184c05149b9937226f44dd8a44a78b464c6394367896212bc46842bb87960d9a026c04d0576024a9dbc34707960c443078366a76b4ec442084ab107d4ec642388d5095a23829d7d3a71b16179c6c053a78c02254e2f48dd6929f25444a984ab129d4d1e014846b268d4e9627c93fc958f129c563539d9c661d1c76e486782c213d424f8866a553058424f850b0e461f14954808c9e7f458401e8f3ea52f2ee46d7510382c241d494b8edc9613440c584539982c2443271cce3920d54d963348e670c7616fa7e2c13d052a3b0c83085c4963b05547e2808900222c74391535d82c242f29a6d0c30fc2134c22d53499b5617e46d845099e461422354c0c91cd2042224bc47909f2125a2a8c34f275d0eb625f83ad0d51152e2e185c50aa2152c9e3533f80560152997c5451bb94c5e39c8761274938be8bf8e2f04b142862d790a0958b13ec2538159262e2b143e28009265d4cee1ad8cc0a61735341ad8c9694374c2c68b4a0194020dbc50d5331869e19ba4aec7b90fb22572994c02b27614c3e89d82ee9377161c4dd49b98b1e16142c489b8a61734642a28cea99c336dc1ad8ce0a5f70d941e993caa5df0ca418d82469e77009c79d9162a50b009c8434e31a06638c44a65029a0523ec28ccc099094a00a48cc516da2da1caa53fc12514fd445601e911491f3058476e40ab8132045c05840a9815602a494240ab91f202ac4b052e181a641b2875c04321d54b462318106a15b1c64387872f215935268bd8e9e97d70bec1a2833493df1b8c743437f871e0dfc4f749f397d635221b8c37107160e0c4f952838086461e8c390ef20d53ebe20a803d1f5d39560158e54a44b08641108d5ca0f7056483d5215805a4d72848c41521211cc611587308e6f00a439b520d83164c3a8d2c28b2349407e20a901ea27b147489e520584ca489231cc1410c71422614791ae818f031c8444ab1810e2ac258dc039163539c69bc8e708327048c0c9405b8052016a856c0292159477e0688ec8a2d3141c8b4519988d63c2c84793469e17140c78551798052140c8b7c0d5232945563d489bea2a71c2c79b514d804e43dc7b951398fe213aa86dc4a726ba2b1c38a84d32739434e01e8ad389ee2b4a867c42708bd41fe71b86ff001a41aa83dc67b09fe0434068907aa09f04740aa8f7f0e2a447400080031f893fa600086b29fa30a9c9d047eb8f561fac3d44fcf804e43da7e4c21922f129fe014850301aa29fa7dac0731ef71c743819022962b010c79c4a3f962a3dea50ec27726e5285e904879b0e5242ba0dcc1b9143a06f250ac42d26e1276e00c8fb48d931b2450b86db147d1b2636486d1142927564e989db09122752442c8890b6a22127d5c1030cc232f27cbc2771bf53e5609981a28ff31fe43f04f8988d6360a7c3cca31b0a059462f4a2797a644e45134a25a2722f4a511ca251446122c5154f7580320074034401b803e006c0344f5984f60a046b94a1f88d62fea0dfc3cd07b206fa477ca1f11dd291e36f8a46943f1b3436886c9143d291e36d8a469e1b0b8c1a5930a9e0b2fdc0218bac842f0aa410b86b29dbb13ec9064ec9824a41ca74ac1651f9238c48614e8f88d611bc460459ba28a04bc2cd4bcf8e463a425dcc03d24f22c563cd87131e6d2c3e24f84f722dd2c2608a919a95a74cfc22d4ac7805a3a54747935c958b409c7e790c6957f1eb43879198956b13dc22d90db1ee12ace34c9038954f45b43db4aa585020aa49a44a99800204940048efa952f053c0824a939c5e0982548c51123bd2a3e14e838c94ff11ac94147eb8e7238dc3f54a658e461e4c9da42b78e2a38dc7ca82b694af05bc8a94a4f8a463e1a521c29d24992886283916e943b0d340724a19804e01e23c1c13b242914f61ad92530f060e42104c2090a7a))))) (q (q (q (ReplayFast.packedGroup 6 0x27ac256842d0486168a1f8c08715be179c01c408794f6021c327868b14d62b2c04883f08d172b2c8af8033224618e476d8b1b15be2bbc56b8ae7159e1054278849f02621a1c2d68ee08ceb09c46fd464f888e2c0a043c0870c9e19d458b8443162119d633a837c874f2b2ca098235074d19d633a864f064e2b2c0488323030e2a2456b81610852214a33ac64f1562110c557464f95562bbc8608acb01222a22325c49f09e23f5a31ac4650e3218c6397862d81324d1a079c03b1e71017e04c8271038a3e9402f86fd0e461d8c04480f32295171e216937e8b730a9c9c844d9a4122b5a256d17515ed122630a83190cd90ec61d881c087e303bc56f43bb805a2a921d3c035263d0e963b08fb2868316c401c8ade83bb0df431c8ace81eb1054875407b91460dbc45840618552292c3c7405f8ec2071485f86fb01ea452a026d1c700be01341d383a9098e11bc17d8347009a0e5c1d390d103520fc40308e7703ba07b403d805f07f60ffc1d2922d07760ea42dc84d91b1a0d045f285c7095a12222e3c115020a32a2244c97912fa12244bf45b985f60d1c0268397074e43440d483f100c239dc0ee81ed00f6017c1dd831313590eee32e8f450775136602683a500be01ec26c43bb804604141dd44d985ae171a258c9730b1e2502257cc0102423462135c26b04ee2f7a256c6dd0db226121c0c5c501d10d9e363887485eb0f4435f41db83b63c545e44227977604645fd4061a38e01341d28061126a19341c0834705f6083c07183f125da38d2107c03509b103b60928e8480c30d1c071804d074e0ea40da834100c1020e13589f280c301341fd808301da0e04030822723b2083a113c26b17c901860268061074a21fa041c0ed00c20e04041804d074a43440da887f07f60e9c1d482f523b20d0411342f58682306a113d3411b41083e13582711a89076e09781211a2503b602f80ec81270f3c1e6809281db01ec02683a50b8e01341d383a9068203b2080c23503b503b603d80610702020c02683a70752231441e88cd01da06a408085b9041e239a080c3810106048469a40ed874e0e5c1b681010b72041403880ec8203239c45688590daa18bc33a82f522f61a2a076c64f19a901ee320804d068e01ea030c04d068e0184320807b8c6219b2031c44b08650186030804d074a0e9c1d4834700c6089c076406380c2018c1c08083009a0e941d48367110a3682030d1c700c6017c0808381010601341d283a700c201ec1b38da104ee2f921b3c34706cd083e24888d2820301341d383a90681018e1a3806301c903b64a780ed095a2792076c4b1095e2772031c04d21a20fc40d481b50c6a0e941d383970752018c030862d202e083c080881f01da4d2a316c04d074a434491681b50702020c1d383a90b8e0d047ac862c8c6b01341a3863187fe038a316cc1b04fa2f62256c4ad13c1171e4418887092222022c6c6c70ff50e0602f8380898b09a44f94381a38e01341d383a9098a24d41d2803507021366114820e870301341d383a9072e0bec40f90d103520fc471a83ff26a203b699e80ec83b700d43e7806881db195c32e84d115462c8407681da86cf01341fd80e286830d9c9da43118232045460f40ed86220d0407688410daa211a1a0c8b10daa22aa188c8570daa21720edc845115e03b442d4083809a0ea41d285c6809b0d1c0ed804d241e08a4072404d8fce0d1c820808306224edc4578347009a076c1948409036a4edc24888aa8623020c1a3804d03b60ca420481b50ee6102c36281a9068212c431a83810cea1a2c3fa87ef0ee21df4188864b05ea136424889890c62265a26cc04d068e076c19484090352216a17ac3c505e90d061a3804d03b60ca420481b511c21364041cfdb11aa0d1c02681db065210240d781b51fb613144688773068e01340ed832908161b1420481a9276e3f6c2578083132a28341e280ed070219d474f87810fee0c44316868a81071dcc2578347009a076c194840b0d8a10240d481b506624edc7ed82fb0c5e217c1a0858d0f6a0e046be821b044235445ba8f45006a020a3dacfdb068e4ccc50543418d8a12bc31783410fca1ed4454868b87021a2a42fc987133e0f1407683810cea35243454773a3fa01340ed8347065210240d781b51fb61dcc4204093808a024a42ac5530b411dce3b9883e8927211c42486c71089076e0ed804d1fb6124c20781b5035e20fc80d91908ee712444224493868e0bec249832d1d96038a0edc347044e1dca051c4f71d8d020e0858ea9241e0414051820d03b6020a3b9c10b09260f3c9db810502163aa4907921704190d9e085836727611d9e0988daa8b4f04b46be44d9892223aa268c4d90b4e217c26888548cb336dc6d784fd1b55169e26984d511b1124e1a393c9269508be139936684170f34105934a81470d1c4dd405f868e089a026c34701ca08bc1a383110c26028c325804d241e018402f80e307e629140edc1db004508be1a3822f01c508ce0488c72845f4edc0d481af0209089e0da80e2841f07240f9420d8ee608340978cb2841b1dcc3b341e98b5228720bfcbf5025e36f2026c04d241d037e11785a6809b3adc320822701be08347138fcb009a06d40bf404d9d6e183432082fb068e083406f822709260fcc119804d1eea0392026c2fb276e089c75b860d0c82037c10684930352) (ReplayFast.packedGroup 6 0x43c4a54861897e1a8c83047e588921a642a98e670aea1a8c0f3845508a6113c51e8a390aa600dc35ecbff1be237946e986151b6115d62a98035239113a634c855326c9138e43082d310ed018e27181ed006a079c2a785530b7a018c2ba84e888eb0bc423a8d7c8aeb1134223843289d319dc01b801911863a1c89786c31fce1a6c34c86e5021215d40a6820d06e623946d84063888a018a271c4e303da079c2a785530b7a1af2271c45109c6154c46184e90fca2312461c6e3177a0c6c16346bd8cee00dc00c81cd0d7a27bc743912f0d863f9c362869b0d321b940848575029a083451c88d28d7b073422686bd0d8a1a6c35c86e30bba230a469c97306e606144b048c3947207343c5889d114e232c43f837703091af633b86bd0eea0bd4194831b0aee2ef451c889d114e232c459887f06ee29d235ed13508a21af2248c9ab134612444d2457586521ae42ba48b1893e3ea2457d27927561e6a456ce391d8122ae0278aaa91530f8416d82d4914704b45e448859a1221d40988bcc910333f42818cfa868f08e401a806d00360d1c0f7487590ea04840928bf290eb34245e3420385c6080a172c34b05ca102a42fc1af1dcd10261a582e5081118fe31f846c90b70a447ef4709805e25222e7c49f0a164aa48b285d10b9e0f06046923b09bd0cf61e081fb067a1c22429cddf265e3562328c68d0b7d131622284431b89020e04184c50ca22f6a423c09924c90dae0a881b6862714a492842df8c7e488202ec05d06d60b7c090811519261fbc0968313108e214c66185fd198d214e34e8cb0908f042c08a812119261fbc81c8115198e04b408a812119261fbc16f83130bfa330a36bc8e111be1b5c45b4313a7ce32c216fc2df0626045441dc60119850c4e08a812d196204540908c930fde00b416f92c5197e401c79187ab137d0b7e08a8ca280bb04bc16f811500ba0c4c5a147f7837a4ddc3faceaf01c90c4e09081151926149c08587f5142a11149c384471d0e0c4a3fac1150fee1fd440fc5e319811fd608a87f48fef048408a8c93025a042c3fb8cc3088e4e1c3518699196a32dc3fdc5eb1b6d1fde02e8121022a324c085871716820b9c5a547178a4e4dba24bc65f092d0b9e351938680bb1fbc02e8121022a324c09682e70e2e32ea3fac44719891c5e06a8cb123861c5c66147e59186122c465449b8cbe13e424d436b822a32ea173c05d022a0b9c65d4313997e33149d28cc685cf112461c405d822a1f9408a87f5198a017409681150242324c3fa87f70216328c658826305ce179c66142e78d464bac173831325c90b9e35183fb139a3ef41b583d305cd017609681150fea1fdc06a802d00ea1c64387805d0426328c6628cb10bce17c4661840d198d1fde2fa8cc48feb035408a802d0fea3aac22a8c388feb035408a802d025a098c3fa87f708aa492c61b47f784ee115462047f584c646847bc850f09ee1c3479187f508a23d2466c47f5a05e492c6db47ef822a1f960978cbc8f9f0c7c18d81868f6b4bbc79647af843200ac313477f86520c6c125474584de41e21e2c3c51d3e059c3a2877e8f030f3c0c3477d893e442a1dbc36b076d1dce04490ef21d11dc63dc912d096d1bb601591168db300f436ac0590b0e0c2202fc03100bd1afe278849f0f5d1a2e15a82712131040611a810100364e34036464f88a236ba320c5a904ee0ad43e980050002395c85c406b809610ac03546398c0e17e46be915f1b65080e1a58203048d0a5e4a68165094e026414b87228c5300d411e920a8c4f00ec8bb87211cb1188e3b092048c3b140c753461589fa04b48cd45cda0461d8c3ca920889a309a45409006890b1144297447590620b6c41d41a983520d7a236c34f0cd50bce31b838705e50e263209014864f26c42ad863b0de50c8e230838885fb3a1c2e242fb80660776121920a831b051c8de40f188f210fc27b80f10f92173c26d40f188f21e5c2e640ef89f22a7a027c323009e2b2c0778a6b03ba063417d8307157103be078832315be03bc56540f1864e0c8c56f804f15fa0bf456789d101e10bf62368a6b064e296c54e92150e2a38cc08a835b1df2129c56042fb864e296c54e82fd05f64f8a236c32714b62a74191804f15960bf417d81dd031a050c08b8ebf15710c9e1918adf009e021c5298acb0c2a0c64314832705fa0bec573846d08ea039493a846b01aa29ac492892d03ba063431c9343060e4c2a23ac08706462b7c5738a5322f22a22192c407149d0c8e31183230c520c9c192852714b6111c2248445090a1b0c0c484d115dd0c96573808714a6185418c8629064e11d4072846b01aa20a2027cacb064a0c8c2d8803915be013c14983fb1cba0bb2027c04f14d62b3c13985b100722b7c2228aef010e294c30e8a9d1c621124544461d809e29ac2d8803915be11145778a5b1bf62b9a027c04f159513662d787a6895b026483e4489852a170a1f8c589119506360c68aca874f00bc13787d2810f021c2e58acb01220c94191861d07e212b47218235074e10b479582cb091112b62568a6b15960fc40488a89010e172c19283230c3a2ae416584d9085a090c2218f2b0913117c17786ed0911136681187630f2a2bdc22184d8895b0fc456580911512021c2e586270c2a0c9419182fb1ed6457c8918fdf0abe2ae457e857b05220b2c5678307056a)) (q (ReplayFast.packedGroup 6 0x2f2450e8d1921ee3d2250ec7e3141b4adc6754a0b805202ea4e9d02f1a3922063f189b519d51f8e67b86011a3233dc4e98d0f0fc622024fdcd1509fa34723f1ce550e1a1d4410c802b0c1234748178ff904c61f8a4e9c9d319ed27568178d8c93a722043038d1719d6154c3048ff91a39251e77c8f2f128d0f0e0e282710b5a0f0c98948819a1e274c01484591101274e68789d5005218044e98d3493e718042fa8d3c93ab343c4ea8f3f13e5274e28189d293e72f3467e802704d243f24f7c027179127ae2fa8d1a93ab343c67b89d513a2344a4eac9d519ee27963038d1693ab470467548819102274e06a911493a349ec72a49cd9a6e17d467e49c99a361f662fa8cf68b77098c1114593a1ca4a2a220c1331e6907562d681c50fb21d443b085bb08820752157c0d509ee4652111c2b5214d02ee01d87a90f5a38dc387808b011245dc7bc82b1055e02ec111434d88b2030c68742f9869a0a7a17bc2f705f21be2102c2050b261e324dec043163904760b2811d20c51afe18389fe813b0c1c984809c817311ac35f40b38172000c05949bb87ae11443ba4345868a079473949b7947238944d349ab934e1e3451c49a3882a127c7a845838b06458a4cfc21b16b9265e5d0821b16cd26562c3916285e70e1c17949918bda37b24c4c5e31b61261e1ff86f6930b0c249d48ed8930702446bf4707821e38f22e7c1610b9d1a2652f91608ca30c7c77e46378aa61942179c63705e61c1c344497f827649fa4bbc6770c763f8a4bac35b194d25ce6a9826d17b9253e2fa894ba75e36224a4c2ab056a318a125c31f065e092a491c0311245251e13393448627051418949458526493226cc41509b10e2e0488b7286ff0e2c1bf454d8da2291a29fc11923310d362a6853e83530d340d443ad8dd60eb2056c63b015925061e89336812f09c404b40bd804e02f215bc027056d24be3a9904c925b09b45374925805a4d62491c2831c5508c611e823092274eec79548e5824a3bea46cc02b1ddd2356a098f6891a7296c7a748c382ca324a442c05d17de045c5dd487584e234fa135c26b23da36221d4c3a91cc51f9679987e490c321842fe85e51bad21866ea85f11be51f96600826f1abd1f1e3e385f70bfa374a3e3cded0c063752374d1f704ee496a113c7ef044d19f633e8e888dcf36ac1ad8cba858f0f74163410f821e0ad41558c5e866f0c744db42f3866e0bca1c2c38517de2f7c13c8bd28d7b37bc15a8c728cbb009c76c8f2301790df6027837c8c671ce43b094108c27009c7594575801e0742274c2691eba1aca272c1c504323eba258c607092317d4710448f828201f223ad0331f863dc2236c31f1d31118615a808c8183184c060445d894a0464785442588de119a211c13702de04121f6c16923190d063a592fe864f034c9f643198086058404490711de50c0627d87c682d30c0405091cc815305a49814063806a154c05493d500c5079e3018d8c80c7018c01a8553087102a603180350aa6117421c4063806e079c054806306320c9c1a08553084a0fb21a0c69b0a461b9c1a0432783ce0c6403183270dce04521a0c14f096222140918874864f0d0401b832708462fe2193c34100c613b405480250cfe0c9c211c1e70632153c2a98443088e15cc1f643279b9e0c9c6e843eda6ca28e21a0c6430b7a154c0f38063063221a430186070b1e232c37380ad05e2363218cc3190aa60d042228dd28683018c0548035006e00942a9867f1ba62e0c1a08e1508862ee46ff434189da2ffc6f28327893e04bc7eb40638aa6018c193845f1ba50c9e0318319815200dc2a98bff24ea37720f6c65b0cae28e2056c6e908d9018e05481ed0aa616f4321846f015a195c337936524ba0c7c18c869b0d1a473403183271b560d042358dce8683274c4fc838314210c9e00c84450886120c23340638b7a00d40f68063015202b492e855326ca0c9c34d834108de47fa1a0cb7f1b5a03544898923070624ba056c0a908de07b40f380370aa628e421183ed068211ac5fd84251bb613dc4fd80ad233510962a785530c650d061a089a287db11bc6e7849108d60d062c78a2a822b0fb443440a983ce15d427483411472153c2a98633022a02a2211c443088e28f2054c1e70aea13a41a08a39015200d42a7855308c210942bb43418d32154c1a0844508a2374c6f883738be237ba1a0c373068213a40548575006a154c2118461889a3f94212c741091d0dce1a086990d4600dc2a98a3d088e1af21a0c553068200d46f28b831772371a1a0c0a90fca15d43478035006e009400b8553039a109422684430cba0d048e684610986042c5ff8c7315ea2e0c57c8def056e3dca087cd8b055231da054c6990aa64d942a9854f03ce1a642ba80a9021e230c25e868f06e628e21f6c58f11950dce32d80190a9e154c08a84670682473208ac42307da120a087c6331cce28e2054c4bf0aea1a643518063006e00642a980a909ca14747338103021d02a625e84bf0fca15d434c86a300c607b401a81e7006e154c2de864310c20da423a8373015211b408740a988ea0dcc08a81b501522ed46108991178102a602e80a912dd11d66d78cb518d22fd47188b76822b06b41b98cb517ea045423a486180322182461c4bf0aea1a64351806303ce00dc00c85530886149c2238a3d1cce28e4430810f86d2) (ReplayFast.packedGroup 6 0x279600a8459151231bc5bf8acb005637843bbc9e50eed2b2e50e8d74946f115451b8bb09513030c6f049e5a1661c2a0bbc01513ca2a240bb8ac195622ae622a8bac95634304327c45117f905de00a864f02ed2a962288de48c9f193c5528aaf88aa317a552d0c1153b11446c2464fa1d21ec43a6850b15364cb422a8c672182193a0bbc0150a16116421881769513279400a845518de43044fd49e594de279460189eb8bea2f7a4f2c01513d62792540c30708d62a024f5c0330a1643a43d587b9153a2a945448d7d24fe3e2409d89ea95131eac396812b1f122a22554c30701652a9654d90e90f621d343d587610a1648149968db4954737a41808cc4953b34fc53dc5f51ac1279600a8a7b13ca1bb45b44a89860e2a0606980b294f7005487487ad0e1e27948878b5a93cb00544f290e894df3784527c5f51b05292601892e082ef11440bb4a37a30e114460b4a2b87ca3c5a506ca4f0e1927ee2288dda93e74c9c5ae49ef862e35f2383c70718ed27ae25a8ca293cb00544f587ad0e1e1eac3b089e493d71eb43878f1d16b9279672a9205170d272694c814a8e7b140c12b4015802a343a29cc28b2771142601781c504de437c03a441b89ee3a9a10ec6b70a5d005610e8539002a27245a98091188a1cf468d85090835272629c860119ed106e02187230f261eac861841b1392116a39ec0910c82311233bc2cb065e01348ea45399a321cf400a8539043a2d4c4f28d1b25ba344c8a48d1309e219da4f2c091188a17b468b8a65012231148128a0c8e7b346429c80150e7a33dc4f5924b053233ac22a90452002311239eccf713ca09a43048d1d0d361f2c39e8cea8f970a648d74015802a2f2229cc0150f962f2468c89f3051e27ec68d89ef256e14e24f7cd0704e6344c09980771e461eac4f749fb8bda42324f9c7d91a36115451549d382662736939807689a33c8c3b084d0914708d4048828f0aa6441c175820f1c891f2e00a821d0f962f245a98ceb1a0e228c81080910346311438a8f230f22010c8318a6523361f8468d89c989a619da3f1c26d1f191f2e00a8d190fc60a7c3e547e3802a344c93a8bc88fb7476c9cf47cb99ee18244e9473d805e3b4475345bba29e2922111ce650f223ecc96a916283c316b413687da802b078400a89c9043a343c4da841516a642dc8af8c931a323114021805f19d5005668781e114de00545518ee9028e16c411190b719260d6c7d08cf6844727ec6be401583c229bc7748147021642dc64980331392088c62280151a31151e51b9004802b010c20a807f04c639b422885470b7607140188099002a1bf439e87251d361e3c67f45bb99ce33c42c1c2a901fd151e6be8daf055246d2111c1e114de3ba40a3803300fe27241118c430fc6341402185ba894329242c181d083c3343c537803303c2428c55184a105224a7409d8c931a26129468c8043082a42fc02f872319d638f411a82a705d512862508a6f03c22a8c6898d070066428c68c8aa90b9601fc1468ceb094707548b044a194de078401990a30fae34620f0c1e109422a9467c44a199ee2a740f0cd0f19ee1f2c551804314de00cc03f85b103c21f8c2dd8d0483c32abc4e641d5860e00c40e28275082a1eac3d48751217e07543c881d1094612842a381e122c50f1691e878e81ff0d6c253816520761c8c39c8761151203fa111c9f3078a29ec01982a90f1e099c39187390ec2088c540829b2096489c0858c9306b63cc2111c2670086088c68d43c5939217d462640bf8b5a105422d87ab0f521d8485f91651c6e1e4412f84a321861f8405f83c4953b2a74557ca9f15452aae3dc845c954b180469249fb8c0236ca3e5caa31a1e11444fd87cb25163b1c22d4aa39392311254fd4010f1d2a763008d349513003c12c4a818bea33d253dc5f51a19272610e89c901222d4a53ad40f2295272622a89c894df08745a94a6b893e13c425b4a53887a4c42527c7510a91291e1688390848309049d647db8fb62922522c7bb09b31cbc05943b58b5e12941ad83b509b11f8e6818e6d19cd0876687821d0fc628ae6228451156a34520b3c02b007a10543d482f70f52059c3c88653061127ee55a8d309103196c9c047e388aa087610e87d78bce346a3bdc29107191d0e138802b007a10543d587a90f5a42fc0ea87910e1e128425185470612078402c421d843a22046878bc90bbf00ac76f456784de435a29cd02f1a2e180c68e421d9456087468c43c7822e0a5a10ec7e3052a22040158d0f043a114481783c713f6116a1e3c2950b8a177c522421d9a1e00f410e8c451a360d368599152862f09b4111421d8fc60a5444081cd069a06340408d0d027a09b41838c9310f20d6c8ed92fb10f50806269914282cf00ac01e84150f561ea43d68e370f221c3c71e90c30612450c02c8201078e02fc10e83170ef61d0c3eb85670a721e748b284a502cd28f61368a489457343c3f18881147a346401582950b8a344c52285df13df4a2c33bc4511a29177e01e87a90f5a27bc38784510bbe19dc02c82131455291622a8c44947b344c6878a3d22c21ea471b90af1a3528f63f18c45069a346a515c2e90dca0bd236cc7a90f5a1e4438786d8943b0ad44c549ef807a38dc3c8808b25aa0c22440c7e31a1e22044f78d1717923fdc86b827704e6346468392dd03b527be44089ef1a1e))) (q (q (ReplayFast.packedGroup 6 0x73423581849637116458d80c31cda253a58dce6d1be52c5e39a87a38bce378239ace6d1bbd12765dc8d9e816b001405a41858a22116c3d587b909c21eb43d1812501a6143439a818509392c467368dec958300543448ac1019d1abe35785e095fb2ff48608bac819f1a2406782458bce300a067c689019e005457e8c0118062f4c02190c117fa17c4602851b038a0c5c5f79363204209145dd4afd8d122eb4551ca7908b2300c0618bde94f317d46014689819e0054344845114a229e4860918b0dda2e043d48e3712d242dc65f4a79a182462c3d487ad1c6e1c3c4b48c9d027a47e47748b6294a3114400a8aa30a22116c3d487a115fa29e49ab845514a12bf63768acf88aa2cd2551c451002a356c288845b0f521e443d0927926ae2d7485b8c9694fb0c544b24a7988aa31c2533cb85038a42dc5338cc2874b0e943c74a51a16e30e24f7cb2516b9275e58c8b84937b1ce43b080fa92bb4d5c6204937994641ec6c2482798e241ec61c478588aa314a344c0cf0d12179c3c2409d88d202723b9c77323151e1600a8d610dda2e1c28890b71dd2116c66281470f56034c04c87778eee36d2344c0cf0d12010c0c18df31abe0e448ad8afc8eef1cb43a743918bea36220c1c0cf0d1200541c881830eee457c07084590862144486080d3170224dc28d8aea8eef010c4ae8a7d00662a3c2fa89ee8307005402980e1030600ac3bb418380a611640c184310a22430406c89370a36356a1c8c015104e0e448af8b86872335846c58b870a2200cc5478db504f20f94069830702464bfc3a487470e5a1e1471b874f072225a4861809506b24aac6624773a1de25a2344c773137a2b3c63a845913ae024434449d7a45e37cc15081471dd217d45b849bd9abe1dce00a89bd13ae1dcc1318295053a2b3c53c8a51216e114c774810b15462c442fa8d7d0602328a588ccbf1b5e361429ec30707ca0aac29e4aa3954636d253ccb87052a29f2525c4ff0f851dce7ef84590ee6292c3b980e1002a1164015908714f237a40618c708ee71dcc558cb8714fb17d45b44773802a29f401590870ee637a253ec0e1002a29e628d84590862144406c893693af005422c89d7052a0a742078a5108a629362998a4c945728ac6c683e91af9294662f85f518ed29365268d8d1afa14541f488b6949b28ac9694a4b9496030c5c34a4ba2be2cd24ebc8271fbe2bac5c3482780a6038400a84590862034c41349bd88b2358406b895d8bea34fa3b9c5f51b090756049840882ef00c449640d79ac2030c62940cf802a05dc0ea80cf1562035a1fed0c108a22efa06bc0cf002a0ff44de817703aa035c4eb43c3850a1a1c095895c81af010c58e83c322c2071413885ad0ee61eac0a8872d0ec2097c1ac80d693af179c5ee43c38d162f0a0feca4b1c79035e5a08108819f05dc0ea8bad02ee075406783fd012218045ef40cf802a05dc0ea80cf164e1bb45d440cf802a26f41fe817703aa1154285845913ae0b340618b2f14f22f7453e803d21d200ac3d587a90f5a44543b087910e1e035c067830900b207f41e149d78c022ca43768bd0937b05dc0ea8bfa87fb05dc0ea8c0084474f0448941d5962e088c0ea801507fa35744de8cc1149a31cc3008d87164636c414289d71bca17f42f38df11bde1adc2d68a50937b29344de8c72949b02443008d8687fb2c5c00a822303aa29343008ba107fa2f0458d8b10978304ec5918875038a45843d587a90ec238dc8a590c306b24e4a588ca4d0b5a2c0c6d7868b08a236d21fec015149a010c58e8ca307fa32c4142868b0b5a33142fe8cc716222c0c65f43ad875a0bc21fec243002a010c58e829105e217f41fe8cc69743010c58e8d3f192e2c8c6a68ba113ae356a5d0c5e716eb11446b04b41812a00c44724a4d8c022c945a08b751742317c5918c67149a46da5d0c0910b5a4c146be813b1dd12dd65928b41167a317c5918b1b18cd2d065a080910bce11546c54b41882a317c61c8243094a071413885ad25ee3e7463382a728192cf604884531b092c9662980911a7d2c6e0928b1a874b099415483a50e452c8616185e0962f00541118b171abe010c0ea8a9f1b12498c6618b2116470a4409d929c964304946d98b1b860e1cd258bc1d5162e2c6663a80911b112c5e9118aa18bea37ca111c015162e377c6ac85fd0bce09c42d68de1044643046ed42239bc61adc1118aa0813b00c413c809c962f075463780911b061154573c5f51bc12b3e376801483ab00545678ae723722d740ea8b8496231adc528d16104461ea20eac68b03a9275e9e1909b236d07565c3801514a2142c4eb8b7303aa116a4ebc0150b5a2c0c5c0827100c22da42858459052210c48b089d70f5214d435b82229607105424f90cd27852bf618b8db28e6b142c23580d31c2e1cd40594ae7802a2b3c9938afd15cd1956329865508312bf622c8b3508aa2e1c0618af78c022da2573c015159e2b5e9938b84813b048c04e4acf9ab200543768b7e93cb2cf4344c0c3174505de0bb89e5159e02448af8015175a2ac4048915f175a1a246014acf82ee27945678455002a11449938b8121822cd2567c01515ae44645678b8695af11640618b870dda3582567cb35146f297c87449e582ee00544f2915f01222ec40218a37183a2b2e52f918a93cb05dc00a89e508a235645bf90c91bb5) (ReplayFast.packedGroup 6 0x2b042728e6d1b11283620b801509ca03b45068a471afa0bfc6c44a47a2b6444c6d94a0d882e005408b80ed02863d0422c8417139310c441e44e58c0213924cfc57d059a267a496c1471dd11396272892d1cda330a4a7c451238230fc9418cd689cb13944a7492d81da13944a79229082e00544968e6d1b66292c8fd492d89ca24b44a78e6d18e9253e20b80710c0e1a22496c4e5082e1dcc00a47019e822d0a272c60109ca330c38080ed0286412c27282ff1752325a380c0ed028613947a0892c89cb03b427280371db5139604c80ed1e821c0476d8025170a13946af494796e231d2380c0ed02863d04380845305fe11544a78ba91ac2356c6a6930b094e045c4a3494f970e2acc575483b822e4c92380c0ed02861c0462980991e8200c42728b348e031c0455986091ac51c060218099082a00c44e846838e0210fc8f240fd84ce00a40e28a0c81db01c420b80ed030a17e405c8cbd082e03b400a80fd16fe00cc4e48dde81fb41ec84b883a81db02e465e8099082a03b401980fd0b62253c04891e318de36b402181170a8e376c02f85e706b609d46ac8de1051a21ec1b48889064a1a0a4a7c0b9197a03b458e80fc9077253c63740fd806602646ef915f17d639b403f8ee91b0636b46ac826302160c1c1ad8031038a07f463784531bb6129c07e873f0eae1c0c3c481d1148e09620fec031082a010c1d2843f0df903b605c8cbd08b2105c5bf80ed03fa20ec6ac828d23b236b413a9396907700f420a805f18de1e1622a87a283fb02e458e40ed817232f46ef80ed052a39b417f8d591b5a0c1c136835b10f221ec74685c481db02e40148cbd0132360c2728e6d1ab102e607680b900e2105c0fe8015030a1e142fc8cc28f0b0b342d984a521d21eac20a9327217e275a0fec0ed01722aac66187851686024461c85f90bfa33046638243274243d4153828d03fa325a3c2c78522f230e23c2c4550dab179c662425380621bf20e7cb5d0a8a2e12076c0b901da0a548af8459082e2d0c99380151cda0bfc64b8cb1060e073c2198cc1113a087c8ed8868839f32c464b92e70b224922076c0b9136a129405c8295082e073c129801501da142c87487710f55094e22c915f082e15f4219829521460bfc43f80250132129420a8785007a1b541298f7c8f0b2d741368b72839f02e40388417030a026485180252092042c17f84a5052a457c20a883b007a073c37e90cb16ea1e146b041cfa146009417f829522be116420b8d4d1b6210c40e292e710fe3ebc2c881cf11392dd674a8099094a105437e90cb16ea356a41dcb5d17062dcc13692e7060e164443c40b981722fcc5558e6d107502e605c8bf28dab00f439d870f0f2a1b524e4c9c91dd102e630380b917e72aac6514beb828249fa05ccaab10762aac54f84851dd2042c61c8453017232fa506c219141a39525f2c60118e92aae555916697bb00c487d414b80664a640a5807c97b7322c0488b968dfb045c04c81c506b61bf439d8ef897b310cc43445478086151a4e8c78f038a4a9207dc15506b6044407d492d956618245a7448580e2105c0c28415090a4d0c17f89d1007a2f642fa8d3f194635f4014892c97b300f417f9343082a2f6469f8ca31afa00a40734bd985fe4d0c5d484551ac12ea601481c504ca395410c8faf0e1a02643a88549196127469a18b6916ba2d0c252845511722e1a242c485166a317c4e88c52890b062c20a8bd9090a42bc15a85af0e46459486a87610bea34fc6c28ca31f6604d40b78263240112165d484851b152f665b48b5d0f1e0e9471b85af0f522e1c9458bd188a22e025e6c26d038a43825e3c5f918e92f0601e87650e1a1d44994499f886609244348221133d2efe3038d3f20ba2da25d8c60718bd2ea62e58ba9251611446ad92711b092ea63d481671c6e1e3c69f4b71a4e2357a581c45118e12a5e8f0928a929f114c6ed46838d06378a1dac11f0769121601e8d6118ee49bc72a43fd936a0ff422c894b0c0212123f5cb85198641ec6f3448588b2253c6f943fd802a462c9148553053630bc515904b02161ec43a685111e0d082e2fa86091bed0616593801516062b040c2820b17fe45842428ab90f5238dc86181511c7a0a9c3c887eb047a458c2b185e107fa2a5c14582ea952f1fc454b448595721ea422c8e37278608f42858e371c7a1214435845105a62f9a593c015160643a45608015030a082c3d6870f1e3a2caa581cac1030a2fec105c9b5041528de78d8b7284172c9c00a8a37041616b458186011539082e4da8b70803f007c023820b03dd2e8622a8c7296e32c9c00a90e90f5628dc20a85ad22ca18045a0cd8508a6317a593ca37136a2c763008d82962314449964a379622470400a8a37163a2c9c8e090e90f5238dc71e82a7246e08f414682ea964f010c8f78b84963b2c74021918708a2385258ed1c11bbd28de22a8c73238231d20c2cac1146e00540c287a2962f010c8f78b869597179c63b4aa38c02317a51bcac115462c5c00a8acb175a28dc6014acb802a30745658bb0962f2c5c58e8b271bda37bc5c1915f165317d46c34b27802a142c7368df3170a08f463a80430bea362414682eb05e2498c15383e1198638f45918727068236ca58ec0151cda386c5658c8c962f005401e91ef0e692a8e5608b1715452c6e14c91a6962f005458b8b1b030b)) (q (ReplayFast.packedGroup 6 0xac01e800526861eb438780590426127463382912575127654385e70e8512160ab80bf000a105c242801518a602444f94485a686314a0abc0bf000a105c0ab84852466005487487ab1762181c59e8455093e407c6c54485800a105c5d89343002a43a43d6870f177d055e0ab800500e2105c919818482af00140388417030a4d0c05f8aa3090a31d206bc09118b502fe0388417017e00540c2815701ae377c24e84a322be378484f8b7e8947360c9208de0893b01c420b80bf030a055c00a80d7008611448c38dda87fb00a49cc40d78bda0ff406b8b1722be37ca06bc3fd21d21ea43c891630ac638dc71e82a70086461c06b86ed093a11448af8b80893b379c2f086b70c0637d21fed0e90f5238dc2f680850e0e43a43d48e370086461c182c4510f1e361206bc043230e035a15cd2830029059e2288d4682af01c420b80bf01db17e40c240bf800a04d405f904901da17e40ab8166832704c46d941578afa03a422c841700a610cc463815722f235ca0abc0430afe1d92076c005026a02fc82480ed02ae377c0028135209237cc52f85f108b64a2c6fa84ed21fe379a0abc0ed000a04d405f90491bbe03b40028135017e41240ab800502cf04d4824923482af172c0c58d5f02ce4a2c90d40ed82ae03b43d1415781da02fc8bc81570bce00145808b871646128c6da4157817e00148bc815681db001409a80ed03260ae4002923316fd0ae62d68a97000a48cc5e84193832611440ffcbb91bb5064e01585cb0316010c20a816708b613b47a587610b5a09c40e28bdd212a097a076cd59000a02fc0768157826a2d74591846f1a9a11ac098883e81db0b346ac802915762adc05d928b01af11446ad40bf81da02fc06b815722f2179c6d1415781da02fc8bc8451093902fe07680d7017e03ae2f38d8a817f035c6c18d3f0b62001409a818b01d62da443a81c5253a0a841b680bf02a713c454e40ed8c02035e0a980d701da181c6c5823f1a7d054e06b80ed08a2181c0148d831b0a1b6494540ed81ae0014919860716d1035e06b81531b12035c0768d8282a7054c0768b7082a749c46ac40ed80a6121206bc00524662e142428b7e800b00144da8152800b035c00286d501da00142288bb9197d03b606b800501da01c420b87010eed035e0a989b50326054c06b800501da105c0ab82b9222607fc18280148573327c018821f20ba1c348ad8751038a36cc128c30704da07420ffc2950b86115496e8541186607fc61b415782a600140768071082e055c560419381ae001420b8193002a0ae4182800519860ae420b819304a10ae615c84170326005406b800501da00a406884e507fa472c66f44e5882e064c00a80d7000a0ae401480d1273202144a7845119b10ae620b8193002a035c00280710d120ae4182d09f19890ae60028cc30326105c038868904a300540a980d7000a03b414a8451205e00a406893990c0633720ffc26d1781064e0a9800501da055e8898cc282a700142728ca281af001427280ed08b2035c0a981570326457c0488c4083272cc422a80c31699055e0a989b502a6055c8af800501da327c27280d7082e299c00a415781da139400280d7082e01c4344815316960a548178603169d054e07684e5000a035c6568e6d09ca001420b801500e21a240ab8c3508aa054a0abd283195611440a9c5ed195d035e7a08143167e41245a54005800a094406b89b50fd50016128818b01ae03b40388417000a48a43bb400589ca094406b8a350ee600140a985e708a636920a9c5e718c900162728d7d04a2035c3b984550b962a14541918b06b609d42d6810d0f561ea43b0931724a6097c0ab815303fe001415c830503251fae0c58071082e1dde2fc86888ee71dcc128c0d701da116420a8417002a050c04c877722b63b6c040802504c61fac49b803d12ba209c0e282510bce0d6c6da48278eee03b420b801522b6050c7e584591e82209c6a6495d88b224dc01e81430102098c76d80251f96456c04c841508aa319c629835b038a094249bc14322b63d0420b8b35104e0e2a3f5c777082e005407681431f96035c20a80430fd6179c02f8d608fd7035c0768417002a3d043bb915b02861fac22c84511b5e209e08b89c88fd7010c20a85ad22651dde3bb84e5168203b420b80151e8213945dc8b688eef035c22c93af013203b42728777245235f422881170a8e36123bbc04309ca035c20a805f1a7d035e0768a0d149624dc06b8777006602443bd89b500fe36cc13187eb18b60d6c018830703261f144ae8c8f08a217b464847eb92d203ee39187390ec203ea3bbc0d7126e292c506818b08b21ddc3f589e5213e37ca3f5ca0d01ae11443f54777821a02644b490970a8e1c945cd8795241211445d140d7813224dc14a915f149615f4506818b01da116420b84331556209c5ba89b50186456c43f8bf3007a3c6c068870d0eee035a5f9cb6704da0e2a5bad15f052a2aac5ba8ba9a13e31da5bad15f052a2aac59a4827a2be1154228882716692aae086809912d2425c2a387250f2a48243018b8708a240bc5cf493789ca362450684e5126e00cc0768a8f1afa044452580991556317c22a8aeb8bda362a555c9690a8e1c946c2879508a248246c54937941a292c2728b69213e24dc2288d8a94972834525818b082e01c44da8ac0949728340c5841700e2) (q (ReplayFast.packedGroup 6 0x84c6d892fb2676229a3b9c5370ee51dde7c58f851f211dce0178ded050e44c42f387151bde38dc3c88ba10e0f3a9c86184510fc2134c6f24537860a14dc2ef802f04de15fe03a8ea70e2a42cc71b87911c7a430c3f082a709a615fc9d0850f1bee16962288dea8aff3a9c03a87151c6e430c3c887e109a642cc5e88b868a6f0c142bf870708aa024422c84170ee600f4218911b04c61fac413877708b623143d487ad0f221c3c1848ed30ac6084c2d185a50a6e0bc2413d2c5057d1dde3bb90d31bd51fae20386990a5230bc87a85610ded1dd63bb8b0b11a61dd23bbc5f109fa37a23bacdeb21b6331a3b9c455012211645c384310be22e242038ab30d3214a434a88b3028a233418a8b73070e2272383c707166a446c869828318e24b146334707805e4f5c63382831d4e143c63c8ab3274204e4153822f187115fe182857f0bbe1c1a3a1c6fb014a015a39ec0050fca446a383c45501221c1c52e8ba30be22e9429488d316961cf42298b9a8e7b105427b80f12736116a383c091005e0a1c2f38ea709ee114c5ce457f860a177c59a82cd005e2c6438382870afd1c1e63b87018bce31d2376c8d300b90e1604c8546860b1bb41828d8b000a2f7c1c292751b050e160028bdf1a7e00bc20b87011b0a0e1400a82578a22095a1c2c00517be34fc2f38d89005e114c9628c5f070a40d45324701800a2f7c97c8d3e8ddb17d43768701208a3c8c3d5827b005e0c1420b873d083646cc3008ea71bd237dc6f98511002a2acc229813918ee1c1c662473d8dda1c0413d802f060a18746f047358d1a1bc2383c04316111c061828a7a8ddb0c140028a788d5f14a434c88d724d61302344c0f1152d0c1622a830489cb00bc39e430589ca0c1462f464f8c3a2dfa272c45509ca0c14629802f04f615fe20d8b0289cb0c140028ab889472ad45524305860a128c55a8a9c8947114455a80891ab51076a0a8014860b001415ccab50c9d03f60998ee4819f1e4c3e2841d09b6158c3574089a002411202ccb2b000b01640448005006e033a002c305057203f4044845909ca00140618081052a37ca002c4e500b2022418282b9082e03f400a807115823ba400284a317522cd2272c05901120c1415c841701fa00540388ac1000a128c22a8bc71f8a0a5492544a380863ba425182910ef60064012810302a2430c392870f24963c4c5c244a39dd23f145c28db31abe00a482e821f17990c1602c813d00090ae620b807101fa17e456040fd8112016400280eb9db600648ad8fc0819f0a3491380048113016400290b7057203ac02c8005027a01c420b80fd209602249a18015019e2da484f8d8a811303ac0448c5e830717c46c640fd81d60164002813d082e362407e8015242e1faa07ec08901d600149a18c5e81d7016400290b700b2001409e9217057202240028071082e060c0758607019d03ae02c84172686139417f80fd01d5060e15c800500e2116420b81832686267c06742b980b2001409e921700b2001485b808900b2001420b82b92686294215cc08908a203f4638418381122f9207ecbb9166903ae62c8b3b01fa36ba044c059000a04f4038841701d616c4825830501120ae47a08aeb03050ae6044830500b2001409e80eb209616c40388459082e0ae400a84a303050ae620b8059000a03ac18282b91b0a139609e92c501d90ae6044808508b2105c265845681130c142288d8500b2105c0448f41057102261828059000a04f4075904b00e2116420b8089002a2b04251c18d0afa35f421981231079022602c8005027a03ac5598451060a02246c28059027a2acc6c684fd08b5022602187a91c6e1e44044808b22c605441538563020a1dd42f0430580b2001409e80eb209616c40388417060a128c7a086070305128e1828059000a04f4075904b08b2105c251857d2482092421988690afa08844cb44a380b2001409e904b0b6201c420b81831566082a242c5f51bed0c163038059000a04f4075904b082e01c45608ab31e82114430483c514b22e7a075c059000a42dc07541938206061600c90a481d70164002813d242e03ac6c481850bea2e8c2288ab5173506160c28df30f5e357a0c2c4511772379a075c60116d203ac2288bb91b0903b652b851d02de0414063913881733e8c72a405981da02e439a805881db01644da80ec82af04d47e540ed963a02e605c89b500b102e605c80ed02ae01640388417246600540c290e90f5238dc0c986071cda2c620c9c0852786010c0458305021d03b6038841701da055c91980b882af01644da8059082e055c0c980151cda2b5a0c9c19302ae016405c9343026a412c63a419380b202e409a904b02ae45e45c2415780e2105c0ab85f9164d055e2fc805901724d0c55181cd0c0245845b48acd1592282a05fc11904e220ca02cc15700b202fc002845918de4d0c22a8a8882af01646c18607000a01c420b81852686016405f8c6e80b302fc0028459082e055c24284a30afa016400a850b21d21eac3d6870f20ba064c04880c3078711545c34193966a457c591847f18ea0f0c6334059894615f42428157017e00149a1813500b2412459180e908fe17e40c98842894712140ab80bf000a01c420b8185268604d402c8b2318ce04c4237846b107d0166002813520924d0c63a800526862cd402c85e7251612765818c7680b3) (ReplayFast.packedGroup 6 0x3b422a902d18e9054e0a984a30c2e03b4357902d1bc11abe2518617153e1c1a30bc0ed0c2e31dc6f08453161e37a230bc0ed08aa31bc134861713a6319a30bc0590aa60a648d384d78c1231e2251c4a31b12181c6f644a389ae37bc22a84a318e5135e26b86071b16115462f860d882e03b4021860d002a00b430b8d7d025a01cc79184510ace361230bd2c5156a3612306d1871539177e91580ec89af135c2ef8ddd153e361a2efc60702a7362c6c180ed025e054c8cd44d789ae14262848dee89af135c5d045098c0e362a26bc4551761133e44882d11165094614c92e281db03b42288251000a2ff2266c4cd0acd094655a8250899b42fc21bc43708b61ea471b87912186135c3f04437899e13342ef42b9851e235411a860d0c2e43d49b486a70b8909460028ab901d9059e252933881db001460181670bce03b20b3c25102cd095e02c8459082e00d411a92df1e9a473a128c05904a2154c804800513d50946002817a81af00648c4405981ae00145e980d704ae001402c85f9047e14241288c2d08a2308a128c6af0a1210dc12b805920ba1c343a8802b043e035c00282b908a2305c96e8daf038a0942357c25700b249ec82e450984ae016482e870b0a121c3c3d6820108b5142602c825720ba1c2c3c880d7000a0ae493c845508a22eca21bc25700b2014c20b84590afa10dc10f90188573095c02c823f01ae059e0028c0280b3035c0028167057201620b3c25702ce140c22d87a90f22035c00280592412300a02cc50901ae01620b3c0d7000a2cac0b385090d5e035c002883d183a114455a8c168d5f1b6412b8603010a035c0028417180a114457e8bfd0d5e005236cc0d704ae00142f68c028c3b143c92345098c3a0244284461d81ae095c00285ed0c0e2eac22a8bec8a13035c0028bac82cf14240b345df8ff2430a284c5f904ad059e06b80ed800a300206bc25701ae03b401386d922c103b606b82570c0e435c284861d21a603b40b384511ae24b741398dae81db105c06b82570a1217b486b861d23e200548698d751aee4b146a940d7a4ea14242ef80ed01ae11446b840d781da114430e80d70bbe010c2848257082e2c2464e841d02722acc3018d7881db035c2ef861d04ae17b402185091aea2c2412b85ed0a1235dc20b8ca1083a4b1409c80ec8c3b095c28485f91abd177e55a80d68acf1c8c3c987ab2699035e2b385090bbe035c30e883d08a21dda06bc5670a12095c4df8ad30bda1eac00087771e46106c7a4826304e6035c925845518a1035e06b8b64907b17b412b477796ce024462e45678a12095c2b385ed156a181c0b38d4a8acf14242b38c4f0a12095c2f684551a95159e30382568a13095c2b392750a111abe27b84790d5d158e090801489a700e403a8ea708a21c542768e370f2238f486191630fc20a9c0a884d30ac6387c58f87770bc11dce89d90f48e0f2ad44fd450984ae105c28485ed0c061c1c0858121025a00543b9883d1bc22dfc048845118de2ad46ed483d95664f9c6db4773882e1c1c0908015025a017412b86030a12181c6c68d7d1b0614a49b1470784ae180c2f685090c0e00bc20b807323361c5479187910f561c1c3b9841d005e01cc38a8791233615f422c8417085e20f45bf846f01222304243804318dd20f601780731e461eac2be8459082e10bc96e883d1086026443a8b73161202440218c6690eb00bc03987190e5e466c18383b2908726fc2288cbe907b04e441e477389da15f422c8417085e2e1c6f08df70a22024400a8c77080e265473888688e0f362c4df8a9c8a13095c38380430a111c1e12b86070bf2275a1a6c099022e02da182c09514ad095e12b83050ee60014383430590860c1401e834c90871dcc12b800508a62eb2100ce370f22080486147eb8d9a233a3b9c257060a001439ecbb917f90c16002830504ae2f4a182c30504ae001492f873d04ae00143b98c29176a1fac60c9161156a1ea46108e37215e210a3f5c00504ae010c20b8ac10fd64b145fa83171087114461547eb800a2ad4610477384ae00145958305082e095c560873d000a2eb46008f050ee64f5c5f783170e0d1dce0028bad156a2ff239ec30504ae001439e809108aa179c597473d84ae00145d68005156a2ff4345870788a2300a12bd41504ad194e00c90608c3b31640488b628bbf315c0488b608aff009c02184150e2a3c8c3c882f70612194c05e4537804e010c20a8ed9130a1c54791865305ee02f212bc2570a6e49d46ac4537860a095c29b8417002a15fc2ef8d5f0c3a209c6ad461d84ae0c1455a85368bbf15fc0028f328aff095c55d8ab71aba0c14166865d005a0f0a29bcc5308aa358429b8d590b5e2a5c2298d5a8a6f0b3420b801513de00f4002911b1e66357c4138ad31ab5095e29b825704de0c14017857f0c3a01d4791841b14ca38542288e188aff187488d8bda84af0c1412b85df0afd193e1098e37224e0ba22bfc02f04de0f0e20b8e6f0afe005212bc537005e0c1412b8417002a0f0c2ef802f0e0e0244137864e8e0f00bc6378b350a064f5c753828318cd0f0e39e802f059a275c1e1828701223b1475343c3966a2e142f383c28a6f14dc20b841c8a6f1dcc29b802f060a09bc03a8ea70e2a13b471b87910fd61c1c8598dee8fd72bec22c841718e608cc4698433170621fc01e8f250526)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11542238059800a31b202bc2990b85001600280ed1f9e07ca002c0ed03e63d9407681f3004e0164002841702a602f47b98ed900ae0294131845b032e00540e58d89040237b4374823707f60ba4153898a840307cc0a980bd014a03b476c8057004e3dcc22d803d082a17b46f984511bce159c21b82010f3a1c2c12a874283970b5c1678e490e4238f205ec0ed004e00f402c81cd082a1c5438c8f231c6e1e4417b870f1c7a19541848ed305a6161c05e40a58396054c07681f3004e016400284171ee63b64085826300ae116c0cb80151566401c052820f049e042c2e18f27256e1a3c57d83ed12e1093e076860327c1029602c80a51fa6361a052c1cb0c0e180c4ea405781da3b647b98027007a10543d487ad1c6e1c3c71e8057049e029437c415381da07cc01390f703e603b40028f731db20f0c20d86e904c6054c22d84ed0396042c0f980ed00b2001420b8885098e1a6424e9057002a1334276802708a61dd20a9c2630f5a1c3c0f9803d01da009c02b80cd1da6084c08581cb00b2001420b888502a6005425784cd825a319a257d33502d6006401081b7080240c224ec4550b863c9c546868f07d9054e0f9803d02a603b40938a3688370f0c0f980ed1ee6072c002820f18ea106c38787ad08b613b457f86ed095d106e0f9803d01da01640028ed304264da4257420f83e603b47b9810b03961a8c107870f0f5a4af422d43c383e603b47b983c30bbe169a1e1c1f301da3dcc08580270396083c38787ad08b613b48038e931b11083e88781f382a603b410781f3170a106c0a981f3170a083c20a8451099a2e020f9c1f30396054c02c828f205e4adc5c48603170507ce0a98b69041e03b41e18b73093a07cc1078153039603b420b82a91c7a1c8c79180770216049c00a860915662e221e1c15316d2083c0e580ed00b20f0c24ec3bb17090f0e14c924a841f054c1078b850786179c5c343c382a62b3a107c15300b22b3c5c3820f256e3e4a107c153156107ce13480ec839703b402c81cd0786083c0f981cb1bbe180424e41cb80b2072c14782cd03e60f0c1078ae915ca03b40e684d31bba15fc32e82372112154c7b98273021636b41cf87ee89a7083c0f981cb01da435c1398dad0c0625146f1449d84ee435c29b441b8c822e1a1e1c1f318de0f0c3c28dde878707cc63781cb00b24adc22a8ddd0bda37820f9c0ed041e04bc0f9420f82a616945bf41cb82a603b40e5820f1b0636b45bf827f2235083e076812f03e6072c0a980ed16d22dfc5b9827f1399072e07681cb163a04bc07681cb229a054c57b41cb839601643068ddf1b060a643038ddd0aa6469c3048de28397072c0f9d14d01d9072e0a9805916d22e1414c86070c122e0c2a991a71711054e10781f301da054c0e58053005a09dc1e14391805a39ba107c20f039603b40a9809118ce00b414485e708361272119c2351d99083e1c88417002a03b40a9802d04ee39ba0f9c0ed02a6116410781f3072204b49a441f383e6083e10781cb059a021c076815300b208d401a8459082e08cc00a92df07224d2414480770e2a38dc71e85f9054e2bec7a682ee8723072c02c8257846a4da2119c0ed02a609dc382420f82a6072c2fc82328397054c22c820f03962ad46c28451275d083e0a984590396060c62f41f381da105c2b141cb8c02054a0c1c455275d054e076818303960164166815300a600144eb84d3005a01cc85987148397060c1c881528307054c1078183082e01642e581cb012208d401a80ed08b207cc090805d002a4b7c00e8a5708ad07ce2e585ed03e5060e107815300b218542a982571ff2060a30ac153060b17b4594420f882e01640a985cb060a072c10780ed025e135e2f68ddc860b083c0a985cb01da04bc537420f82a6172c02980ed00b2105c2f68305039600b40398715216649d45ed41f3882e01640e5809101da08cc01680730e2a38dc35e8e3c83970a3c0488235006a154c539908903e6083c2aa87e703960ba42bd82cb0b420c6c1c493cd0cd90c160a980ed005a01cc38a8a4f1c6e054c20a825725b242bc5a042578bea054e18280ed02a600e412b8059000a134e11a84af025a4da46d9430582a6024401c825709a6324402180ed082e00b403987150e323c8c3c8872f0f56458470d8ab523162c248cd91011c3a00541828ce289a701640a9803904ae024411a80ed082e135c00a86150c2e36cc01680731e461eac8d9827309a5185e9b480588c2b03b48cd84f708a2323a2d2d27501d9095e02c92b70b4a185414780ed082e2c1c12b85628c2b185402c828f24964adc0768459082e0c842b14615882e016407682b90ac5169602c828f01da105c2d292b7160e095c20e45a581da016430a92b7051e40bc92586170086116420b8321002a16944568aa486430a3c11a803511aa4b7c190903c8b4b010c8c386030b49185e04882330c0631e230ac61700b20ae40768043082e005430a88ad13f5185620b86150029185e20b8059057200540488c6f0c2b03b4285919a8c1b04bc07644e9825e4e1226bd41501d9054e0a98df308aa31d455a921a894701747f9415382a6128c26b84e90c1a362a274c4d7008613a407644d789ae2abc6c544d780b203b42a9861709ae31dc6da84531ff237a430a8df689af154c7fc845509ad185e2a9825082a7054c6f98ddf1b12) (ReplayFast.packedGroup 6 0x12745c640a5800a36ac021800300b211448af91131f8a05c439187250e721c3c0528f1b25b502966498b57078e34a2001c00517f20164001820f25ba4adc052420f800a093c22880050006083c2d38d10841f00146d58059051e105c10780a5085e40bc8048f2726ca155c3478615027247741f684830c3611cc255420fa56e0162067c043000a32ec5be84a11ba1000e0028bf9000a000c06787151c6e093c2288043000a0c62067cfcd1aad000e00180cf000a11546368d57008604dc20a802f04de071403a87151c6e1be4861809501db054408140cf80b2000c96e8005019e03b412741959a22355c5be90c91ba103b600280ed1aae00bc23287151c6e11440b8d0c3011200140b88d2881db00146938d6b0ac6333a067c003000a11546368451000a016496e80a527ae11546e780430a6e3f3438a8e370612430a001c0ed04aa000c22880051b5606549ee80ce832b04cc6e740cf800a02e438a8f231c6e38f415380431ba2373c24f84ef08f2033a001c00301d903fe28092f0800709540029383000a36ac00182831aad000e021800308a2001403b87151c6e0c62001c003000a36ac9ee860d08aa0014636804302722acc71b8791218638f40a882a726a226ec0ca4003800603fa0fece3500dd02e603c802f1aad000e2288455000a36ac0fe80051b56105402180b9008600146d5841502364f74001908b1ad9000e2a387ed00063faa0fecbaf27ba2ebc64284a7095d02e65eb8c11094e094a02cc0b91cda114402c8005182201640028be308aa0f145d740b9817207f207dc4ef0112263205cc059000a03ec107845108aa318c62a80b908aa2ebc09e8451190a315463184170afe00cc624897f1b560c1c1f2812304f2257c328848323d109e618a864d0d3e1322107c0fb000a083c22a8c62841f03ec002820f08aa315205cc0051672321401e80b8841f0014107805901f609e42288455082a2ce461e8c85007a00ac253818d0dfa36aa13cc00508aa2eba107c0fb00b200140768f41006611445478dab08aa312461e8c8509f61f0a07dc059000a010c07d8be308a23664107827917722db213ccd991e8200cc67d897f02c241ac6d58727024608c63a58edc841f001407d805917c611446cc8043194e401439187250e721e54107927916d9083e7a0803319f62a3c3ea8daa81f7016400280fb08a2083c1e28278841f11440028dd1000a08c421b803312fe36ac199820f19dd0cce019922704c604f4199443f8c424b440509068886f00148608bca84630014919813915662f5c60a847909f20714132878f074a0aa43918727087e1d843e484dd04b205441ac935081f703ec2288005046209e65c792711ad908c62b380ff800a32ea07dc059000a03b47a08033151e36ac07d808921861c9c3e4826704620e94154843f01fe431c64940fb800a01640768033151e36ac2288f411ada3344694827901f605c2199c0310086105419990c30e46071415486fb212a38ba199c043082a0544081809513a108c62c18c98811305844614059800a0ccc0fe84370bbe022402c8a5b02722acc11880051ba618146ec4231839a15a42a985bf04620944251c69f0d1e4ecc830405988aa016425184368c2b00146e885671975022621b84550111183638a8f028acf010c2b34089800a355c0448c6c8bbf10dc002845508a2177c62483c51a51177e228845500b2169e00290c11ba116269b1805c866700141998b7c895f0d6c49c4333800a2ee425742318cb60ccc1968657158608c442a43199a2241ac6e841fd800a373c0028d8104aa40b4052800504aa07f46cb8c0f238235ac18c927117190c6600280330632333c04c84511c0e151c085811724fe36aa18cc033000a48cc228897f1a4e381c6d5820f824613ec18c41fd84aa00140fe80ed1b0202948e084510b1200c40218005082a1acc937872516fa0864497805483fb0954052800501da4704019820f0b4e2fac6d58cbb1b0207f46ab45a7800a083c0218cbb24c63442107c033000a48cc228897f1b5604c46c08d11041e37422d2d16d016d16260028b5f177235b22bfc45524662eba2b3d23d2009158e0179064814b02940028dce8a6f2d7c64c8d6d0943009c08e446588ca4474649449d8062010c0028415094a026437e8bdd1b561c8c89385d8878740a47b84309a2fa32ea0b8c043000a41ac4b48cd0814b00146e9849d06120f0c052800502e212846d5813316fa3cec2c390848943001414983fb16fa04bc8a290850c9e1c520b8c00502e112760028dd306120f0c0528005093a0ae401691470e461e4c71e82a70bb236ac9ee80750e3a1d5c6ab8307038a128224ec043000a344445684ae86130f0c0528005082e12742198dd3000a0c246d58bf9052a39b475c8d5689a72df468891df1ba10c260768309099b05048244309800a0c245be8d111aae00c410f8dbf095f11446e84309808600145fc803706111276002915f17f10f0e1e18437800a360220dc65f110d0f0e0028dcf000a374c05283c3205a03b21e1c0a5008600147368d5708a2374474a90c11ee232ec688879b24661c4c3b28b7c86132fac688897f24c632ea17bc12922d10956002824f88aa31b2107c4f506310806926903083e710bc43f41cb8b1e23a20cbc1f5041226e20a9c86d0b1221c2076c00517f102f61338d80814b)) (q (ReplayFast.packedGroup 6 0x1b4e01f86c78aa616fa35ec4f71b091ace45b86df11bd02260448c711a2a055465f4089811231140ac8c388cb7196c6c646af81b601348ea8e348d07166c6f2466d8cda1b6c36f88ea8cdb22ec36988bc8cbb39f423b81f08cb7220c16788968c371b8436e88ba89e7373c2798dd086230c4402e8bc489c7186c271449d8c72127232ac8ef08b9193e45b86d111c518e636e86cf11d9163e46f858f10d5186e16b82cf10c5127624e88e08c2f273c4e1836f1395087637b821d0de1185600c930c8ab3156436f86d111d918367878daa8b4b169443e9375111115266d58d7d0c1236da22ec45d1bb113a632893f287070e0c2a443f187e2231a0bfc4e902fd177e6c1813317bd13a62748131183116ee6d586091af9169e168883086cf21cc1b388708b4b36341338db68b27233446586c7119d160e39a8ffb0de10e0e1c1837713810e0e44c8383114915d62ba8a01141d15d62ba838706f628122bac9f106ea27d22acc8bb0d9a22fa0a9c1530b1e162c473407b8ab201ec1ba83871131145621c8a3886ff1adc29186f486e30dc44e3837f13ee0ddc503445d980a37ac5878de286e30f841b889c6871f10e4199c87f113a0e3c1bb88cd0f16229a01fc03f06650ef673b83bc878b045c65341f3933626841c1899c807f145401f844d00062dec22e83c5089a000c22a81f31afe49c463541f3831a115422891131f8a0a5400a902f03e615d42c1808921e1160e83d8c3a8aff099c2c14537822e20e222ec45d0a2b000c29b445d88a200fc00184dd000611346e1844d078a117452180030a2a35fc3048dcc8a2b133422a80151b8a31ac0b090ec88bb113428a845108aa1134001857f0b4a000c635859308ba35fa2d2cd9124e231f22c9cc7f24e2364a2bfc3c5052a170c2e28643000611346d4831504da0c1c43c457598fe43cc6654567886221ba053c03b005607141378ed90e3a1c5438c87dd0eae1be438782a7218a09bc0e2802b03a2029c99f4333889a0cca2b1c12d1ff9152643c887b06de21f229bc44d1aa91456001803f16f503fe0b0812701fd13762268b7a895f03548c944ab8076404a251c0d5234112868f58f5e893b1b4c46f445d8b263f221f4c67b197500fe22a844d007d0d060b08d5a81f70a0c753403f8666000c635845d002a00fc8af800301f63504154918b0f5238dc046816108a235a207dc45d007e00cc8af800306820a7452184d3071a14d46bf84510302370c6e2826501f50d0622e8015007e457c001845107d236a46e282a902c20234393874b06810fa601f915f09390d065888d7e83e7145427f8e02807f000c6aa800308ba00fc0f98c6b000614dc00a8bf7005e01d438a8e371afe0aa4046845102c237120f9d2dd095600546e18bf7005e142c753403f88ba00fc14f84a3002a40bc228840f149900fe001845d03e631ac1668003094200542be80531b52128c01f81230a222fdc6e6802f00e60fa41a0871a807f3fe42a08451007e049c5fb403f97ee2b6456a8dc5038a1444017807302c238b438a871b20c638dc3a5803f011a0cf497944a3802a000c6e1892b17ed07ce0f98333800637020f9c333000612bc0f9845d002a0ccc00184a309ba33340aa82a914c6023226ec45d066607cc30384a3802a000c6528451146a364a0f9c45d03e60ccc00184a30006134c26e853784de09945f044dd89a6005400184dd181200bc73744dd8c0e1272269c03312fd12760018d7e83e70ccc22e800309a607cc6b28c7b1b56363c6fe8d1f07ca086c0e282a905ba1db43b587511c6e3fa42a441f38666000c2578003066607cc22e8015093a36546dd8ccd07ca04441548a90893b11443038d7d1b26127465244d389a635041338d4e89a709b41328d7c83e7000c19981f3094735743038d4083e707cc22e84a2895f31843038c808947000c2178451094604f413c8dc7002a000c25781231b5112be4b083070c71128e21780150a5e483446241f38666000c14f84a103e5127608887ed22a90cce24e915f08ba000c2518dc122be000c19984ab84de2fda199d2dd22be000c5fb802f066512862508bd504e6353a24ec00322be117425184a10939128e5ea8d65282a33b2250c26f280912768af845d000612745ea8d65072233b224ec003085e1f6c8c78da8886f31ac21b8d7e88bb113422e44659afa360c1298ca288bb0f14774810b00662fac7a09233000611746b28dab199237e41838099006211ac2d2445d878a00cc5f58f412466000c6d48dc304a632e221bcda91972160c6e241e78c0e079a20bc59b1ab50f1622683c487db0a7c2e04171860e04b40b843c5800637040018bf71aaa09bc01780751e461eac00189bf08a23712199c0751e461eac8b08dc286331e342f042538132094a00fc235006a007c9d1430985821ae41fa930e82d305a4127409f860e27e2011cf45013e008a12ac1c504da0c1c01885ba84a72a9c22e424f82723f02107ce6114d5065683085be81cf094407341718aea02da073c139094616fa052c031038a0d6c13686fd01321a0a02ccdcf1aae039c65d4003800639b422a800518da000c02c845122be001402180a525ba13340b840a580060164228915f000a02940ca417189a6373a052c0a5000a36ac001805908a2457c824813502e2083c6ab849d1975083e70383c7199d05c60028b5f168a) (ReplayFast.packedGroup 6 0x83636584368413000c226801f007e154c0ec91c100a2072458d86cb0de2081633f820483b3007c01f85530046072402881d90b2a082437185be8413007c3318003089a00fc2a98b1b047a44242b485b1080a178431b862b041a0cac104420d85860cbc104c483071211bc06b8466840b37046e18bf71b523714376820f00ed076600f803f0aa6072458d8023047a00d400d81d8840306c403641c9800611340288dcd1b8218246bf4051804600fc14791ce8047114401f801f000611342a9802300a23fe46e68559007e007c2268553086217742cf40518392000c2268da900a2082401f844d0402077c2b34201807e3f4c00f41d7865a0b0c44040518402081401181c9007e007c001844d0ad2154c2d88405041208ac3c587f106d20cac19685830b86028402881d68413008c01f801f0aa611349e84205800611340118dcd0c3614b435942018006113401f801f039236a40118553235e19b46e686f10fe201ec0ef93d083e746b43154023807e007c2a98023047616fc8218200804700fc001844d003e008c0e486570ad2154c2d884050862168c2b681f50c7608047fc868f2086406c315831f0636035c24191350f160b0c23384bd03e6159c6db4201807e007c2b485b100061134202865703ea18ec0e4897704021a343158da9040a0e242b342058f160da419580a1047108067058dcd0a5a193a0fac6d3003d07ce32786590df20f9c16a81ef85a6223a0f6c38901ae05340838109034e4a7c0f2c6e10d9e22fa0a6c20d029a4fc20e4c03f003e154c02b4197a036393c11d81f080d306dc96081bc804700fc883801f8006113403485b1080a07b434c801f015a1bac217802307e223146fe85031bfd008e001844d085e01a42d8840503da007c056868d0d3600fc2de806306320ea40e485b1080a2b6c011401f800611340cb81ef003e16c4001844d080a07b403486931365007e001844d032e007c6e3842f134d007e22a801e83b30e240fa401f807e065c0ec80350b62000c226840503da01a4371801f0d260d2433781f5063a0c6c1048b2083b3000c2268197003e07620cbc03f1cda11340cb8205007e079403485b1000610140f685bd0d1a1a6c56d8da90ac20ea401186b90bc20f4c1c14197889a10bc001844d0b6210140f68069007e1a6c6e380630b7a065c001844d0b6210140f68069003e1a6c6e385bd03e60ca43c686cb1336161c4ec41f38b7a0e243c58584803f00fc14785c300d207cc2d88003089a10140f686e5015a00fc147869b00c60b8c1258adb00d216c4001844d080a07b437282e3007e018c201828f003e1784104820083e700fc14785c3007e16c4001844d080a07b414780690d360ae411a82e905820af43c58da91b8e10bc3c689ab071207ca15cc069089a162c102853b007e079421985b1000610140f6828f0d360cca034c45508a216c4001844d080a07b41bb8069015a07be21783f11b8d01a62d88003089a10140f680690d1e0ddc17a86a3063207bc19b837a83df16c4001844d080a07b4034868f06ee0bd401f80630b7a1a8c05682e304960c840f7424b886607266e3819793560c740e4406988a216c4001844d080a07b41bb803f00d2065c2e182991e1a0b941e886110bc1065e034803f000611342d8840503da0ddc15c824b006a02b42e18299066e371c4dc81970aee187c73f4069800600fc22685b1080a07b41bb82b904960c6456d80690696008c348840a80d316c4001844d080a07b41bb831905722b6c2de803f00d2092e05685b1080a10cc46583a9118e19cc5ec834b04961dfc71488c90b02181a1d4c4331b8e0fdc1028114857300fc14786170572170c0f7c03f046a00d414783770b62000c226840503da0c6489a83a903de08242f08adb003d185e01f828f0b860ddc2d88003089a10140f68319226a185c171c20505c6178230bc44d0b62000c20281ed06ee02b438241c9839240c2308ce8b0c22187c35346079bfa38143048d9486ef0ddc01f90090dbd162e882803e8b0b1b2c30b8da886ef000c22683770c0d008e01191cc86f71e3459043778b62000c226840503da00fc2de8377046a0ba415e842f046a0dea1bbc377089a16c4001840503da39ec6e38433089a08141fbc8cb0b0a23221bbc003089a10cc2d8840503da16f41fb41f38c2e07cc2c38a0906ee27f2202c03916190fde17482bd06f7399c4d58dc683db07b42df4347871201ea18cc32907a20f3418c41ed807e11342e2828f05320d1c0f581e3000636a42c581ed085e01b4466889d1dce0dec1e588a683db1b6401f85c5068e078c2c5844d085e113400183f703da2c4a1fbc40507ee00fc01a844d1e8a4b7a2c5c003089a171401f82991b5207ac0e685b100f61fc421782f2868f00fc2e2828f068e3c842df4347807e11342e2828f000610cc339886883b310cc0ec4239890610920ecc8c7116621a42c582db1b2901a62178068804700d411c81d900464c6a034c03500d20d1c7a246079afe37043038dc68e0b10cc08a8dc68df3363c27e8d928ddb2fdc0998dc28d971b2c6be826917e11b6636c86df889a000c6e68dc70c0a35fa114c035065e0c7411491d5009a3e6236ec42f0b251b2e133827317c119ce5bd8dc7044235fa179c8cd113a233c45986730d960bca36ccf27007d007e01f828f089a007a199c3331b51))) (q (q (ReplayFast.packedGroup 6 0x1c2473080fc809b0144166804f0d8a4f5c0264063838a16bc15a826d1f39015e4a6923b22b9014602b86c5059a013c00f800300a1015e36282cd009e007c001805707f6018a02bc6c5059a013c00f800300ae018e2f88de91b6a37845c38c031ac21a14099802b0c95015e14980030d8a0b34027801f0be237a46f08c77170e300c6b0802b00760474662813723a6029c137880d0da2203a028cbf916fa355c63690031bad0136026805107f6000c74381de80a30fec149804d0006079a026c003003e0134001829307f6170496386bb1cce23ba00fce6d003e018c0e5401f803e00d40018051047a482c22b405180c6000c026c05703c5007e0318003034a013402886a300c6000c74380692352497400f84bf035a07d49a8807b0b7618242f9824a80f735f41e285f100ba2fb2034c0a900f601340318003058a3a1c2ac806901ae08ec72740698006013474380630ab2195c2a980510d46075c17c80e703ca193c25f8e4f1d5e01a2054c07b0aa6013402886a300c6000c74381690fce46a40f8823b08160f3c9a88197003e12fc44281f480f70134031800300f636342588dd880f7000c74380cf015a10e410e4051809a045414c80510aa6018c00181a51d0e01ec00f8559036607d430686090bbe35f203dc2c51d0e18ec353867924ba195c0a680a902da07e406b807a822b01440318003058a04540264169832e156208ac55300063a1c2968e0b032e007c32d40cfa6ca1562028c0630006013402882990b7a0b1474381a503de156431d8e7b0d4e035c33c807b83da35f2028c06300060134743807b019e02b4028819480f7374c03d8dd8819f065474382050ab1018e026800300c629cc06787e7051e154c35182370aaa083a067c04d00c60a3c11b8a7300061f9c17493db2592000c026828f00c6154c53987e7022a08dc80b91090aaa228c34883af073e033c6e681970b4225ac2b58421084a18aa067c005019e30520a9c02716f90456031828f0aa6000c0268e87032e077a067cc6d019e373a031c28f0b86013403181eb022a1a8c147800302d202b40a98df1087208342ce83f6841b10041478a39082640c20b4c04d03d605a435181151b6e0a3c00181e71be208341a28382841b0a3c8e7800305d210e41064115851e170c026822b015a0fcc0f586a3051e000c0318153047236ac08a830f071d04566e984390229092e609811b19a5054e1f9823502a64f64175423980060762115c04d051e000c74381e70ab1083e17493db257105a6351868f06d205a43c5415387e610040a941eb83d611720f7c52d015a007a0f5c04d03d6000c0f741f5908a1b3442441ef815a3a1c02841eb809a000c743828f03be079e73d93df1779078e6e985eb1bad077e296886483b3180c1b9404d8d8e01320ebcd8102ff00146bf40d785aa22a40f7404d82fe01340eb863f0006076406b932b0db907660bf8f2700064cac02687690b8a077c0ec81a483bf012c01a81df00ca06bc0da84c683bf078c2df41d98872164a0ebc4c1036613220bfc17f1e4e072e00181a483930adc76c41a59bb206562428d8c82ff06543364169865a05a20a9c235007d035e6ec80051b990146296801e809b0134028407b8bd618146ce40578c12079c2f88da680a3000c22b404d9cda014402b807b0096171414792cf1c1614b4205854906560f2c02681df113d013601a8065009a227a03dc00300a2015c3b485c5051e39ac06b807b02a5035e99581a501ae05fc249407b8b8a0a3c02b80511cd60cdc00182c50ed24cac7f2807b087228e444888c90baa388203dc36701ae124c0e5817e80af16fc001805700f60654029828f058a062c0f18e0b0a5a1b5c44b88b710d6163c24a41959cce16fa03dc057051e01ec23b866d1be2079c6ec407b80ae0a3c001807b032a19b40a981a59b1a12447084195839a000c2d881950d821aec18d860f0cd5065673e819480f7015c147800300a207342d881eb0a9201ec1eb819588720bca02bc0570b82155c0288549032a0d4c1a2866d0b4906562e08557032a19a4336419580ae000c6c682c509c5015e2e0855700a2000c02b8353068a11744778fe706e2196429686d680af473c2e085570a9e000c17492550eba015c18d866b11de14546f840578006170417492550aae015c32a40d78366127202bd36d0cd5014614c85c4807f1abc7cc400388aa000a011c12d1b51007e31c88e30d9a237a001c4510392007c01f91c10aa6008c0fa8057089a000c36591a901ae16c420280510d2615a4346862b086e028408481d70329035e0fa80232352072400f803f2382154c02b844d00061b2c20781d9047a10dc3f380d7021206940ca41d9804607d41078003003e11346e681d91c8e17842cb8599043b1fac465420f87a244d20ecc44d003e00fc0ec843112d503ae09a80ea841b15f44db420986da25ca102ce670cb907ce168833c820300d408041d9804649740fa41d7834a3c420e4c023007e007c84487e714e5014619881d6804700fc00f85532382000c2268023256e3fe412886cb1b8235fc6e68c6b17ee0aa477591b280471144001844d007e007c8e080510aa6072458d86cb040a00fc00f80230aa6072458d82090fe21ad435c823d03b216842b68051221215a48e085b100061134202821d1c6a083435480a9066a11bc1ab830b03e5) (ReplayFast.packedGroup 6 0x180468881e70e46061c39c83e8832b32e408b8da8831317a46e541158c0203f407f814300c2376490b8fb7022a0a8207fc60101fd05ae0a285290d3a0ffc0de93770de60f740c440ff80c203f40678dd916fa2fe41408ed90e361d2c07f8d1102d6390465d416b80c2033c07e8dd901fe2fe40b5813f1a222df4090905e82d734445be8bf9050236ac1f28127054620cc43e8f01235503fe5be8bf905023b6438a816b197616b484880ff1b8105ae29481ef027205ac9749335032a2fe41408dab025a0a8c3f8893f12a213544aa4195832a06ec1aa89ae849731ac6d48247197107e600a8da9022232e2030c60100c107c603b871b0e960ae2030c1f901fa033c125806103e2370413ec44d275d07c6688816121861c9c3a581f124520b046d540619a2205846ab827d00c2113483c8dd680c3355c0308dc08583344415cc4fb2659092e07e8f4103e1091e8cf87151dc508ee1188726830f429401b81868473034c40e4187a14a04f400c8081020e040c3e78187065e091c150839924c2035a0c3c1870f024bbc1ec80d681fb03f4115cdd5043b00146e4844d1541083e0008e58841b113c6e140fd8c0203f20f6c44f089a31da07ec0fd08aa4e9a07ec0fd16fa373c067816918d9059e0c0884a81fb07b40678dcf01fa059c106818318d908366e78d11093e08320fccc6d08aa254a0b3d1d91b561a1c24f93af089a370420a84ef08d607e207ecd5704fa03f468881671b8211342278dd7216231b20b3cdcf093e10540308c6d117211546eb40fd81fa03fe22693a681fb355c13e8dcf093e370420a84ef01fe03f463640ffa68632ec07f87b702ce36ac0a08ee8841b05847b68bce84131bdc1e886ee83f316b488541f5800a2fda0f6c60103d907c61dd8bf883df2fe41dd8c6c83db033c5fc81eb8b36373a0f3cb7d18da4a2468841e584fe3d6a0f1c4152621077e1538eea839749e43cd87131e3d06ce294814507fe065416f9180835b4cb40168ffd0e9106961108ef71431065e09991d108810656294869d130d024e049885e82db127c2778687096505a601d88b082a7048c47a414d893e0bda08ac529028a0ffc34e937703821bdc1aa80e481ff16b493e40fd8b5a07141548f9c81cf37942a28d5a819f36146f386011ba1032e0028dc4814f059c24384b880b302dc84784b880a301446e88003014e014602c80510006053202cc0cf01ce140402880031bae1ac402c8295210644ac65d405980a2039c362804d0a02033c0018dd70d6201646d581e301962fe40938c6d01fe1d2479192b70346355a02cd08300b232ea067c0e700a204546d5804d0d8a14c428080031bae053435880fd052a033c4da826d1aad04560288003022a05366c0811d8be6375a08ac293009a1b1429880e70a0201440018dd71b9e1ac407e82fd024a420c4c0813b197503f60018dcf0d8a14c45fc8129093e375c35885010d8a16bc07e809116fa054c88f8fd70e2a1b6c37f88192656204a07ecc6d02c20ad41e040e780a2013468840cf85fa279a028c609019e014402680030be2300c68d8d8b22be0a545c3907b22563312067c04d0d8a14c402880030be213f43628c031bc2346c6c5915f052a127c5c3808105fa042c327877107c20344794406b800a113c6bf4069889e0052028c5f100a2000c00290a880b314cc9b140518be2180c028804d0006346c63b8d8b1bde4b746da80ff024e1d2479181a3256e3582028c5f1009a01440018d1b1b1637840488ea3170d014602686030006346c63b8d8b1bc237bc00281610252372c7e38b8704863cf4000802520e60334035404d809a37440268003014d013602885f300d23604034805925ba01347dd809100a22df465d84a7089e03bc6e0405980d23604034805100b20132054d2d7094e333a02cc0590bd6374a02cc09116fa4adc6ab802b1b9e127c2278dc1082a00f40548dab227e2fe49a1805881530bfc2ec8bf9054e4a9a034c5f100a3000c6eb86090006375c026800309fa02a40348051039a362c6da8091222608245c38c0300563a9a034c00300a207346f08d8b1b6a01a4601934320923314085835b1efa454477240a98006014417f86c51b16300c14983fb0bb24954137887d0da2222a028c0031b16358495b86031bdd013605485f3009a01446c040a980a2015e0018dd680a3013400185f10c12362a026c003009a444c824915f026a01442798dd118da375c5be80571975014602690a3004a1b140019049026a457c2669113059a013c00f8051015231c46d78de9015a2e02054c5f1170e31dc6f08db5198a00ec24f826d087a1bf2026c04d17f2013400180a8815b00ec18b404d8006013496e80cf1b561b14166804f003e355c6e88c6d1bae0a0c35880e701fa13e40568115085637047b8902b0f2504561218d571b5601bc9078307025a280c100896681fb1b14166804f003e033c63680031aae375c8018b7c81cf000c0f140cf8006013496e86c5059a013c00f80cf0006013496e86c5059a013c00f84fd00a217c401780fb1b69033e6388daf1bd2356c03dc28327d61c22028c5f11ac1013603d8bf900f6374403d86c5059a013c00f8dcf1aae01340288daa80f7000c03d80a8815b4cac92a8f8e815317c4601407b8d8a0b34027801f0006013403d80a78be237a203dc5f100d337846b08db500a3)) (q (ReplayFast.packedGroup 6 0xdce34c908886e32eb450e8c0286d300a48e5436782de4d421abc4f70945061e888818686a717b46ae4345880e14a437986f71fce1e1c2ba41bb856a38620c3c05d1ee5016e04c8117060e016a056c0ad16d202b40c38345037629fc67b4345815a49d45ef4187815a061a19ece6902050cd622c85fd02290cce2fe8040864738dc19143318012022a191c16106460cca196c31916c90c8e2e8808c85fb0c1c130c4d90ec5089618f8dba839f1054052419789e24a2c40a832c81f30a240cb40cf896a423c83640bf824a291427040ad88b20df417e81cf015a033c07c9343168602fc5c289b5099a2d7419a838a817f4d0c05f40f985fa11641be81cf015a033c59a85af056a03e45a18225170a39b42668b5d066a2dca112c4a5063e2dcc14891d902822d740e2827102320c8a07cc1352092179c5c240cf81f2116406180ce81f32d4c59a85af044a12940aa811308c21c8c39c90d5002203e2112cb53166a179c5c28295056a16bc2858b43024a08945b983311702127c0b092a920fe45943dc87610e8e004c943819f06ea0982198c5e7170a0a540028b7b14aa12a42f885ed17122e0c2a5846f08f508965a1813b0f063b0c5ae81c5056a16bc081810702a20d645498460815b073c17e8225015a0ca42f389b506610cd625285af0a8609b4381843d0ef10cc62d7853f2686330c64b8cb1052a00ac0e2826d060e114c65f849f06621e9c7ce8759054e43140e84331882a113c65c4329852205040404323900a3e72056c33d02ae04d482483490bce31d46d980ad1abd0ac60b79157020508961948a7f00d1078663a904b18a5073e17e845906460cc45c38003170a0cd40e780bf968602fc18f8b72817f0a448ec8141017e2d720e7c45905fa0c8c1988b87066a062c0018b85166a055c5ae834916e61a1c0f081cf08a22e040fdc68704e207140188307026229ac3df87570e061e240e89313072a17f40fd82b1044907860ab81e116b90cd659a8b5308b2000c5c285ad21d21ea45e88333893e41fa198c32306661164191800306620bf41a2832322f2114419a85ad18e2127c27881350692319c34384a908de11ac098880922150d2609a915886170c2c68d434586460ca219ed179066b14fc61c4333a2f231da198d17918e90cbe0028d54865b45943d54329a2f229fc622429782320a5a191c00525850c861388a52863f09d45294319805e3dec7b04317a006024a187c5f91a2d0c2e8e28c7683ab1c5471b81d485ef0ebc17b42fd800a49d45958bf7089e45e45d642f9966a19045c242f7851642242a98237073d07567b180938bda31ca022c04503aa024c03242f58d8a0452179c165013245743e69080815302a463542e587be0c8c26142e38006300a16fc4f71bd10b560368f75256508360028dc2823b001410640a9841e372a02bc11d0152015c225804c823b04740bf8d81023b015c30480a900ae000c08e42c39362406c23b8e670eb5094e0028dc8815302a41298d88815302a4304805684a702a42fe805681fb00142fc8dc6815336046ea85ff00af094c02b844b015203f400182c285a300146e540fd81fa094e0548057089605fa07ec0a9043a1804054cd810152094c0198beb2466000c7a08dcf1b5603f46eb42539bb2015c29180a91e82094c0a083ff05aa373c7a0846f08d620fc08c8cba84a7015c0548f411b9e114c919876708d636ac6ea8c6d19761a1c25284b904a61efa054cd8117f2015c054845318da000c1078dd6815302a46c040a78d0e105425290d50dfe1e4c3db80a681532fe402b82d105be384c22980a883cb396c0f2872285bf0b444a942d582de04dc0de42d38a4605bc52b8139256a031c0de86e509d50b46228805684a71c0c37387f28153083c6444057822a000c02b92331dd23d040a080a904a62b9c232425388ca17d46da8253198902a608a80571dd205040858f411cda48cc0018dab05a236746cc8d43194e25d4054847c85a3045400180571dd205046d58f412466375c6e780fd997603c604c90d8817300bc933405780ae2f7c02b8115000629e45fc8057822a000c02b80fd089e0b446c686bd1b0a362c6bf80f1082a11e41698d830a521a6495a8ca301722492169c415093e45943c987c50832174c26d42d1822a000c02b80fd089e0b0e00282c18bea372a07ec11501fa0b046c685290d324ad46c28f87158e328a160c057022a000c07e85f51bee14a434c8ab3256a0514151827f1b690ae600f8d6281fb0ae407e8d848573045400182b918e2083c6f442b980ae045400185f50b3637820f5cc53041e358202bc0571b0102e613185c480af045402b81eb1bb22acc29486990216051409c8cbb057202646d5827f005a355c18384c108d202dc356871b01710ae62a98ff880af045402b85ef1ba5083e15685af04d213443e98723041d07ae0f58dd0854731dc6f48661198908ae097812d1b59082604c811722e107be104837883af1e6c394917e82b711e4679411580c204540eb404189ea127c8db80410f6e16a483f404182c2127c8db812b0f6e1f0471b87a120fe1d34835815b011a137c2d5819f0082107c1e483e283cf2da462f8abf08b506ee9a1853f1945061e8bc8c5e8307505467b4115889a252a07fc00517c103f62cd8d8280c3018411540cf889e2dea030c0cf01fa018407f81150306) (q (ReplayFast.packedGroup 6 0xeda1abc51d1da90c961218f47080e4e84291937906fe0af4333936a85a70cc447242a5854a0b4a18bc3fb064a0dfc18b86970ab50d160aa9354865f003c472431785a60fec19285230761095612a8755150102fe235830701a602fa169c4070d6e148c3b9405f80be05541ad89bd0e910b0634c85290981031e1698a5702de0d9c1eb80c709d509ae04c81170765097e1128db684b302c40668f90844b1f8c9468a3c844317d46bf42178e5a38dc54c8e5880c30c646ae401780c2180400b41eb9bfe08946664061800a01846e48061002e001422c8003058101860308b8508b2000c00b85f5170d074e110825e83834ddc0de87f50381018600b81d303d639b403081d303d639b418b921283d7005c166844f03d630041358c7505524e420f5c459002e113c00185f5059a043c63b8c030076404404541d3802e113c0f5894703a6005c22c800314f5074e00b8317043200ac16684590006043c63b803b011609940e282170e461d443b081d303a209642a0836f0b860a746da43178bea005a0f5c45903d6000c6008d5f095631d20f5c31703d62f4a18bc5f518ee12ac601425f8052189a0c9c13d0325018616684590c12018210ad28b21d234ea005c14505261a8c9758ed7126a29c2004c35b02aa26f4391906f00160024a07825e81ef0d6c0aa85af056a118439187390ec2085407b430b8fd242e2174d0890d32007a0f3c13d214a194c26341bf88623a3a035c1bf0595005e00b8b69002e01ac00b82e908a2079a174c01702fe113c17442f99afa175c65142e9802e317c087898a83cf1af40f340ad8872419a00bc017015a001426e40ad802e02b45bf82e908b22e1c17c85e7170a0a54028902f17110be600b800508962dea17bc26d20f10ba600b82e9000a2dea174c017015a2dfc2268b871f262e1c2278b2b166a00b417485af056a0e9c3e98b5d04e63efc5b942e985f22caa13cc1390a3a05bc082934f1d5906561bc848080bf0554530404d85123c0a00bc0ad009a005c02f820d000a065422a8c6a832b00ec98a8015032a26d41974195a2b6050c0758da9032a32e440080a482e744945ee405f889a005e02680ad00be09e400b89b5041a456c0b98015000a36a46aa8dc904da03441838295157905ce8899343148e37246af8df31986105401e8176802f1e8c8ad89b5002e00540028dcb1b5235540688123060e0c2c65c813d106d005e4da915b08a64d0c76d801702e60d941748d611aaa325c6a68d5b082a026441d42e9828600a48ad82f71b520ba465842f78daa0d6c29b42e99b5e105401e8fa684f3113c02fc04d015a09e402f82b7800a31aa02fc20d000a372c02f8dc922260ba400a4279809a02b402f8317056e31dc63a8295222603540708c4504f200dc9138c3920f6112c6384279a226311414a8c5305ee04f49258c5318ce09e40a942f7a226311461c92dd0132319c17b874e856f0d1401482b701b24434759815102aa0ad46628df3027a040c14a8ec2856f0adc68d4345a2263b6c6f98025056d0c5e6378a1d1bc1017e3d18acb00be4c543eb405f8076456c0758143136a179c6da8d61198a017c08b88008617236417bc7330e06150a174c0d906d102ee10f805a809b02ec22a804c8177013405d82e908b2000c63a80271e923c8c3d589bf16050ba602680bb08b2000c7ab845106ae379a05dc0bb055f00147f040bb809a2eb422c8003180202ec093c5f917fd02ee05d81cd14d229b42be845117fa13dc505845a81772f4c0158451055e2ff2026c0ad01760134227800505ee372a08ec0050bce372a026c04d023a049c227841c824f0014854800508a611642278dc50bce372495b82e909ee01446d481d51b99013622c8bfb180601340618fe0809b300c0bd8127256e0134174c3fb0526051497286a325ce0ef2026c45917de114c5fe804d09ee30140eac6990689049e60185e7180102ee0568371017607540938093004e47140ea82278bda345a0eac0270615049e1b8812703aa31bc2f38c7525ca3efc2a08c531d6a084c2f8840d18f107668018cea824f0dc40ea8c4518ce049c75241d586e2076401d802703aa00ec01385f12006448468e837319d5076638080270076179c8908d1883ab448468940bb815a0dc411380bb03aa0c5c63b802703b24b1417441d998ee009c0ec82e985be45ba0eccdef18ee00ec6da83771ac20c5c28e82e903b237da1bbc21f05063c9218bcdef0bf237ca0eac0bb015a089c1b8845906fa0ae418b845906ee0d4c0ea8f7302162acc00f4377800a112c17b42e9851e1a642038c2f0dee39c4174855706074f6c33742f78bda371a15cc5e7132102ee22c837d015a089c1b882b9160231dc582857d004e3d5c6f982f7039a422434c80bb236637da17bc02706ee37dc55981451aa612ba15cc22706e20bdc013845905720dec629828f1f7e08dc53990890aa6319c181867f0d32405c1c9801f14ae30e21bdc027039a0ddc63c86990a522acc95a810b028a30e47b98c6706f338fc2a1437788b2143c02888271d4d0ae6013845920060ddc02882b90d322acc844814506e90dde01392c506ea0a3c11b8a7321121f9c9ef92c886eb0afc2d7937285ef1c043d98370856f03548e542279bc2135c63783711bc20dd42be8ae515d231bc8018d59056e3dcc11382f704550dd66f086411bbd) (ReplayFast.packedGroup 6 0x1048af81f508962ff40b0907904c640ba00ac0e7002a116402080031a3603ee18c8cea81cf116400b8057002a040402093d7000a000c07d80e70632372c6f08db508561c24099806f0e320334235830709b1039e0178459002e015c02093d7000a01c42d8803900060c646e58b071b6a039c2158709110a3314037871901320334183932281f7116400b8057020203ec02041018202047422c8041000605ac2728de082d70c64080411d8082116400b80570006040418c8def0c0637dc20386990a521bdc0d986f31b6a1fc41a3410188b2010400183531ac103ee9eb8005000635846aa81dd004a0dd2031c459002e0014217923f1196371c32f8dcc802b005c031801501f610ac042804108b2000c5e4915f058a04049478d048203018c00b80411792457c3ec40fb81f6018e00b804108b2015c8af8003023a05ec0b58c0308b2005c02b804127ae457c5e98bfb17fa04045f7849f0856287c03187db08de0c1c408417b88b2010408e801700ae05ac9eb817a8307010422c801700ae000c20393a10a521a6434a86f307b61b0c3108473058105ee22c804100a2005c02b915f00062ff46028bef09ee07520b5c041002e116402b8167a2be1164020800302f6300a08ec459002e010402b915f023a02140018bd317f6300c28185ed0be22ffc60293d70a464e845f793db08de287c18686be823b0104962801708b2015c8af800317a6300c5f785f12042301418391a304f211a45dd87e31ffe0d32080cbf717f61a245fe40fda7d21f8a07dc4590082000c00b8d1b1792345c8af809f8bde33da02fc03323c50106020821d0082027c68c918b0082027c68c805f20a6300204fc0411b12005c02f8c01000a372457f809f046a4e249b486e9005a3a9c07e82b909da37d46f9830905c1027e020805f1802357c017809f1bbe140c3f28ea6813f01046af8d89002e014c4eb80051b92021457f8039013e379c07d8db301fa37d40b580e7036503f622c844d10c103ee27b804100be300401780fa813f01046c4805f1802147404f83fb028a3b5c1ab81bd00ba05d4420850f06ca37d204fc0411b12017c6008d5f005e36cc1418709060e1c643978ea70082143c1358df51986101c1ab405f8082087400b80411b12027c68c80051b92012c288805f01fa43a47e5828d046a3ddc3d8810b05e203343a6936081fb01046af80171b12014c4eb809f1a32017c87485b30f56330c3968b231b6604ac540405f8082005c02989d7013e34646c480331bbe3ba403f877b216e042c1318db300be330a04fc041002e00cc6c4809f03ba094a04fc0170082362404f804b06fe010400b8f411bbe027c2818d890066012c7a98ded23c636cc02989d71abe11bc235830d02620c1c301896313fe37d409a81a70a46330c4c781651bcd027e0208d890082005c01991e31b663d046ef8459085e04046af87db08de11ac04f40418c02010400b8005023a03f404885e7089a362a08ec017130631aa07ec44d1595010602083bb002e010407e845900ae060a07ec11d01fa059c9c4801682cf03f40b3844d0bf237ba0b3c6410081047622c811d04fa03f208ec0fd0082077c08e8167005e3a9c22685e705bd059e00285e702cd077e020811d072203f402081df089a07e42fe8005002e19040b38df70b5a3f441d341f98c82346a0efc041061e077c2fe85f91be20c5c3208dee83bf010403885fd0bf237c415285e71bdd047602080710fc903f60bf811d03f201040028dc503f6107407e800515b6005c11a84f70c82372c7a3803f08b6077c7c741fb84ee01020fcc017023a021c02080fd083a00143208dcb002e00d419285fd1b9904760028d7f01fa0104002811d002a35549589130823b001400b8d55226217f438e8dcd0e064c649d04041823a010419a41679aaa11346b04127802e116402b8cf6819738dc087808c8083032c0938041002e00cc0ee8091056d032e09389b5024e010408e8017012200cc0ee80cb03f6062c0b080051aaa2b5456c85ad04e207e46e183331b520a44591816683f300140c58017012200cc3bd90b703f20dca0fdc005002e00cc0ee801523c63d04166857d00a635546e181fb1b51032e00b803303ba032a093c1f5089a0912073c42b00de036c121813905aa0b94951856f03f9028e03382e1085d0106300811d01fa049c19a837b002e012c22c809106fa028c29780411f960a347bb810b1106033422d87ab0f621ee43a680e706f216dc5354379802e024468a8c710b6632fc59183791b5d039e6378ddb20ee344a020c4590a5e005c051809101d2236c4298a1b08fe039c0b0885703022c8c2fc85fd15ea2be40208db086fb005c1bd804b06fa0dfe7e5828d1eee06bc8e7437d802e00cc8f1818b0122014c2fc8de518e635746d881fb1bb90dee19a80171e82024477489b5216e03a40c0808910b2286c2888857097e16d442e4101851a04021bcc45b0f561ee41bbc46b12750dce0028da918d6002465c411d88a204721b8c13d098d0c7622580050441019611a803500ca038c145823501220c7418d83f90d550476225811c86df372c0218c7686d3314c1838c6685c3012c1668087006a08d4967857126d500fe01f8235006a0b3404384011e9a0b84398936a807f08d401a82cd010e473c973803e86cf0cac9274365828a460434e9203126a))))) (q (q (q (ReplayFast.packedGroup 6 0x146e842d5800a3762168c00518d90afe0028ade8573001457142b7800a375a157c00517250a960028e0884fb00146cc4279800a34ba137c005197509ae0028cd284a7001464c424d800a333a122c005168908b60028cc8844f00146534225800a2e42110c0051c1908760028e10842b0014603420d800a37e2105c0051b1d07f60028b8c83f700145ca41f9800a2db20fac0051aad07ce0028d6c83db00146a141df800a2d7a0eac0051ad5074e0028bd6837700146b74197800a2f8a05dc005175e007c02d8a1d1659016e38b80051e822fe200fc0bb003e016c6258d33142e110c690405b803e02ec2e5805b032e322c5cb80d5005200ec7bc870b1c6e06ec0454197888610d49b8817680b7007c6ee80bb032e007c02d85ef003e360a02dcee90282110c4da915f00b631f46dc8d6702ba38020cbcbfb003f02ec00f8443032e074c6918b591772111469c41d3832e2f240ea81d3136a33ac687823f16a5075662381831665074e0ea8b5503a633e20ead24103062d420cbcd171792110c0cb8cf71a1e490462241979dd2051c4da915f02cf286c0b3401f8176065c00f41a78f5e2e0a0cbcf4102ff149c9ea401f97fe02ec00f8bad08862fdc9208bde803f007c0bf8bac830700f451f417f943a2caa00fcbad003e2ffa03ac4f91189007e05d801f006a08d422182cd0a4e172c07b8445051e01d487a8bfd049a159460284f911b9007e5ff80bb08860b34293801f001601d45f78bd301fb03f4904401f803e300205dc16b017605ee0028d10817700140808f41017605ec6cd8c87243a2e420bdc005017625240bf898b02f505fe2f78c6282f700147a085ef16d902ee16680ba82ef17ac6f1416b800a373a0b3cc4519d60894683415d8a8a089205dc005024e02ec6364127800a360205dc00522b603ac6d580bb023b00146e940bb9db600dc07f803b01aa00146ab80bb197504060028bf881ff00147a08b7c81ef178c60040a989120a542e2864305fe4dc4353409d84520b2a049d1e708bd01d65fb8d7f2226343a02dcee9028248cc20a89b518de32f46d68d590083010c0bb403981aa016a00fc0171e82278a00bc5e317fd001e6e08005800a005c00384590082000c0f68dca802f007c2278005002e007c0488220803f007c00385f518bd007e00b801f000e00e422c8093099601040288c7900ea31bc2d7809d000a31ac215852f032d0276003801f08b20104001801727ae4e844518c67057e0a9c62981331fdd01d600f8041256e116404984cb00a200e40038c7918a616bc01781c504de0274622822d00ea30e438e871b0eae1c0c3a58fb319d20d64090800709fe314c5438a8b003e15f400b805301a64a440d0815102ba04140f9813f06d2074204ec183003d024e00380a918e101a62378f8911a100e601c8459002e02740488057008201a407f80f700663f7c774844f08a64a64022820d0a5e024c00288b707ca36a2049cd7f0d12361201cc017013a024407b80930bea005c0038039164903de157809d8bea0272054c005089631aa00fc01f000e11640208003002e31dc0488508813b001c020801718be457c5d6401f8bea007c2f68d868127010454a80168073001c62f8041002e00cc22990b7151e0be46c2401f802e01048af8091003e001ca0a8bac803f049c00b80910126001e0208017000e007c002803908b2000c3148dca803f027422c8017003e0b3402b80390082000c68d401f803e0276a0a80a8803f005c07b804b08b2010400180390152001c68d8d8b1bde4b3c04e86711bee49d430e8de10a3a007a07bc4590082000c01c82d08153001c0208e6d08b201040018c030073005c00380f7010a116408086290082001400180a9002e001c07b80390c5205fa080c041000e39b400b800701ee18a40fa40ff8316142c76740f7860a00e607b9415007103de0208007051e3f4c00b81670081039e1078d00807300e43ec800700824adc01c822680c70a3c817403980c6007e22c801700ae001c020828f046a43d404285b10072007a031c04108b2005c02b8007051e08d487a80031146112c031409d802e001c7bb8041051e08d4042845900060bac17883f50ced001e0808006802b1f6c4464007800e116402080031806001c22c8041000602746f0801501ce362c07b8de902c213fc00b8033031608542d9811c813b005422c80410006001c04280e71ac2362c10580f71bd2058400b8033151e1a646da810f0b7e15fc0468541198a1c8c980872d0ea2027207bc4590082000c002844b1b95039e22c80410006001c00a8d610c32005c020915f000e1164171400788b203fc073801501ee17d4020800314de001c6c240ff863a03de07b831902d603fc07b416b81ee0c64002844b1aa903de00b804122be00540738bfb03ea112c5fe80078b9e0c8c00380110e562392073c0e70632039c07b80ff802a356c0b0905508c1039e07380f70bea005402080171a7e36145ef816100662a3c17b8d7c81cf005c020915f01cd03de22580f7000a0c646aa40f781fe01042fa85f1002e457c6c6851b0d32131c085837100662a3c6be801501ee328a07fc5f10bea17b400a801701ce36345f480ff0a36144421588c481cf05ac2f8801501ce30120b5c5f50082005c69f915f17a504763d88cc50e9a25fc8eb8db48203505400a40e7802e) (ReplayFast.packedGroup 6 0x1464490423b855a208a10dc15d004a062c070821a844700ac01d82192039086e0c584450302086c06c80891039086e069881d02c205545a3415b89f6056a012c1a70316172c07080d3004a0b1410d402581a604f4111877b00320094081810702a20d6411d808d8b5e0ad40e28a93011908ee88681de8447062c070813d06a607d40ff821f862a191c326930084370dec4114009801209ba0ffc0d302a50576049818b0b960574221842d1dd242dc03e8445028e117c16285251d2e28ac0ff82ad111d082615685e9145d07fe1c88d7c82bb024c0ae81f5024e16bc1329079074a001c0b081d788960b7a0aed15f05f60b840fa868b000d024e0ae8092834f09bc84b82f682bb26d4736815d1b0e17a46f6415d8bde178c6c440938126057463985ef18bd0576049815d03ae35740d38d8683af062c12485cb03fe075c156821b01c20b14069890883af2da406c802b047e4e646bf844b1b090576049803302ba2a3c0eb90b7088608246ae8d870c461c8c72d90bd02aa3332104c1ff01fb17bc6be80fd1afd07fe2f78d3e83af04742f7812682bb024c99040a582c208ec9ae4093814a457c0ae809305a105768af815d01274724049415da2be0a540fa82f70056057409e8ec3064e040a0aec02b2156055413740a5814a31cc0ae8c5301d211fc8ad818b01c22cd406c821f121a476c1b4892882bb00cc3bd847f01d20da40ae920f11410576069882c814b05740d7915b0316038405281d6835f456c1ea40a583fe37b42d4820904c606bc01d80d90ffe36c40528cc0835f06bc5bb41ff8bc62e1406c802b03fd08265c180d910420a146d841ffa3ea44320ebd15b07aa2d7484b8c96835f00245a4415d806601fc13190a50ef6057422181af1aba371c3458dec835f16bc2f18db30012330a0aec353017704740fa815d05c1027611b80351c863934216833b255a117c024851f12264efc3329292810f2fec00f810101762eb404381af0076394c04e41af810e2caa04ec70b1e362caa043cbad0886027404340b58a4a0e8204ec44517ee0dfc5fe4087810e0822047c0d30169021e2e582351c86067c0d7828f088a0bac81782a7010e023c2f58bb6810f0a3c11a82eb05e20f34166808714ee0272047c08f0bd63032047c04324121e6c394808f02c217ac61341af8b9607040cfce43046a00d4216833b255a01240e540bb803e067c5d68b2b007602ec5e94009822200220cfc101003e06bc5d6844303ae07fc111842d088a17cc1c184450a4a1a647fc84c702162ff40b0935d09f61c9c3a5819f07c20b6c37b85611349088e2218209888a2f9c8608be083ff110c5ef84450bd2302c1bf8c2283af2ffc2f78bde835f2eb4080801f0316172c0d7842d0886090c036931d0397244c1aa9294835f06bc96e81c181ee2ffa0d7c101003e06bc0218bd3088a2fbc5fe826d038a058485041af88862fda0c9c123060e09843f140bb80563af482c401f80b6344c00f805b017605ac0c98c6f0b96070416281d7006e485c50a8443085a08f477692ad088a006c10081af018a4efc23789ad1446133c7c441c1839607045bf87af1b05075e6c1921d16fd07067748141088a48cc0e081cb9a8a072c90e8b6083973ba49198141088a35146b88d510412326a0c9c01f00b602ec0c9816a8383376c6d685d71979064e0c48b7f088611140ff8dc283133ba421682430402117a05dcbfb00b7007c02d80bb01bf110c0bd40bb979202ec62280df02f6111477490b70216324c6878cf7108e3452064c0c91a1d037e67b921d16a502ee5e4817b088a172c06f807d0175024e14a8093010101f6019824300fa0cea06fc445085a02ea064c3851a2902ee6878d1517722d4a03ec06d008f0124023822280b7007c2e5805b0176050c06f852700fa485c22184451f6e0064064911315660bfc12784c3270e19142de8ea108e618940e083370af6397c2d040c982861114221921706fa032459a8c5f18a608640c48c8f0396320a0c4c2190b9631c40e5818881930a8490e82a1055a172c0a1844506fa3edc03e80190886485c2938b5d03ae064c08383710c16032416283a30c8a0c542f48b9b171636cc23c830713d1075e5bd8b8116863dc40b281d68543050c222837d1f6e098c03e80190886485c2938b6b1a7e0a841c9810707460dc21c9cf87038a42821c8cd85194646141c28d7e86fb149c0a1915b01d60df473c438f9f1a07b21c5c5f303f5037e16880ff0076037c8898f370e1638dc1bd808a81bf03fc90e88ab01be049c0a1921722b603ac1a9838985be07d42eb826e86fb050c20387f727fd037e0a1913d1d5a44dc322812708e618843128143242e44f475686450abe14748ad86a50896101c9ff8431037a4ddc072817506aa037a05dc01f06fa02ea1c1cc27181a0dfe91e8e5a86fb016c2228b2b08861cf45fb42c78a4e4e1c1638941037902ae04c811706fa02aa120c3fb028a3b5c9bb874101ca0c6c165824086fb411c74d4005800a183205ec00501790dee002894886f300143734375800a4e0a1b9c00522f90d960028e1286a700146d5434d800a304a1a3c00516590cd60028c148667001428b4325800a34b2191c0051b390c760028d96861f00146074309800a381a182c0051c1d0be60028b8e85ef00145be42e5800a2b72171c00515c10b860028dd485bf)) (q (ReplayFast.packedGroup 6 0x8bc9b4835280cf01bc0d58067088a12a401a8057023a08d4237846b025e058c0258f770bc60b8414790f505860b54282865f12f5058e08e85cb085e001c96f8565009215e45144067835601bc45584450896015c0b5802d0a3a08d415c82e305ca047401a84cb0b9610bc00392df018e019c036841500861594904804904de01741df8175019a1e4c3cc857901321cb437d87df146626a44c982b50b5e02bc0e385db0d9e0ccc19c81630fa106c6166844500ad06ae222810081f711ac077c0d501b71a1c09884b90f6e1eec37f872f002202c2037c00b01f62f24005c15d001601bc0d880ef041e036c5e981ab142a17cc60240db81b606d40ec85ef0d0507662f78ddc836b17bc5ff41b1888a05720d5c7af165503be037800b01b72f7c69f91f31b0501be0ae800b01b60764222822b059a22ac2e581b1088601bc077821b2006110c5bd80430b5e268a077cd5b16ba355424f84ef004e03bc8dd88af1ac60544066852b1f2101be221842d24ae28549eb824300de3dd4237845f04024eec0da81ab27ca03147c781030b7a119c92a92fb0cf906c611d846f0b362e0458a812f08d603546e2883f105206c4867423ba4ae28541318dfb06ba379a115c44503b2376c6ac823f0886370c23c823b0886356421693d7048601bc11587db08be36b410080c5060e259211fcddf050e087c11dd00316fd087e216824300de3dd422f820103563eaa10dd003170107fe8e4937083b311140ec91f3082d07662218d591bba17346e140f781aa184a06dc00b02ba021c06d8a1f08de110c0e5849f01ee301459580ef17ed072e2228bfc81b7057406d84450016021c5e985cb143e11bc0e581d917fe10b492b93d7048601bc22f93e5036a15042de8f8f04be495436441d9942a2ffa0e5cbfd01ee068e2f58c0481ef13bc29588d081b7002c0ae808701ee036c5ff81a3084e4dc460081b78bca30120d1cc010b522cac2228bf705662ff206ec4150345036e50f846f17fe10b450a82430b8e117c0378f75040206d40d580db01ba3e3c0818e7512de284451686d10621068e340877c832b10543cf9208800b11ac1a980050e2a1c6438d87910e5e1ef407280cd00de10ac00382e10fc212341bb415d801604040fa91f302d5001600281a306a503960028aa906a5027e5b4805b8bd22e12005c4a900b6002c04f900304c1027e254805b01ca002c04f8b53005a2d742938b690bd20cb40ae819188862dea0aec27b1cb61c8c791870900f216245b9400b813e002c254805b0b96039408d84a900b607645a9411b8a4e433c2228241023600ec79b870d1e46057438492971b5105766aa8bb91ab5046e5c08b7b16e62d7423a8479025a0c1c5a1813923ba4ad489484830c8a29f2072c4a900b60c640fa409f8952016c005809f01ca1c5c6758cf70886343c72d90250e45039e6c28a411afd039602b817a80f7090c03d409f813e12a418c805a81930b8416f92770099027e00582430b9607d403dc42d088601b422f81cb0a4e4c72005c00b00f612a402d809f200605fc5a9409f801601ec254805b20060bda03dc1f502fe33aa030c527028a0fec76b81bd26ee03940a8835126f645fa005c4a900b6002c03d8061013e039a030c0570082032403040fd9cb636c42b18722819317bc07e81450bc60b9c6c4407b9aba01ec0208cea80f734fc9208d548083110c02b400b8082002c03d86a305260e04972407b859a22ac074811b027e172c1fd91dd06ae01ec08e852708864e1c1898dc709063a1c6f88a411bc901ee1fd813f0b9605742938443270e44a40de83130d42496489b8f5508e618942b989b88017010400584a900b6032403d8d1702f611142218d07050604b40178d15124e343a03dc18f00f60d4a0c7c1390a4e4e1c89492a30d3e063a064c0c90237345c06fc5e31a3103262e580c102ba0472060c1390a4e4e1c894864508e6118c96880c114ae3f9c20393ff248a1bd2020c00b0952016c020811b0322324c02e80df02f61114064419185261a8c1fd814525d60ee47de93f9036e037473b92e482e70b7c16a82f304dd046e254805b023604746f68cc1050e064208dc11b088605762f182e08237178c1708dc91986111423a8de68083002c254805b0082324c0bd84450886341c08d80c88083172c0ae8527088605cc22281950082371c66084751bc9010602087fa832b1a6420382c11ce23fe437b82ef0c920c0a020c05d005e0a0c0208cbf124e32e2020c0410bae37120b9c1731bda36c41428cc1032319842228de482e701742f18cc31b92111404c85471bcd0576137819506a5010620a8040801712a402d8d5d19d605cc0ae81f50a4e002c2f18d5e82bb357409c81f50a4e110c9c39129254605743228d5f031f11cc31292d10aba4f3a0b9c1f50886111464b8d5508ea356a0aecd4d1aaa054e02693a9241102362238002811704f41a9821f02a5009600f808702ba086c0d7818b01c208ec012803b01b2172c162813d021e0234045880302a205cc3914025804a06bc0c580e10476172c0c881ff058a0ab409e80d304ca023448788f302a2063c97a8399123907fe0c580e1027a087c0ff8b72832304f42e580d3056a0b14479808d02c2064411f8b6e811b04f483c808d04c60d649138019020d08ee11d8261a43a34fa11dc0d30b962d6c162823a847f) (q (ReplayFast.packedGroup 6 0x1c400f806715e22bb46d78d5b1b8a11ac06a8131023d01062d48b8116e62d743438058802f005c0338de7001a025c5c284431772372200bc075002e00340304017802e062c042800b001a025c033823726d201d404e8041014e0d7424f84ef01f20372020c06717020104295926d219e2dea04ec075012e062c042800b002e08dc9b4857d039a0034033809d013e029c05d85e51bc502ee293844301b602ec06ec5e51b6d036e042879301ba49e409c824a814f101c87a82ef04c616e204fc0670316021400581cd0afa08dc9b4809d16e6110c5bd8f710f263c8c026409d95e22e045768daf0512072203ac0970316021400b85a9001a019c00f8bfd16560acc5fb842726e206da030c0db0037083c5b440178036019c00b859b013901062f28b88803700340c58085003e006c13b84af013d006e04b8443012e006c042818b00160034053828b008210d49b88dc300ea3732020cf710f361ca4030804081bb009c7a540758a4e01d205dcf230512179476c8b88814f025c006843526e2029c2f28dcc814f025c2d4800d0b9610547b887930f3a129c0b480c100832dfc0c18ddc803702140c5801f001a019c06d8b80801b006c0068097246602140c58071003e019c2218de719863a546e4401b812e0034774810b0066123c9198085031601c400f80670b52006c50a84430312010427785e9017501066e28cbf014e36ba00dc08503160034038801f012e00cc24792331e82019c22185a91fbe098c774810b0036127c27781530d0e12dc3db927d0bc607aa00dcdc5197e0ed46d7400d80ce01040068c010b36379a006c18b010a002c01a80970b96003411e8a15085a18a400d40bb8b5212a46bf8f8901ba3632006c097088601040068067038206f424f85e902c90036020818b010a002c04b80670b96390c05d800d1bce37246f6849f018b16bc0ca40bb846a390c01a8a15085a02ea006c097008203142d4818b010a002c254806701ce08cc153846f08d604bc04e800d1f62207c3db8137101249a2073c097008203140c580850016390c033809d093e039c0a9cda921ce36c2073c2891bf503162d4818b010a002c721806717fa2fdc78289a281770cec726819e8083025c05d80c51bbe3624020852726de490a062c0bb010a062c00f800b012e019c2218153038e285421692ad018a0eec2e58d831b1a149c0a282c701cd071e05d85e903b106f61dd8d8482a7062c042800b003e110c01a85cb02a608f450a842d003738ec00d819f9dda01249df891282d3179466341538bd235f46c381531afd05966c390e71afd02ee042818b003e002c04b80670b96390c11a80bb1bce377c6e4819f26d2030423a8cc28177062c042800b04ae02140c580970016390c2e580bb1b5a36a40cf8db1038e439a05dc097017602140c5801f0016172c14481bd02d2025c0c58085003e02ec1238164838f025c05d84a702d205920dec19f043d05a604b85cb0182178c6ee41658316021400585cb197a067c40f40bb8316021400580670b96376c0cf809d8bc6379204bc08503160274038801f00ce059404b82df05c20bdc0b48126812f059404e82f705c2025c0fa80bb23b20d4a04bc09706520d4a0b2c08503160274038801f00ce015c16f82e10b5205940fa8fcb02ae042c1378fb106e63f620b2c05700be0d4c042818b00e2007c34385a900ce0b7c02cc4ef093e11ac0988031060e1df40088058813b06ac17081270202027417b80db804e07a204ec2e10202019c16f809d1f2e05aa04ec18b010a002c11a810100ce0b7c9b4809c801b05947ee9033001a3eb204ec2e106a60a2433085e5009a09bc16a871d0e2a04e420385290e0638dc0de8151056a0c2a033c44501b6027403381c703ba07dc17b87af03e907760e3921d038e0ab404e80db010a019c1a982cd031601c400f84a90b9611ac09881dd048a05bc09a810320960b1405081df12b20c1c238864d12ad07760788352838f036c04e81c7099a049a0e3c35300ce027406d82f7007602140c58071003e11ac0ee826f02de04d408190492096025476181c704c61ccc381838e83bb0bdc31686ad0e223cdc17b41c78262071a0dcc2070595036e22280db035717a417040db888a019c17b80db024e02740a08085031601c400f84a923c60b8400c85a908de4a6c235826f094a18b408c872b10121bfa06dc06705ee049c1a9809d01760b840fa8097805616a417282e3007602140c58071003e11ac09880d5060e036c059843b012d047e1838415012e02ca077c52102de04d48ee81b8817702140c58071003e055c13782e1094a16a4235802901dd02760d580670139029e02180a680cf02140c580670176111408f41d99b12178c6c3411f936a015a05dc445010a062c0338071003e00cc02b91e322be0d4c17085a901760774919800704de010c08f80a68177062c04280670066015c8f1835322be02ea022c3ab0089058e1418162838f00a487c41b580060bd20d8c035058505d6265805082e302347114163805a05c204ec44500d31ecc17b4067836206ac037806702c612a42e581750a42027450a8d8d0a0a01a20bac0570b96228c1709389000e00b4235812f056a09dc7a1871d0e2a1c643818e370e5e179485c917f05aa003c0a8852304b1058e222823d0b96015c0b593890a3a031c137802d056a) (ReplayFast.packedGroup 6 0x19403a802300420034035806f008e109c5bd90af0c8200b40908723170a3c8c7df882b00f101be03a80211705011e0328023001a1724320804680cf0484760816104621c6a017c02100d6002c017857d0159019603a802116fe0084005806b00c703842379172808f01d40108b84805f01d4011802100c60892011c00d0046402c035402180a6008c00580850b9600bc7218067004201bc0238dec804308d414782eb05e201041b383ef00420192037ca171b9100be017800d00d60ad401691450e2a1c6471b872f05a500be0178063a56e019c170402f823a05ac006806705c201ac15a802f06a6018c16a865f02420b54289828f040a034c037826f027e2112037c15521260d12017c00d00ce0b84147827300c6081420d82d48047003403e809f013a029c006806b001602142e580810252141c0378243085a01b406680a9005e447438d874b03420f8401140a981020034035806f085a090c03680cd08be141c09480a91abe110c222817104c648c438d874b0682066a054c42d048601b40668f75001a01ac00585a9209e02a2040c00d00d6356422280811bb502a6283812900e200b488e871b0e96066c0a8839b192d027e006806b0b960274054807b013d02a603e806f801a01ac0378d5c814f0c645ae407d80fa110c04e409f80de2d7204ec00d00d6025e03781f480fb01f450b8d54810305843a2406f805e01ba03ec00d005a01ac037c1211f6901ae00687b300d60034038808500de0a3c00585cb16a60b344558035046a0bac17893db06ce0f3455680e31f3101ae00687b3001a01c4042806f0016172c03e806b16a6011c68b407d8016037a03ac7b3001901ae005832500cf1904006ca1d0019018628f8c0480830f349ed8040808f390c11a8035008d005e08981551fb212d2006c00d002e019c4da80611655011e216833b008e4ab2030c00b136a2f24721806080cf00344da8100803711ac343827513c20eb44ee4017810a26d4043400d8016005c254801b001a0384237917316a5003600580850b96019c8af885b1dd2042c006816700d601d46d982551bd901d628380bf131101ae6af85e31ab90036221800c80cf0214037844300c32fdc43381ca80470bbc9ed836701c5006e00b82f7001604040bd81f522be11ac092850705c216a405f8353164609bc0aa8a491efe1caa00bc00b010a021c012816b16fe172c8af84431bbe178c6ee800d885a01f2005c061010a008c00b85cb021e1284005802300c2006a005c01700ce127c0c58085004601c40308049001600342218075041e01846c380c51afd019e0c58085004601c40308049001600340338b811b0a110c03a8dc524823792030c061004603cc00b40618b960034011818b010a01c4005806100964adc0ff8b830bd62e22030c0170b96019c006818b010a008c038800b095211bc03084ef051e0bdc11a85af08d604bc87a909d0a5a205a030c28f09520be411a88a308d643d411081b10a5a382c7ea830480b30ab490340238b96008c0428017095211bc02c404980ae0bda011c00d0046014c0308049136a4adc0ff81a317fd012600680610046005c25480670316021403784cd20920a54024813508864b9c2c884a908de00ec035846b052e325c658830704da2712035cdc51b5e356c0e78cbe80c300340308e6d020101860068067031602140ae84cd20920d4c09a83888093457c24491c9258e02a2011c00d010a008c4da80611655008e006806703160214037915f099a41245c08b5d16e604d42eb8b428043012416540178042005c0c58085003e01c4005800d0b9601ac040810f012e008c07b8b7e8047062c0428071001600342a985cb021e0944221809d013e3d7c39187251e461e5493c80231b5209fc50c409f96f607945b9409d96d22ee46bf40978b960214006818b003e01c4005801700420204087809701ee17bc5c1409781ee2da2040d2b700d207fc0bb8ddc80d7008400b818b010a007c038800b001a019c6ed8b8100d248746c24069a56e05fa010c01703160214034801e802f00340c58085003e01c4005802100ea005c03085cb088601ac14c8081055a0b1413488768103360c6bf852708ea4d8c6514075942a10b42a9823d1dda25ac72785be80d7172c0428067001a062c00f80710016005c0108061058a110c03582ad04d201d404b802d0101025e6e18023027220d2040d24101f901d61568071110a28c465c9241198101ae22180851b0635fc6be852708f204b41c8813922520b14087926b12b501862e5804b851e08d48e7936905d610041f98041846a0a3c01a81b92061008600b818b010a007c038800b001a019c2e5816b057e015c147823505d243d410282d509f2010402592cf00421a8c1fd814523a623ba010c057046a0a3c87a803506a640c40968021049e05ca020c08508ad005e0c58085003e01c4005800d00ce172c57982df1bb62bbc22185271b8a005c6c2924126de379200bc527051e08d417882eb07e61abc114806a801b019c0c58085001a005c038801f00822e146f3846b01aa0a5c6618ebb026a00dc0408d5f044636241488db30fc604c417e4041810a062c00b8071003e12a404b800d0b9611bc0208059858a043c903404188860ca44da8085031601c400f85a900ce01040148059093e0acc07d8da880b300ec4da80850316)))) (q (q (ReplayFast.packedGroup 6 0x11140048de1000237a200cc009010a034c6f4836f20e9002e0058017811a005c01183e50042006400d82cd0012034c237806500ea13a445a40238032006c0114021802e006400d807b0042016c1f2800901a6018490c8cc480c300245d18b4d02aa0444030405b80122de484b8cb68043016c222807b0042006402d8017059a021406980e100fa0f94091813d11ee103c7888525067a0dc447f88fd24ba122c480407d801201ec00d80d300322de41fe8dae80f7016c22280170036006401090b700460f941668009010a0604035885109d208e2011c0091b69008602d84450036002401084fb1bd1008600c8017004609a406980208047006c02c40218242008403b81610e3636bc3a5932c8033002400d801901a601d400c801b002e0b340428023001211bc03282a9112501d6237882900cb11ac6f0401980b6111400c8065028e3ba407080090036034c042806f830201ac40e401980b6111402d80b500ca051c00b82cd010a01bc236878125ea040c1cc8019071901be00b800900360194914805b028e3ba406980b500ea0fac070806e80eb35ec0178ba680df0b3404282c505522472032c01b001237cc004801b00f6019c069806507c2016c00b806f00ea3d9c38e87190e361c0c397874b033246740aa807c80f7019402d801b002e0b34004813f016a11b42a893f3088a034c236813f09520db4042932b0f020414081836107320e741cb84110696185404189171206246448d862f02be1632032c06500b6111403d407d805a0a040048ce50d3a4d7c23480b1001e42ea03dc0090036034c00b8085030201ac1668085103a008c154884c80eb002403380d3178605540cc87471c6e3a42037c06700d606643a487471e463d9c5e187ed184901ae0aa816119b5019e090810d1785019602d801b002e002404280d300ca0fac05a8c31024204fc166881b260e008c071883506a2169a032c01b002e034c1668085104a008c4274061833218cc3a4405b8012006c15b405587320aea017c03b0052086493780548037111c228844d05be43040034017805e005c0048d8a802f1144017801701a62da41fe8d84802f114401780170036016c77481471afa110c85b839080b700bc093401b803600be00b8009005e016c03081af170e425c662406380120ada030c009010a00cc4da915b216e01fc13180610886372c1b78d611b6a073c662406186ca06ec1a9826b06b607140698099201d016e017800b801601660048c02805f005c017844700b200cc4da8ee9216e456c03f810b04c60b840fa826f06f207140aa809914e901662238017005e038417b82e1034e00ec069813d1f9607d40458271038a1dec00c810706b2452c8288762805f002c2238100802f005c6c18017024e005c0048d8b08a23614433802e8037002c5ef4017802e05ac00484471bc1005e0048017243e0b8200bc05b00160184031850708de005c08e8065046a0a347e5801b06a6016429c82d480cb0474235850703ea03a405f854506a60a4413889de802f11ac28382430b5a005c1378b2306a602fc0fa828d00363f2a031c00b00b60184080405988d60494069805880c3141c0048061136a216c2238d61017e36d2030c50703b611bc50f806300c22ff41e18bf71c8610a40748a2680c3287c23781db00c208d4032851f0a72053c4bc406597fe17dc602406197fe03a45128a3b0bee0182031c0d3143e11bc0ed8009180610b4121844d1266117c4b78f7517ee053c0a4886707362ff40bc835f0352139c9de93c1234a2844602833f0a99016e00480631bc22dfc06c8029273227ea02cd2cb1f3e1432023c44700f500be2218d7e8017002c223800b0012019c012c4451bd100867418076801b2b44084400b82423b0438d874b11f20b7c0048451056d00260048085001a007c107800a801b12a423785cb001a0214162805900170034004800b19ed0026042804700e200bc00484a91cda0092004c009004211140354021805e011c0388a1d001a2da47ef80d305360a7469f80211afa3e240c9402f808e01c40048085005e019425480252452016c85b84450411016e50e805b005d019601782ad001a002c2e5808501a601942f48dde80d7034c1568047143a003400585cb010a01ac774810b00ca02946ed406b96fe00045c0402f808e002450e800d0b9602145b48d8908863ba46bf810b005e42dc65184450132043c91c8d84805f00340048047143a2da42218d7f082a3ba408585a90b9602146c1846f1f12141c84e8d85058a043c2f2802f13d9011e0428009008e021c0358121014a04847f984c480d70024006806b088a3612035c085008e021c00681210b96058447c80cb0e8d011e006800b0b96021402382ad01a60192023c00d0b9602145ef9145005a1c5438c8e370e5e23940878330801328740068085024e0bdc02382e100d601c4019806f02d60094547904b06a604f42d78267001101be035804705c2034c0068127143a0bdc28384ad04de134c1a9932d0e92085c3a3406b801a049c50e82f702020484035811d2482001c05281d680d70484093806b1fe6001a035c629012d0196254846b08de224c0118828808f00342f48126800311ac09280d31d9200040699102805f147c6c64023a63a0b241958e9c804302142548024801b0084006802f00ea285c0c8400d805e) (ReplayFast.packedGroup 6 0xadc05e802908d6002a00cc2df25fa09ba005c5af05560062004c16b0016002402481270202015c9a1814123b211bc0fa826f01aa11ac10c811911f648444a1400980ae002415780d508d604bc85691448013002c0938049004e00842d782ab001209a4803871d0e0609741ac842305bd0086013863504dd002e005801b856e06ac0934013889e001a005c0131cda002c08040198e5a1d8485a80b0801705ac15b83530092049c13f800a80270d4c02b8013055e0c8c15281bb00320d349a1826b013245b4316401984323e5438e87190eae1cbc235816280270d4c0098019089e0d4c02b801b061e0c740fe820d2686086401e80390499006e227835300ae006c1a381f9268603c4122401b86a600ac0109343003608b4113803d01aa086475892048043065c10a821901aa11ac78f8eff01c9006e2a186310ec500660ea81d303da4d0c078825280270d4c02b8013089e006418e81fd041a0864902875f1c9100667ca871d0e06481400c900d0415004e139805703aa07b40ef800b8266009c03b871d0e321c0c3978e5101aa34aa004c269004e127c38f900700263fd2002c00305c1000600d800101e60082000c02109520014004808508de01940128009000a0084254803f0002300c032801b01aa002c17f8db5005211148248de9026a02ac6624021804600840028009010a37840878d8b007e000400d80270016001400491c31b6a09fc09680790e2a110c71b8e3d1b95008e00d802100a600fc0028001001202140118de1023605fa011c03f0002002c00d8053000a00240348de08043006c01f800b000a00040048de11806149c0c681e7088a36d466283c71bd1006e002800900362e1c254846f000a0024042802100ca0092010c03f00160014221915f00b200fc2228005001204bc6e583c31bd1006e00280091bc2006c0028009170e00fc221802f0046000401f8443005e0084293800b000a002409c84c3018e2acc9358de91bee372c6da847909f204b44be4021807e0004293800b258a4d8c010402f80023d040264023800a002402e8dcb1fe6362a00dc03f001600140008009010a006c6f0800500122e1c01f80010016444c023818f009a00fc2218445004300140048de91b9611d4662401b8036012c5cc401b851e01a49f391cf046a0104175400b800a00040048085001637cc00d80231bc211bc0328021004b0b14087889280430adc5c380d5136a0ca46b08db50d0e04c418380b30e5e1eec01084b91bd212940778cc480470014004800b00020adc6f9801b170e03540428143242e3584011802f1b15008e222837c803700140048001056e3d040198443246637842478dcb198a078c6da400b809a002c00480050046016c5c3400b801200140118de1009a04bc0058dcb078637a422282b68017008c00480051bc237cc15b804d001619fc00080251b160a0402784ed0035009602182b6804701340028009007e008c5c3805f0012001401d80010a4e372c5dc8187018e37a2011c03f009a002c0028009088637cc6e580251b16000429380231ece44a409c87150c8a11cc71b80a101da430a012c03f088600240028dcb010a0dbc0268047004a00140048def0002149c23a9027198a1e5c06091290f4a02d423484971bed010e214937f0085008e14080050012021422282a280170014011803f00be01340048df31b9601846f0808506de002c01240618012000400292b5198a0014004844508ea37a202fc443007d016e0798de0809f10a422f404d800a0162011c03f0002149c00480050046300c6f0859b1bd1010e7218c031bc237cc6f486751ac100fe0048005056d008e29082b6800b023422382e1088e1144002402188d605b200ec5ff0229005e5dc8006800b001400e8017036a049c2ff82d4802f008c01f8353002e008201fc0010076021414883fb23b20bb415381f504de0dcc2d682712729005e8ad835305be005c1374023800203ac0ab834906a60b7c0fa816b093e16b401580fa8043008c0b5401d8042007417b800100ae001402f835300460014000805700be0d4c18480170499008e18f826e8043001400081351dd20bda00ec00501fe000200dc12f08d612ec7c0401980ae07e200bc35b094e09d404c81171d3646fc39f8013254100162238004801716b44d14005800a04047ab82e0800b00140248000800b040417b800b0002047422682e1000e010c00b81f5050e10542d6801902d604bc6fd80f5000a3fc416f93ef04dd006600081c5089a001c02182b900320d4c22880c88033090c7a382cd009e0fec0a28f8f054e0af47dc8e3506d5005e22680070572090c7a382cd009e4da401f83530dd23e3c2d6804d025a032415382bd0e3a1c549a98e350e0609bc7bb825d02de00747c1400b800215f400581f505c21514143857d000207144918353002e05ac6fd85f705be0c5c16a401780020b842a281c512460d4c2be81b30f8e0b52005c2b9059a013c01a80a3046a3d1a000c0090002346c223817b0003005c0318445002e0004031810b08860062000c009002e002c00080631dd2034c0708085088a01ba005c01700c611140008017010a0604004806b00ce20ba000c0170012000407080d300ea005c0318445002e000400580d3035e00245c38029007600249cc8f1324de3692000c017000242dc005400180c6)) (q (ReplayFast.packedGroup 6 0x46025800706da04f4008818520c10046003836d003604f4980843f259a004200dc45300010046000934306e23fe429940078022001c0c683528023012c003c449000302340348007002241244da801b0002111409a806f00f602042eb8062800300448af8067002226d414a801b004a457c000807b008a01bc068826d01c2244200dc00700221334022809b01020a5422285c500c61a6c027806a802b0244026401180223f7c03385cb058a39b401f80111fbe043c03d8265043203544cc9211121d004601f8011031601c400f801105360a7400c8015003604d40434015802a001c22192050ec61c3c0338e5500c1005600385cb058a0a6c14e8023085a0aac0008014803701dc078807e8023001c008803f008a006c21680238bde017a00dc0070536111403d801105360a743ed801b029600fc774802700de0f9401140278ca23c4471389db00da0424204836300a9008e183889a8037001c008801b085a010200dc4a900e200aa008c29b00f60a74037803f0b960b1414e80070022084c10c8443055601f406b8651088a019424184791129004615585cb058a0a6c14e88630f6a223c1f28044800f172c00380108033002c01d800b002301c40178004801717a401f80230016006c008809b00a60202008c06f0016006400d802300ce0344008844500c500468db87b70f760044397874e804717a403d89b5007d002e0228033003616a475d8135001600dc013832900c601bc000849f0d0e04c4011846b271500ce2f4803f136a01ec00d85e901020114190806f065200fa00dc0270036456c01c401b807201c400f81af08861114037806101020c040314019809a111400c803d009a3ba408584430b52006c0308063008a3ec491987b72122020200dc019007a3ba47ef801b00f60a34013c5e9007d006e2838053017e020409d806e80330134774844300e212a409e801f088a0184031815b0101004e22180608023004477a400f88d600e2006c18b0009001e2548008800b016c004800503ea001c080805b056e26d4093800d053606aa006c17b000e040400281f5006e006423492271fbe025c024400780b60adc026800704d2004c093400782f6048400382f7004e016c15b801908d2013450c871d0e321c0c3978f0925020254007826f001a05ac0a682df02fa4f4c084400d800e0bdc013817b0242286438c80d1003211a43978f0901664a04137800f012a1c6c3a5871d0e06016c15b801b06a64afc1ac800c803704fc9e98106800f05ec0268091024e00140fa803500b60adc00c8469024200b400385b10126006c1a9827f00f217bc38e8719023a1c0c3978553047a16bc047825a803716c42348299009a02440938093005a048401a82690b5e01e438e87190ede1c0c397808b04b6084c00781c30035001e0268091024e016c0d582b6800b07340bd804d000e049c0028101024211540194005813a001c093803100b6001417b892d0011001615b92050ec61d4c132821921ba00149d3854105aa010c170409d813a001c093409d82f6006423480d306a60c1c09180b30e661c0c0268455240a0ada003c04d089e115400380c3056d00162ff85f3000a0ada010c09705bd00762d8801c8033006417b804d004201342278016812f114c02640138186004a045c005056e0b8404982dd0bde022c08e4093800a0aac15b408b8aa60fac1f282d516360d4a00cc04d08aa0062000c00106d1021e00081e0810b000423f4083800231d2040c001187101fe0008c3280fb000459b407b8002314a03bc00118a101d60008bac80df0004633406b800231e2034c00118ed019e0008b3480cb000459d4063800231c2030c00118d5017e0008c7280bb09fc0f84019809a024400c812680374d6c05b401980320adc2f982d480330134048801b0012017400c804d0122015c34c92af09820d4c1ba84ed02f609a40d6405d801201748d1804d0122015c0bd801904d209bc7b782de80bb0134048801a806707d472582b68033040402d801900660134048805702f6049c0fa82b700be017477490a50216051c137853d06a5017e1318fde80bb016c0044019809a0244093805702f600cc02d82b700ba0d4c00490a508a60062004c0010011017600092290011016e22a804c80b34e7433d40538a0e034c018846b019d013e3588501210500ee00084a90075013600082d080970004001800880930bdc16f873704dd010e34d829d0b8101062548041007a010c22f404580023112021c5f30002149463c4041889200fe0008c5e807b00e422480010077172c0044039800231ba017c18b003d00ae049801e804b476c186834305e1008e40587fd100d002e09a82b080130b440b58009089e02440df400982d6049c004800b02f6141c01280230276114c297846f08d604944bc40238012008c0bd82e1056e040401682811ece1c7438c87030e5e0cbc728402582f611ac13780991f360082011c127004605ec005802515360402012c46b08de141c07080d3127a009429a869b0f9600ac48a829d020100ae16c82d7059e24c44858203123d009621c8932804705ec510849f0043114c16f400b824e0d4c0bd850707ca002c0108fdf0066114c77480450a5e11bc2358a1280430d4c1f2812b029e11ac069846f11f613a44b6400b82f60d4c09580d307ca141c0d0874905ee) (q (ReplayFast.packedGroup 5 0xb5400183130009000e001800b0041000e00580030996001429480168007003c00581750996001c00a800d0026000c2ab8ff88007000c00e801b266207ba00ec0030dee1bcc337831b0d86006e9be84c08027001c001801b258e07bc31e866f06360d3c7f6400d86a6003419a93e10025005634c80150016005a00cc01500a1004e10e8335025a0062007c00b00261a6400385c50b7e154c0074013802a005a000c00b002600540004019834a0062000c0010033002c00c40018002007200dc00107d900660008126801f0a7c000c00108920054007401780a20b52007c2df0002024400780170035004e000844905c1004622a8000801f113c000400b88920006013800100720004007802b00d2018c277849f003245ac03a40018002005402680630016110c022801117720182008c083009a111c034852700364dbc008400b809a002c0008045088e01a4293801500c6110c8e1806100de004c00d936f08f2017c81b87930ea2008c7fc8024802701342218061002a2ee4031400b800200540268063008a149c005844300c24dbc5dc801a8017002c041803f00be02342f78068801700fc01585e900d100060058083000201d400a801f0026006a00fc08300c6013422380d309f6007c02f804d00d2110c0308479207e1e5c3d28499093611a4035852521c5007e026800100ea048402380d3007e017400f806f01021a8c05a87cb00d601ec8ce8e810171002e00a8063009a00bc02f80d30052011c01f800b00ea048401691b100ba007c38d806f01021d2c05a919d00d5002e026800b088e01a2014c0d3002a018c27d818b009a006c0708029002601d400580690062048c037922900f61134864806080630134019813d035e23fc01f85250bfe01aa009c063009a4a14009402f805e01d42be85b1002a018c0c584fb01a600c400d80e1006a048c037915b245200fc04280e9049248944864035805200cc0d785fb007d00ce031818b0102060404480990cf623c4482873b1c66051c25f872f0e8e01bc48380af070e0672018c04d216e3ba4221808102162b14030402f802a00ac034802d0242018c02680730e2a1e4481f80128057111c0264027888a0132011c541004640bc012c5eb00d5008e1478a3d00f5006600c8001010500562228096801b07ec006801504f1007e0ac805880370bdc2248066802b005402b40118bc6017a003ce6d000a000c00d8009000e0044129835b022e000c0dd800108a63edc88981f304c607b425382112281006e0188007060e004400180010096050c2298f412226006c15b81c504da39443b1875303a20864559838a803709f419185d7044d) (ReplayFast.packedGroup 0 0xb00220024000800b0032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33017 : (runProg 6 (evenMask 217) (s33017,get4 s33017 0) p33017).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H4 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1049 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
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
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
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
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [58] 0 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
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
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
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
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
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
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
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
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h21 h34 h36 h38 h44 h56 h72 h74 h85 h98 h103 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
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
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s33017 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z3979 u8 8) u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u27 Z954 27),Z5636,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1649,(R (R Z6998 u34 34) u98 98),Z1649,Z1649⟩,⟨(R u56 Z2875 56),Z7784,(R u56 Z2875 56),(R u56 Z2875 56)⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R (R Z4804 u8 8) u72 72),(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨Z1111,Z6114,Z1111,Z1111⟩,⟨(R Z2220 u108 108),Z7141,(R Z2220 u108 108),(R Z2220 u108 108)⟩,Z3172⟩,⟨⟨(R Z665 u69 69),Z4918,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z6561 u34 34) u98 98),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2445,Z7430,Z2445,Z2445⟩,Z3325⟩,⟨⟨Z772,Z5177,Z772,Z772⟩,⟨Z1510,(R (R Z6843 u34 34) u98 98),Z1510,Z1510⟩,⟨Z2649,(R (R Z7644 u34 34) u98 98),Z2649,Z2649⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4736 u8 8) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1008,Z5751,Z1008,Z1008⟩,⟨Z1799,Z7027,Z1799,Z1799⟩,⟨(R u121 Z2940 121),Z7851,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4832 u8 8) u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1143 u85 85),Z6270,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u37 Z2281 37),Z7318,(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3203⟩,⟨⟨(R u10 Z682 10),Z4972,(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R u91 Z1382 91),Z6688,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2470,Z7455,Z2470,Z2470⟩,Z3382⟩,⟨⟨(R Z803 u8 8),(R Z5363 u36 36),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1534,Z6879,Z1534,Z1534⟩,⟨(R Z2695 u120 120),Z7675,(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4761 u8 8) u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1033,Z5822,Z1033,Z1033⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39),Z7065,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39)⟩,(R u121 Z2976 121)⟩,⟨⟨(R u91 Z541 91),(R (R (R Z4859 u8 8) u36 36) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1183,Z6370,Z1183,Z1183⟩,⟨(R (R Z2376 u102 102) u109 109),(R (R Z7358 u34 34) u98 98),(R (R Z2376 u102 102) u109 109),(R (R Z2376 u102 102) u109 109)⟩,Z3262⟩,⟨⟨Z711,(R Z5078 u36 36),Z711,Z711⟩,⟨(R u27 Z1403 27),Z6768,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2541,Z7503,Z2541,Z2541⟩,Z3449⟩,⟨⟨(R Z829 u72 72),Z5432,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u27 Z1558 27),Z6928,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R (R Z2801 u117 117) u120 120),(R (R Z7733 u34 34) u98 98),(R (R Z2801 u117 117) u120 120),(R (R Z2801 u117 117) u120 120)⟩,Z3749⟩⟩,⟨⟨⟨Z182,(R (R Z4784 u8 8) u72 72),Z182,Z182⟩,⟨(R u21 (R Z1068 u5 5) 21),Z6030,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u121 Z2093 121),Z7109,(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z3074⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R (R Z4887 u8 8) u72 72),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨Z1229,(R (R Z6539 u34 34) u98 98),Z1229,Z1229⟩,⟨(R Z2407 u39 39),Z7394,(R Z2407 u39 39),(R Z2407 u39 39)⟩,(R u56 Z3284 56)⟩,⟨⟨Z733,(R Z5117 u36 36),Z733,Z733⟩,⟨Z1476,Z6800,Z1476,Z1476⟩,⟨(R Z2593 u98 98),(R (R Z7529 u34 34) u98 98),(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3519⟩,⟨⟨Z921,Z5479,Z921,Z921⟩,⟨Z1606,Z6973,Z1606,Z1606⟩,⟨(R (R Z2854 u117 117) u120 120),(R (R Z7757 u34 34) u98 98),(R (R Z2854 u117 117) u120 120),(R (R Z2854 u117 117) u120 120)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4155,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z977 91),(R Z5667 u36 36),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1653,Z7005,Z1653,Z1653⟩,⟨(R u56 Z2879 56),Z7806,(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),(R (R Z4811 u8 8) u72 72),(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨Z1115,(R (R Z6130 u34 34) u98 98),Z1115,Z1115⟩,⟨(R u44 Z2226 44),Z7149,(R u44 Z2226 44),(R u44 Z2226 44)⟩,Z3180⟩,⟨⟨(R (R Z670 u69 69) u109 109),Z4938,(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨Z1329,(R (R Z6566 u34 34) u98 98),Z1329,Z1329⟩,⟨Z2449,Z7438,Z2449,Z2449⟩,Z3341⟩,⟨⟨Z776,Z5201,Z776,Z776⟩,⟨Z1514,(R (R Z6847 u34 34) u98 98),Z1514,Z1514⟩,⟨(R u56 Z2658 56),(R (R Z7649 u34 34) u98 98),(R u56 Z2658 56),(R u56 Z2658 56)⟩,Z3603⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R (R Z4742 u8 8) u72 72),(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z1018,(R Z5756 u36 36),Z1018,Z1018⟩,⟨Z1851,Z7031,Z1851,Z1851⟩,(R u121 Z2944 121)⟩,⟨⟨(R u10 Z472 10),(R (R Z4840 u8 8) u72 72),(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u21 Z1151 21),(R (R Z6309 u34 34) u98 98),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z2329,Z7337,Z2329,Z2329⟩,Z3208⟩,⟨⟨Z686,Z4985,Z686,Z686⟩,⟨(R u91 Z1387 91),Z6719,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2477,Z7463,Z2477,Z2477⟩,Z3390⟩,⟨⟨Z809,(R Z5377 u36 36),Z809,Z809⟩,⟨Z1539,Z6887,Z1539,Z1539⟩,⟨(R u37 Z2703 37),(R (R Z7688 u34 34) u98 98),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4767 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1038,Z5958,Z1038,Z1038⟩,⟨(R u103 (R u101 Z1988 101) 103),Z7074,(R u103 (R u101 Z1988 101) 103),(R u103 (R u101 Z1988 101) 103)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u91 Z557 91),(R (R (R Z4863 u8 8) u36 36) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1199,(R (R Z6453 u34 34) u98 98),Z1199,Z1199⟩,⟨(R (R Z2380 u102 102) u109 109),Z7362,(R (R Z2380 u102 102) u109 109),(R (R Z2380 u102 102) u109 109)⟩,(R u56 Z3266 56)⟩,⟨⟨(R Z719 u74 74),Z5089,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u91 Z1424 91),Z6775,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2563,Z7509,Z2563,Z2563⟩,Z3470⟩,⟨⟨(R u65 Z859 65),Z5443,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1571 27),(R (R Z6936 u34 34) u98 98),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R (R Z2805 u102 102) u120 120),(R (R Z7738 u34 34) u98 98),(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩,Z3754⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R (R Z4789 u8 8) u36 36) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u21 Z1098 21),(R (R Z6061 u34 34) u98 98),(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z2117,Z7124,Z2117,Z2117⟩,(R Z3099 u108 108)⟩,⟨⟨(R (R Z617 u74 74) u108 108),(R (R Z4895 u8 8) u72 72),(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R Z1249 u120 120),(R (R Z6547 u34 34) u98 98),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u103 Z2425 103),Z7400,(R u103 Z2425 103),(R u103 Z2425 103)⟩,Z3303⟩,⟨⟨Z751,Z5127,Z751,Z751⟩,⟨(R Z1498 u85 85),(R (R Z6819 u34 34) u98 98),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2621,Z7534,Z2621,Z2621⟩,Z3539⟩,⟨⟨Z926,Z5513,Z926,Z926⟩,⟨Z1622,Z6978,Z1622,Z1622⟩,⟨(R u56 Z2863 56),(R (R Z7761 u34 34) u98 98),(R u56 Z2863 56),(R u56 Z2863 56)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4435,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z985,(R Z5708 u36 36),Z985,Z985⟩,⟨Z1657,Z7011,Z1657,Z1657⟩,⟨(R u121 Z2932 121),Z7814,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u103 Z346 103),(R (R (R Z4816 u8 8) u36 36) u72 72),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1135,Z6146,Z1135,Z1135⟩,⟨(R u44 Z2235 44),Z7170,(R u44 Z2235 44),(R u44 Z2235 44)⟩,Z3193⟩,⟨⟨Z674,Z4953,Z674,Z674⟩,⟨(R Z1356 u74 74),Z6582,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u44 Z2453 44),(R (R Z7445 u34 34) u98 98),(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3355⟩,⟨⟨Z781,(R Z5248 u36 36),Z781,Z781⟩,⟨Z1521,Z6859,Z1521,Z1521⟩,⟨Z2676,Z7654,Z2676,Z2676⟩,Z3642⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),(R (R Z4752 u8 8) u72 72),(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z1025,(R Z5765 u36 36),Z1025,Z1025⟩,⟨(R (R Z1866 u98 98) u108 108),Z7036,(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u10 Z481 10),(R (R Z4847 u8 8) u72 72),(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R u21 Z1162 21),Z6318,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z2348,(R (R Z7343 u34 34) u98 98),Z2348,Z2348⟩,Z3219⟩,⟨⟨(R u10 Z690 10),Z5003,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u91 Z1391 91),Z6732,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2485,Z7474,Z2485,Z2485⟩,Z3417⟩,⟨⟨Z816,Z5387,Z816,Z816⟩,⟨Z1546,Z6895,Z1546,Z1546⟩,⟨Z2753,(R (R Z7693 u34 34) u98 98),Z2753,Z2753⟩,Z3696⟩⟩,⟨⟨⟨Z139,(R (R Z4773 u8 8) u72 72),Z139,Z139⟩,⟨(R u21 Z1044 21),(R (R Z5989 u34 34) u98 98),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u103 (R u101 Z1998 101) 103),Z7084,(R u103 (R u101 Z1998 101) 103),(R u103 (R u101 Z1998 101) 103)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u10 Z576 10),(R (R Z4869 u8 8) u72 72),(R u10 Z576 10),(R u10 Z576 10)⟩,⟨Z1206,(R (R Z6496 u34 34) u98 98),Z1206,Z1206⟩,⟨Z2388,Z7372,Z2388,Z2388⟩,(R u56 Z3273 56)⟩,⟨⟨Z724,Z5095,Z724,Z724⟩,⟨(R u91 Z1428 91),Z6781,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2578,Z7516,Z2578,Z2578⟩,Z3489⟩,⟨⟨Z904,Z5462,Z904,Z904⟩,⟨(R u91 Z1586 91),Z6947,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u56 Z2810 56),(R (R Z7743 u34 34) u98 98),(R u56 Z2810 56),(R u56 Z2810 56)⟩,Z3764⟩⟩,⟨⟨⟨Z247,(R (R Z4796 u8 8) u72 72),Z247,Z247⟩,⟨(R u21 Z1102 21),Z6066,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R (R Z2166 u74 74) u108 108),(R (R Z7132 u34 34) u98 98),(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,(R Z3103 u108 108)⟩,⟨⟨Z628,Z4904,Z628,Z628⟩,⟨(R (R Z1253 u72 72) u120 120),(R (R Z6551 u34 34) u98 98),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z2437,Z7406,Z2437,Z2437⟩,(R Z3312 u120 120)⟩,⟨⟨Z755,(R Z5150 u36 36),Z755,Z755⟩,⟨Z1502,Z6826,Z1502,Z1502⟩,⟨Z2639,Z7552,Z2639,Z2639⟩,Z3564⟩,⟨⟨Z931,Z5591,Z931,Z931⟩,⟨Z1635,Z6983,Z1635,Z1635⟩,⟨(R u56 Z2867 56),(R (R Z7765 u34 34) u98 98),(R u56 Z2867 56),(R u56 Z2867 56)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4671,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1001,Z5735,Z1001,Z1001⟩,⟨(R (R Z1786 u36 36) u39 39),Z7023,(R (R Z1786 u36 36) u39 39),(R (R Z1786 u36 36) u39 39)⟩,⟨(R u121 Z2936 121),Z7838,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R (R Z4826 u8 8) u72 72),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1139,Z6238,Z1139,Z1139⟩,⟨(R u44 (R Z2245 u36 36) 44),Z7312,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,Z3198⟩,⟨⟨(R u10 Z678 10),Z4964,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u91 Z1378 91),Z6616,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2463,(R (R Z7450 u34 34) u98 98),Z2463,Z2463⟩,Z3375⟩,⟨⟨(R Z798 u8 8),Z5313,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1528,Z6872,Z1528,Z1528⟩,⟨Z2683,Z7662,Z2683,Z2683⟩,Z3649⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),(R (R Z4756 u8 8) u72 72),(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,⟨Z1029,(R Z5780 u36 36),Z1029,Z1029⟩,⟨(R (R Z1870 u98 98) u108 108),(R (R Z7058 u34 34) u98 98),(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u10 Z485 10),(R (R Z4853 u8 8) u72 72),(R u10 Z485 10),(R u10 Z485 10)⟩,⟨Z1173,(R (R Z6362 u34 34) u98 98),Z1173,Z1173⟩,⟨(R Z2354 u38 38),(R (R Z7353 u34 34) u98 98),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3246⟩,⟨⟨Z701,(R Z5018 u36 36),Z701,Z701⟩,⟨(R u27 Z1396 27),Z6740,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u57 Z2499 57),Z7479,(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3443⟩,⟨⟨(R Z825 u72 72),Z5403,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1550,Z6921,Z1550,Z1550⟩,⟨Z2771,Z7699,Z2771,Z2771⟩,Z3743⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R Z4778 u8 8) u72 72),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z6010,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨Z2011,Z7090,Z2011,Z2011⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u44 Z583 44),(R (R Z4882 u8 8) u72 72),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u56 Z1216 56),(R (R Z6535 u34 34) u98 98),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2401,Z7389,Z2401,Z2401⟩,(R u56 Z3278 56)⟩,⟨⟨Z728,Z5106,Z728,Z728⟩,⟨Z1447,Z6789,Z1447,Z1447⟩,⟨(R Z2588 u98 98),(R (R Z7525 u34 34) u98 98),(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3496⟩,⟨⟨Z913,(R Z5468 u36 36),Z913,Z913⟩,⟨(R u91 Z1596 91),Z6953,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2824,(R (R Z7747 u34 34) u98 98),Z2824,Z2824⟩,Z3811⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),(R (R Z4800 u8 8) u72 72),(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨Z1106,Z6093,Z1106,Z1106⟩,⟨(R u44 Z2175 44),(R (R Z7136 u34 34) u98 98),(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u121 Z3138 121)⟩,⟨⟨(R Z640 u5 5),(R Z4911 u36 36),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z6555 u34 34) u98 98),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u44 Z2441 44),Z7425,(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3317⟩,⟨⟨Z763,Z5158,Z763,Z763⟩,⟨Z1506,Z6837,Z1506,Z1506⟩,⟨Z2645,Z7560,Z2645,Z2645⟩,Z3575⟩,⟨⟨Z935,(R Z5608 u36 36),Z935,Z935⟩,⟨Z1643,(R (R Z6993 u34 34) u98 98),Z1643,Z1643⟩,⟨(R u56 Z2871 56),Z7770,(R u56 Z2871 56),(R u56 Z2871 56)⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4067,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z967 91),Z5637,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1650,(R (R Z6999 u34 34) u98 98),Z1650,Z1650⟩,⟨(R u56 Z2876 56),Z7790,(R u56 Z2876 56),(R u56 Z2876 56)⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),(R (R Z4806 u8 8) u72 72),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨Z1112,Z6121,Z1112,Z1112⟩,⟨(R Z2221 u108 108),Z7142,(R Z2221 u108 108),(R Z2221 u108 108)⟩,Z3173⟩,⟨⟨(R (R Z666 u69 69) u109 109),Z4922,(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨Z1307,(R (R Z6562 u34 34) u98 98),Z1307,Z1307⟩,⟨(R u44 Z2446 44),Z7431,(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3326⟩,⟨⟨Z773,Z5184,Z773,Z773⟩,⟨Z1511,(R (R Z6844 u34 34) u98 98),Z1511,Z1511⟩,⟨Z2651,(R (R Z7646 u34 34) u98 98),Z2651,Z2651⟩,Z3598⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R (R Z4737 u8 8) u72 72),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1011,(R Z5753 u36 36),Z1011,Z1011⟩,⟨(R u103 Z1808 103),Z7028,(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u121 Z2941 121)⟩,⟨⟨(R Z455 u74 74),(R (R Z4836 u8 8) u72 72),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R Z1145 u85 85),Z6276,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u37 Z2284 37),(R (R Z7333 u34 34) u98 98),(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3204⟩,⟨⟨(R u10 Z683 10),(R Z4981 u36 36),(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R u91 Z1383 91),Z6696,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2471,Z7457,Z2471,Z2471⟩,Z3384⟩,⟨⟨Z804,(R Z5373 u36 36),Z804,Z804⟩,⟨Z1535,Z6881,Z1535,Z1535⟩,⟨(R Z2696 u120 120),Z7676,(R Z2696 u120 120),(R Z2696 u120 120)⟩,Z3666⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4762 u8 8) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1034,Z5851,Z1034,Z1034⟩,⟨(R u103 (R u101 Z1985 101) 103),Z7070,(R u103 (R u101 Z1985 101) 103),(R u103 (R u101 Z1985 101) 103)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u91 Z544 91),(R (R (R Z4860 u8 8) u36 36) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1195 u85 85),Z6372,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R (R Z2377 u102 102) u109 109),(R (R Z7359 u34 34) u98 98),(R (R Z2377 u102 102) u109 109),(R (R Z2377 u102 102) u109 109)⟩,Z3263⟩,⟨⟨Z712,Z5079,Z712,Z712⟩,⟨(R u91 Z1421 91),(R (R Z6769 u34 34) u98 98),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2548,Z7504,Z2548,Z2548⟩,Z3463⟩,⟨⟨Z830,(R Z5433 u36 36),Z830,Z830⟩,⟨(R u27 Z1564 27),Z6930,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R (R (R Z2802 u102 102) u117 117) u120 120),(R (R Z7735 u34 34) u98 98),(R (R (R Z2802 u102 102) u117 117) u120 120),(R (R (R Z2802 u102 102) u117 117) u120 120)⟩,Z3750⟩⟩,⟨⟨⟨Z187,(R (R Z4785 u8 8) u72 72),Z187,Z187⟩,⟨Z1095,Z6038,Z1095,Z1095⟩,⟨(R u121 Z2100 121),Z7110,(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z3089⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R (R Z4888 u8 8) u72 72),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨Z1232,(R (R Z6540 u34 34) u98 98),Z1232,Z1232⟩,⟨(R u103 Z2416 103),Z7395,(R u103 Z2416 103),(R u103 Z2416 103)⟩,Z3291⟩,⟨⟨Z735,Z5118,Z735,Z735⟩,⟨Z1489,Z6801,Z1489,Z1489⟩,⟨Z2594,(R (R Z7530 u34 34) u98 98),Z2594,Z2594⟩,Z3521⟩,⟨⟨Z922,Z5487,Z922,Z922⟩,⟨Z1618,Z6974,Z1618,Z1618⟩,⟨(R u56 Z2860 56),(R (R Z7758 u34 34) u98 98),(R u56 Z2860 56),(R u56 Z2860 56)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4183,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z979 91),Z5674,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1654,Z7006,Z1654,Z1654⟩,⟨(R u57 Z2929 57),Z7807,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),(R (R Z4812 u8 8) u72 72),(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨Z1132,(R (R Z6131 u34 34) u98 98),Z1132,Z1132⟩,⟨(R u44 Z2229 44),Z7159,(R u44 Z2229 44),(R u44 Z2229 44)⟩,Z3181⟩,⟨⟨Z671,Z4943,Z671,Z671⟩,⟨Z1348,(R (R Z6568 u34 34) u98 98),Z1348,Z1348⟩,⟨Z2450,Z7440,Z2450,Z2450⟩,Z3351⟩,⟨⟨Z777,Z5208,Z777,Z777⟩,⟨Z1515,Z6853,Z1515,Z1515⟩,⟨(R u56 Z2660 56),(R (R Z7650 u34 34) u98 98),(R u56 Z2660 56),(R u56 Z2660 56)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4744 u8 8) u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1019,(R Z5758 u36 36),Z1019,Z1019⟩,⟨Z1854,Z7032,Z1854,Z1854⟩,(R u121 Z2945 121)⟩,⟨⟨(R u10 Z475 10),(R (R Z4842 u8 8) u72 72),(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u21 Z1152 21),(R (R Z6310 u34 34) u98 98),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z2341,Z7338,Z2341,Z2341⟩,Z3209⟩,⟨⟨Z687,(R Z4992 u36 36),Z687,Z687⟩,⟨(R u91 Z1388 91),(R (R Z6721 u34 34) u98 98),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2481,Z7464,Z2481,Z2481⟩,Z3412⟩,⟨⟨Z810,(R Z5379 u36 36),Z810,Z810⟩,⟨Z1540,Z6889,Z1540,Z1540⟩,⟨(R u37 Z2708 37),(R (R Z7689 u34 34) u98 98),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4769 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1040,Z5966,Z1040,Z1040⟩,⟨(R u103 (R u101 Z1995 101) 103),Z7076,(R u103 (R u101 Z1995 101) 103),(R u103 (R u101 Z1995 101) 103)⟩,(R u121 Z2981 121)⟩,⟨⟨Z560,(R (R (R Z4865 u8 8) u36 36) u72 72),Z560,Z560⟩,⟨(R Z1200 u85 85),(R (R Z6454 u34 34) u98 98),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2382,Z7365,Z2382,Z2382⟩,Z3268⟩,⟨⟨(R Z720 u74 74),Z5090,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u91 Z1425 91),Z6776,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2568,Z7510,Z2568,Z2568⟩,Z3472⟩,⟨⟨(R u65 Z866 65),(R Z5444 u36 36),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1580 91),Z6938,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2806,(R (R Z7739 u34 34) u98 98),Z2806,Z2806⟩,Z3756⟩⟩,⟨⟨⟨Z191,(R (R Z4792 u8 8) u72 72),Z191,Z191⟩,⟨(R u21 Z1099 21),(R (R Z6062 u34 34) u98 98),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u44 (R u10 Z2130 10) 44),(R (R Z7128 u34 34) u98 98),(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,Z3100⟩,⟨⟨Z618,(R (R Z4901 u8 8) u72 72),Z618,Z618⟩,⟨(R (R Z1250 u72 72) u120 120),(R (R Z6548 u34 34) u98 98),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R Z2431 u109 109),(R (R Z7401 u34 34) u98 98),(R Z2431 u109 109),(R Z2431 u109 109)⟩,Z3306⟩,⟨⟨Z752,(R Z5128 u36 36),Z752,Z752⟩,⟨(R Z1499 u85 85),Z6820,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2623,Z7540,Z2623,Z2623⟩,Z3545⟩,⟨⟨Z927,Z5515,Z927,Z927⟩,⟨Z1626,Z6979,Z1626,Z1626⟩,⟨(R u56 Z2864 56),(R (R Z7762 u34 34) u98 98),(R u56 Z2864 56),(R u56 Z2864 56)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4527,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z989,Z5718,Z989,Z989⟩,⟨Z1658,Z7014,Z1658,Z1658⟩,⟨(R u121 Z2933 121),Z7815,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),(R (R Z4817 u8 8) u72 72),(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨Z1136,Z6154,Z1136,Z1136⟩,⟨(R u44 Z2236 44),(R (R Z7297 u34 34) u98 98),(R u44 Z2236 44),(R u44 Z2236 44)⟩,Z3195⟩,⟨⟨Z675,(R Z4956 u36 36),Z675,Z675⟩,⟨(R Z1357 u74 74),Z6588,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u44 Z2454 44),(R (R Z7447 u34 34) u98 98),(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3359⟩,⟨⟨Z783,(R Z5272 u36 36),Z783,Z783⟩,⟨Z1525,Z6861,Z1525,Z1525⟩,⟨Z2677,Z7655,Z2677,Z2677⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4753 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1026,(R Z5769 u36 36),Z1026,Z1026⟩,⟨(R Z1867 u98 98),Z7054,(R Z1867 u98 98),(R Z1867 u98 98)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u10 Z482 10),(R (R (R Z4849 u8 8) u36 36) u72 72),(R u10 Z482 10),(R u10 Z482 10)⟩,⟨(R u21 Z1163 21),Z6338,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R Z2350 u38 38),Z7347,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3233⟩,⟨⟨Z691,(R Z5012 u36 36),Z691,Z691⟩,⟨(R u91 Z1392 91),Z6733,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2486 u108 108),Z7475,(R Z2486 u108 108),(R Z2486 u108 108)⟩,Z3418⟩,⟨⟨Z819,Z5390,Z819,Z819⟩,⟨Z1547,Z6896,Z1547,Z1547⟩,⟨(R u56 Z2755 56),(R (R Z7694 u34 34) u98 98),(R u56 Z2755 56),(R u56 Z2755 56)⟩,Z3727⟩⟩,⟨⟨⟨Z141,(R (R (R Z4774 u8 8) u36 36) u72 72),Z141,Z141⟩,⟨(R u21 Z1047 21),(R (R Z5990 u34 34) u98 98),(R u21 Z1047 21),(R u21 Z1047 21)⟩,⟨(R u103 (R u101 Z1999 101) 103),(R (R Z7085 u34 34) u98 98),(R u103 (R u101 Z1999 101) 103),(R u103 (R u101 Z1999 101) 103)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u44 (R u10 Z578 10) 44),(R (R Z4870 u8 8) u72 72),(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨(R u56 Z1208 56),Z6498,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2389,Z7375,Z2389,Z2389⟩,(R u56 Z3275 56)⟩,⟨⟨Z725,Z5100,Z725,Z725⟩,⟨(R u91 Z1429 91),(R (R Z6783 u34 34) u98 98),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2580,Z7520,Z2580,Z2580⟩,Z3491⟩,⟨⟨Z906,(R Z5464 u36 36),Z906,Z906⟩,⟨(R u91 Z1590 91),(R (R Z6949 u34 34) u98 98),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u56 Z2811 56),(R (R Z7744 u34 34) u98 98),(R u56 Z2811 56),(R u56 Z2811 56)⟩,Z3776⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R (R Z4797 u8 8) u72 72),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1103 21),Z6078,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R Z7133 u34 34) u98 98),(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,(R u57 Z3106 57)⟩,⟨⟨Z634,Z4907,Z634,Z634⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z6552 u34 34) u98 98),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2438,Z7407,Z2438,Z2438⟩,(R Z3314 u120 120)⟩,⟨⟨Z758,(R Z5154 u36 36),Z758,Z758⟩,⟨Z1503,(R (R Z6829 u34 34) u98 98),Z1503,Z1503⟩,⟨Z2641,Z7554,Z2641,Z2641⟩,Z3570⟩,⟨⟨Z932,Z5596,Z932,Z932⟩,⟨Z1640,Z6986,Z1640,Z1640⟩,⟨(R u56 Z2868 56),(R (R Z7766 u34 34) u98 98),(R u56 Z2868 56),(R u56 Z2868 56)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4733 u8 8) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1002,Z5736,Z1002,Z1002⟩,⟨(R (R Z1787 u36 36) u39 39),Z7024,(R (R Z1787 u36 36) u39 39),(R (R Z1787 u36 36) u39 39)⟩,⟨(R u121 Z2937 121),Z7840,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),(R (R Z4827 u8 8) u72 72),(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨Z1140,Z6250,Z1140,Z1140⟩,⟨(R u44 (R Z2248 u36 36) 44),Z7314,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,Z3199⟩,⟨⟨Z679,Z4965,Z679,Z679⟩,⟨(R u91 Z1379 91),Z6618,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2464,(R (R Z7451 u34 34) u98 98),Z2464,Z2464⟩,Z3376⟩,⟨⟨(R Z799 u8 8),(R Z5317 u36 36),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1529,Z6875,Z1529,Z1529⟩,⟨Z2687,Z7663,Z2687,Z2687⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4757 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1030,Z5796,Z1030,Z1030⟩,⟨(R u37 Z1882 37),Z7059,(R u37 Z1882 37),(R u37 Z1882 37)⟩,(R u121 Z2973 121)⟩,⟨⟨(R u27 Z518 27),(R (R Z4856 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1180,(R (R Z6363 u34 34) u98 98),Z1180,Z1180⟩,⟨(R Z2355 u38 38),(R (R Z7354 u34 34) u98 98),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3258⟩,⟨⟨Z705,(R Z5019 u36 36),Z705,Z705⟩,⟨(R u27 Z1398 27),Z6743,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u121 Z2516 121),Z7481,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3445⟩,⟨⟨Z826,Z5405,Z826,Z826⟩,⟨Z1551,(R (R Z6922 u34 34) u98 98),Z1551,Z1551⟩,⟨(R Z2778 u38 38),Z7701,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3745⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4781 u8 8) u72 72),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z6018,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39),Z7092,(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z596,(R (R Z4883 u8 8) u72 72),Z596,Z596⟩,⟨(R u56 Z1219 56),(R (R Z6536 u34 34) u98 98),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R Z2403 u39 39),Z7390,(R Z2403 u39 39),(R Z2403 u39 39)⟩,(R u56 Z3279 56)⟩,⟨⟨Z729,Z5107,Z729,Z729⟩,⟨(R u21 Z1455 21),Z6794,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R Z2590 u98 98),(R (R Z7526 u34 34) u98 98),(R Z2590 u98 98),(R Z2590 u98 98)⟩,Z3508⟩,⟨⟨Z914,(R Z5470 u36 36),Z914,Z914⟩,⟨(R u91 Z1597 91),Z6956,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2832 u39 39),(R (R Z7754 u34 34) u98 98),(R Z2832 u39 39),(R Z2832 u39 39)⟩,Z3817⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z4801 u8 8) u72 72),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1107,Z6094,Z1107,Z1107⟩,⟨Z2207,Z7137,Z2207,Z2207⟩,(R u121 Z3144 121)⟩,⟨⟨(R Z642 u5 5),Z4912,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z6556 u34 34) u98 98),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 Z2442 44),Z7426,(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3319⟩,⟨⟨Z764,Z5162,Z764,Z764⟩,⟨Z1507,(R (R Z6839 u34 34) u98 98),Z1507,Z1507⟩,⟨Z2646,Z7566,Z2646,Z2646⟩,Z3579⟩,⟨⟨(R u27 Z941 27),(R Z5610 u36 36),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1646,(R (R Z6995 u34 34) u98 98),Z1646,Z1646⟩,⟨(R u56 Z2872 56),Z7771,(R u56 Z2872 56),(R u56 Z2872 56)⟩,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4131,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u91 Z971 91),Z5656,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1651,(R (R Z7000 u34 34) u98 98),Z1651,Z1651⟩,⟨(R u56 Z2877 56),Z7793,(R u56 Z2877 56),(R u56 Z2877 56)⟩⟩,⟨⟨Z300,(R (R Z4807 u8 8) u72 72),Z300,Z300⟩,⟨Z1113,Z6123,Z1113,Z1113⟩,⟨Z2222,Z7147,Z2222,Z2222⟩,Z3174⟩,⟨⟨(R (R Z668 u69 69) u109 109),Z4930,(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨(R u10 Z1319 10),(R (R Z6563 u34 34) u98 98),(R u10 Z1319 10),(R u10 Z1319 10)⟩,⟨(R u44 Z2447 44),Z7432,(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3327⟩,⟨⟨Z774,Z5190,Z774,Z774⟩,⟨Z1512,(R (R Z6845 u34 34) u98 98),Z1512,Z1512⟩,⟨(R u56 Z2652 56),(R (R Z7647 u34 34) u98 98),(R u56 Z2652 56),(R u56 Z2652 56)⟩,Z3599⟩⟩,⟨⟨⟨Z35,(R (R Z4740 u8 8) u72 72),Z35,Z35⟩,⟨Z1014,(R Z5754 u36 36),Z1014,Z1014⟩,⟨(R Z1815 u97 97),Z7029,(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u10 Z460 10),(R (R Z4838 u8 8) u72 72),(R u10 Z460 10),(R u10 Z460 10)⟩,⟨(R Z1146 u85 85),Z6282,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u37 Z2285 37),Z7334,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3206⟩,⟨⟨(R u10 Z684 10),Z4982,(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R u91 Z1384 91),Z6700,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2475,Z7458,Z2475,Z2475⟩,Z3385⟩,⟨⟨Z806,(R Z5375 u36 36),Z806,Z806⟩,⟨Z1537,Z6882,Z1537,Z1537⟩,⟨(R Z2698 u120 120),Z7680,(R Z2698 u120 120),(R Z2698 u120 120)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4765 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1035,Z5854,Z1035,Z1035⟩,⟨(R u103 (R u101 Z1986 101) 103),(R (R Z7072 u34 34) u98 98),(R u103 (R u101 Z1986 101) 103),(R u103 (R u101 Z1986 101) 103)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u91 Z548 91),(R (R (R Z4861 u8 8) u36 36) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1197 u85 85),Z6378,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R Z2378 u109 109),(R (R Z7360 u34 34) u98 98),(R Z2378 u109 109),(R Z2378 u109 109)⟩,Z3264⟩,⟨⟨Z713,Z5083,Z713,Z713⟩,⟨(R u91 Z1422 91),Z6771,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2554,Z7506,Z2554,Z2554⟩,Z3465⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z5434,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u27 Z1565 27),Z6931,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R (R (R Z2803 u102 102) u117 117) u120 120),(R (R Z7736 u34 34) u98 98),(R (R (R Z2803 u102 102) u117 117) u120 120),(R (R (R Z2803 u102 102) u117 117) u120 120)⟩,Z3752⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z4786 u8 8) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u21 Z1096 21),Z6040,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u121 Z2106 121),Z7116,(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3093⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R (R Z4889 u8 8) u72 72),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1238,(R (R Z6545 u34 34) u98 98),Z1238,Z1238⟩,⟨(R u103 Z2417 103),Z7397,(R u103 Z2417 103),(R u103 Z2417 103)⟩,Z3294⟩,⟨⟨Z739,Z5119,Z739,Z739⟩,⟨(R Z1494 u85 85),Z6803,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2600,Z7531,Z2600,Z2600⟩,Z3524⟩,⟨⟨Z924,Z5492,Z924,Z924⟩,⟨Z1620,Z6976,Z1620,Z1620⟩,⟨(R u56 Z2861 56),(R (R Z7759 u34 34) u98 98),(R u56 Z2861 56),(R u56 Z2861 56)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4327,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u91 Z980 91),Z5677,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1655,Z7008,Z1655,Z1655⟩,⟨(R u121 Z2930 121),Z7808,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),(R (R Z4813 u8 8) u72 72),(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨Z1133,(R (R Z6132 u34 34) u98 98),Z1133,Z1133⟩,⟨(R u44 Z2230 44),Z7160,(R u44 Z2230 44),(R u44 Z2230 44)⟩,Z3186⟩,⟨⟨(R u10 Z672 10),Z4946,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R Z1354 u74 74),Z6570,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2451,Z7442,Z2451,Z2451⟩,Z3352⟩,⟨⟨Z778,Z5215,Z778,Z778⟩,⟨Z1517,Z6857,Z1517,Z1517⟩,⟨Z2662,(R (R Z7651 u34 34) u98 98),Z2662,Z2662⟩,Z3616⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),(R (R Z4745 u8 8) u72 72),(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z1021,(R Z5760 u36 36),Z1021,Z1021⟩,⟨Z1863,Z7034,Z1863,Z1863⟩,Z2946⟩,⟨⟨(R u10 Z478 10),(R (R Z4843 u8 8) u72 72),(R u10 Z478 10),(R u10 Z478 10)⟩,⟨Z1158,(R (R Z6312 u34 34) u98 98),Z1158,Z1158⟩,⟨Z2342,Z7340,Z2342,Z2342⟩,Z3210⟩,⟨⟨(R u10 Z688 10),Z4993,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u91 Z1389 91),Z6723,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2482 u108 108),Z7465,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3413⟩,⟨⟨Z813,Z5382,Z813,Z813⟩,⟨Z1542,(R (R Z6891 u34 34) u98 98),Z1542,Z1542⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z7691 u34 34) u98 98),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4770 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1041,Z5982,Z1041,Z1041⟩,⟨(R u103 (R u101 Z1996 101) 103),Z7080,(R u103 (R u101 Z1996 101) 103),(R u103 (R u101 Z1996 101) 103)⟩,(R u121 Z2982 121)⟩,⟨⟨Z565,(R (R (R Z4866 u8 8) u36 36) u72 72),Z565,Z565⟩,⟨Z1201,(R (R Z6455 u34 34) u98 98),Z1201,Z1201⟩,⟨Z2383,Z7366,Z2383,Z2383⟩,(R u56 Z3269 56)⟩,⟨⟨(R Z722 u74 74),Z5091,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u91 Z1426 91),Z6777,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2571,(R (R Z7512 u34 34) u98 98),Z2571,Z2571⟩,Z3475⟩,⟨⟨Z883,Z5452,Z883,Z883⟩,⟨(R u91 Z1584 91),Z6940,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u56 Z2807 56),(R (R Z7740 u34 34) u98 98),(R u56 Z2807 56),(R u56 Z2807 56)⟩,Z3757⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R Z4793 u8 8) u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u21 Z1100 21),(R (R Z6063 u34 34) u98 98),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R (R Z2164 u98 98) u108 108),(R (R Z7129 u34 34) u98 98),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,(R Z3101 u108 108)⟩,⟨⟨Z621,(R (R Z4902 u8 8) u72 72),Z621,Z621⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R Z6549 u34 34) u98 98),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2435,Z7402,Z2435,Z2435⟩,Z3309⟩,⟨⟨Z753,Z5139,Z753,Z753⟩,⟨Z1500,Z6821,Z1500,Z1500⟩,⟨Z2627,Z7541,Z2627,Z2627⟩,Z3546⟩,⟨⟨Z929,Z5552,Z929,Z929⟩,⟨Z1631,Z6980,Z1631,Z1631⟩,⟨(R u56 Z2865 56),(R (R Z7763 u34 34) u98 98),(R u56 Z2865 56),(R u56 Z2865 56)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4563 u36 36),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z992,Z5723,Z992,Z992⟩,⟨(R u37 (R u1 Z1672 1) 37),Z7015,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u121 Z2934 121),Z7833,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z406,(R (R Z4818 u8 8) u72 72),Z406,Z406⟩,⟨Z1137,Z6158,Z1137,Z1137⟩,⟨(R u44 Z2242 44),Z7303,(R u44 Z2242 44),(R u44 Z2242 44)⟩,Z3196⟩,⟨⟨(R u10 Z676 10),Z4957,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R Z1358 u74 74),Z6590,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2455,(R (R Z7448 u34 34) u98 98),Z2455,Z2455⟩,Z3372⟩,⟨⟨Z784,Z5282,Z784,Z784⟩,⟨Z1526,Z6862,Z1526,Z1526⟩,⟨Z2681,Z7656,Z2681,Z2681⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4754 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1027,(R Z5771 u36 36),Z1027,Z1027⟩,⟨(R (R Z1868 u98 98) u108 108),Z7056,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,(R u57 Z2952 57)⟩,⟨⟨(R u10 Z483 10),(R (R Z4850 u8 8) u72 72),(R u10 Z483 10),(R u10 Z483 10)⟩,⟨(R u21 Z1164 21),Z6358,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R Z2351 u38 38),Z7349,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3239⟩,⟨⟨Z699,(R Z5013 u36 36),Z699,Z699⟩,⟨(R u91 Z1393 91),(R (R Z6738 u34 34) u98 98),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2487 u108 108),Z7476,(R Z2487 u108 108),(R Z2487 u108 108)⟩,Z3420⟩,⟨⟨Z822,Z5394,Z822,Z822⟩,⟨Z1548,Z6897,Z1548,Z1548⟩,⟨(R u56 Z2764 56),(R (R Z7695 u34 34) u98 98),(R u56 Z2764 56),(R u56 Z2764 56)⟩,Z3729⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z4776 u8 8) u72 72),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u21 Z1049 21),(R (R Z5992 u34 34) u98 98),(R u21 Z1049 21),(R u21 Z1049 21)⟩,⟨(R u103 (R u101 Z2000 101) 103),Z7087,(R u103 (R u101 Z2000 101) 103),(R u103 (R u101 Z2000 101) 103)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u44 (R u10 Z580 10) 44),(R (R Z4874 u8 8) u72 72),(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨(R u56 Z1210 56),(R (R Z6533 u34 34) u98 98),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2392,Z7385,Z2392,Z2392⟩,Z3276⟩,⟨⟨Z726,Z5101,Z726,Z726⟩,⟨(R u91 Z1430 91),Z6784,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2582,(R (R Z7522 u34 34) u98 98),Z2582,Z2582⟩,Z3493⟩,⟨⟨Z908,(R Z5465 u36 36),Z908,Z908⟩,⟨(R u91 Z1591 91),Z6950,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u56 Z2813 56),(R (R Z7745 u34 34) u98 98),(R u56 Z2813 56),(R u56 Z2813 56)⟩,Z3786⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R (R Z4798 u8 8) u72 72),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1104 21),Z6082,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R (R Z2168 u74 74) u98 98),(R (R Z7134 u34 34) u98 98),(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,(R u57 Z3112 57)⟩,⟨⟨Z637,Z4908,Z637,Z637⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z6553 u34 34) u98 98),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2439,Z7409,Z2439,Z2439⟩,(R Z3315 u120 120)⟩,⟨⟨Z760,(R Z5155 u36 36),Z760,Z760⟩,⟨Z1504,Z6833,Z1504,Z1504⟩,⟨Z2642,Z7555,Z2642,Z2642⟩,Z3572⟩,⟨⟨Z933,Z5601,Z933,Z933⟩,⟨Z1641,Z6988,Z1641,Z1641⟩,⟨(R u56 Z2869 56),(R (R Z7767 u34 34) u98 98),(R u56 Z2869 56),(R u56 Z2869 56)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4734 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1003,Z5737,Z1003,Z1003⟩,⟨(R (R Z1788 u36 36) u39 39),Z7025,(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,⟨(R u121 Z2938 121),Z7846,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z443 65),(R (R (R Z4828 u8 8) u36 36) u72 72),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1141,(R (R Z6254 u34 34) u98 98),Z1141,Z1141⟩,⟨(R u44 (R Z2249 u36 36) 44),Z7315,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,Z3200⟩,⟨⟨Z680,Z4968,Z680,Z680⟩,⟨(R u91 Z1380 91),Z6662,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2465,(R (R Z7452 u34 34) u98 98),Z2465,Z2465⟩,Z3378⟩,⟨⟨Z800,(R Z5342 u36 36),Z800,Z800⟩,⟨Z1530,Z6876,Z1530,Z1530⟩,⟨Z2688,Z7665,Z2688,Z2688⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z4758 u8 8) u36 36) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1031,Z5799,Z1031,Z1031⟩,⟨(R u37 Z1883 37),Z7060,(R u37 Z1883 37),(R u37 Z1883 37)⟩,(R u121 Z2974 121)⟩,⟨⟨(R u27 Z522 27),(R (R Z4857 u8 8) u72 72),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1181,(R (R Z6364 u34 34) u98 98),Z1181,Z1181⟩,⟨Z2367,(R (R Z7356 u34 34) u98 98),Z2367,Z2367⟩,Z3259⟩,⟨⟨Z706,Z5022,Z706,Z706⟩,⟨(R u27 Z1399 27),Z6745,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u121 Z2529 121),Z7486,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3446⟩,⟨⟨(R Z827 u72 72),Z5409,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1552,Z6926,Z1552,Z1552⟩,⟨Z2797,Z7719,Z2797,Z2797⟩,Z3746⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R (R Z4782 u8 8) u72 72),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z6020,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u103 Z2042 103),Z7093,(R u103 Z2042 103),(R u103 Z2042 103)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z608,(R (R Z4884 u8 8) u72 72),Z608,Z608⟩,⟨(R Z1222 u8 8),(R (R Z6537 u34 34) u98 98),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R Z2404 u39 39),Z7391,(R Z2404 u39 39),(R Z2404 u39 39)⟩,(R u56 Z3281 56)⟩,⟨⟨Z731,Z5115,Z731,Z731⟩,⟨(R u21 Z1456 21),(R (R Z6796 u34 34) u98 98),(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨(R Z2591 u98 98),(R (R Z7527 u34 34) u98 98),(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3510⟩,⟨⟨Z918,Z5474,Z918,Z918⟩,⟨(R u91 Z1598 91),Z6957,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u103 Z2849 103),(R (R Z7755 u34 34) u98 98),(R u103 Z2849 103),(R u103 Z2849 103)⟩,Z3823⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R (R Z4802 u8 8) u72 72),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨Z1108,Z6095,Z1108,Z1108⟩,⟨(R Z2217 u108 108),Z7139,(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R (R Z3155 u109 109) u117 117)⟩,⟨⟨(R Z643 u5 5),Z4913,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z6558 u34 34) u98 98),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2443,Z7428,Z2443,Z2443⟩,Z3321⟩,⟨⟨Z765,Z5165,Z765,Z765⟩,⟨Z1508,(R (R Z6840 u34 34) u98 98),Z1508,Z1508⟩,⟨Z2647,(R (R Z7633 u34 34) u98 98),Z2647,Z2647⟩,Z3589⟩,⟨⟨(R u27 Z945 27),(R Z5612 u36 36),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1647,(R (R Z6996 u34 34) u98 98),Z1647,Z1647⟩,⟨(R u56 Z2873 56),Z7772,(R u56 Z2873 56),(R u56 Z2873 56)⟩,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4139,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u91 Z973 91),Z5661,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1652,Z7001,Z1652,Z1652⟩,⟨(R u56 Z2878 56),Z7803,(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨Z317,(R (R Z4810 u8 8) u72 72),Z317,Z317⟩,⟨Z1114,(R (R Z6129 u34 34) u98 98),Z1114,Z1114⟩,⟨(R u44 Z2224 44),Z7148,(R u44 Z2224 44),(R u44 Z2224 44)⟩,Z3178⟩,⟨⟨(R (R Z669 u69 69) u109 109),Z4935,(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨(R u10 Z1324 10),(R (R Z6564 u34 34) u98 98),(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u44 Z2448 44),(R (R Z7434 u34 34) u98 98),(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3339⟩,⟨⟨Z775,Z5199,Z775,Z775⟩,⟨Z1513,(R (R Z6846 u34 34) u98 98),Z1513,Z1513⟩,⟨(R u56 Z2654 56),(R (R Z7648 u34 34) u98 98),(R u56 Z2654 56),(R u56 Z2654 56)⟩,Z3602⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4741 u8 8) u36 36) u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1016,(R Z5755 u36 36),Z1016,Z1016⟩,⟨Z1850,Z7030,Z1850,Z1850⟩,(R u121 Z2943 121)⟩,⟨⟨(R u10 Z462 10),(R (R (R Z4839 u8 8) u36 36) u72 72),(R u10 Z462 10),(R u10 Z462 10)⟩,⟨Z1148,Z6294,Z1148,Z1148⟩,⟨(R u37 Z2291 37),Z7335,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3207⟩,⟨⟨Z685,Z4983,Z685,Z685⟩,⟨(R u91 Z1385 91),Z6713,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2476,Z7462,Z2476,Z2476⟩,Z3386⟩,⟨⟨Z807,(R Z5376 u36 36),Z807,Z807⟩,⟨Z1538,Z6883,Z1538,Z1538⟩,⟨(R Z2699 u120 120),Z7683,(R Z2699 u120 120),(R Z2699 u120 120)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4766 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1036,Z5872,Z1036,Z1036⟩,⟨(R u103 (R u101 Z1987 101) 103),Z7073,(R u103 (R u101 Z1987 101) 103),(R u103 (R u101 Z1987 101) 103)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u91 Z554 91),(R (R (R Z4862 u8 8) u36 36) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1198 u85 85),Z6390,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R (R Z2379 u102 102) u109 109),(R (R Z7361 u34 34) u98 98),(R (R Z2379 u102 102) u109 109),(R (R Z2379 u102 102) u109 109)⟩,Z3265⟩,⟨⟨Z717,Z5085,Z717,Z717⟩,⟨(R u91 Z1423 91),Z6774,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2559,Z7507,Z2559,Z2559⟩,Z3469⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z5441,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u27 Z1570 27),Z6935,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R (R Z2804 u102 102) u117 117),(R (R Z7737 u34 34) u98 98),(R (R Z2804 u102 102) u117 117),(R (R Z2804 u102 102) u117 117)⟩,Z3753⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z4788 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u21 Z1097 21),Z6058,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R (R Z2112 u97 97) u109 109),(R (R Z7118 u34 34) u98 98),(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,Z3096⟩,⟨⟨(R Z616 u108 108),(R (R Z4891 u8 8) u72 72),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R Z1248 u72 72),(R (R Z6546 u34 34) u98 98),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2418,Z7399,Z2418,Z2418⟩,Z3302⟩,⟨⟨Z747,Z5126,Z747,Z747⟩,⟨(R Z1495 u85 85),Z6804,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2616,Z7533,Z2616,Z2616⟩,Z3525⟩,⟨⟨Z925,Z5493,Z925,Z925⟩,⟨Z1621,Z6977,Z1621,Z1621⟩,⟨(R u56 Z2862 56),(R (R Z7760 u34 34) u98 98),(R u56 Z2862 56),(R u56 Z2862 56)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4367,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z982 91),Z5691,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1656,Z7010,Z1656,Z1656⟩,⟨(R u121 Z2931 121),Z7811,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R Z326 u5 5) u39 39),(R (R Z4815 u8 8) u72 72),(R (R Z326 u5 5) u39 39),(R (R Z326 u5 5) u39 39)⟩,⟨Z1134,Z6134,Z1134,Z1134⟩,⟨(R u44 Z2233 44),Z7164,(R u44 Z2233 44),(R u44 Z2233 44)⟩,Z3192⟩,⟨⟨Z673,Z4952,Z673,Z673⟩,⟨Z1355,Z6578,Z1355,Z1355⟩,⟨(R u44 Z2452 44),(R (R Z7444 u34 34) u98 98),(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3353⟩,⟨⟨Z780,Z5238,Z780,Z780⟩,⟨Z1518,Z6858,Z1518,Z1518⟩,⟨(R u56 Z2665 56),Z7652,(R u56 Z2665 56),(R u56 Z2665 56)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4751 u8 8) u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1022,(R Z5761 u36 36),Z1022,Z1022⟩,⟨(R (R Z1865 u98 98) u108 108),Z7035,(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u10 Z480 10),(R (R Z4846 u8 8) u72 72),(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R u21 Z1160 21),Z6314,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2345,Z7341,Z2345,Z2345⟩,Z3211⟩,⟨⟨(R u10 Z689 10),(R Z5002 u36 36),(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u91 Z1390 91),Z6729,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2483 u108 108),Z7467,(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3415⟩,⟨⟨Z815,Z5383,Z815,Z815⟩,⟨Z1545,Z6893,Z1545,Z1545⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R Z7692 u34 34) u98 98),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4772 u8 8) u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u21 Z1043 21),Z5986,(R u21 Z1043 21),(R u21 Z1043 21)⟩,⟨(R u103 (R u101 Z1997 101) 103),Z7083,(R u103 (R u101 Z1997 101) 103),(R u103 (R u101 Z1997 101) 103)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z570,(R (R (R Z4867 u8 8) u36 36) u72 72),Z570,Z570⟩,⟨(R u56 Z1205 56),(R (R Z6494 u34 34) u98 98),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2386,Z7371,Z2386,Z2386⟩,(R u56 Z3272 56)⟩,⟨⟨(R Z723 u74 74),Z5093,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u91 Z1427 91),Z6778,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2574,Z7513,Z2574,Z2574⟩,Z3488⟩,⟨⟨Z894,(R Z5454 u36 36),Z894,Z894⟩,⟨(R u91 Z1585 91),Z6942,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u56 Z2808 56),(R (R Z7742 u34 34) u98 98),(R u56 Z2808 56),(R u56 Z2808 56)⟩,Z3763⟩⟩,⟨⟨⟨(R Z193 u72 72),(R (R Z4794 u8 8) u72 72),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u21 Z1101 21),(R (R Z6064 u34 34) u98 98),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R Z7131 u34 34) u98 98),(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,(R Z3102 u108 108)⟩,⟨⟨Z622,(R (R Z4903 u8 8) u72 72),Z622,Z622⟩,⟨(R (R Z1252 u72 72) u120 120),(R (R Z6550 u34 34) u98 98),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R u44 Z2436 44),Z7403,(R u44 Z2436 44),(R u44 Z2436 44)⟩,(R Z3311 u120 120)⟩,⟨⟨Z754,(R Z5148 u36 36),Z754,Z754⟩,⟨Z1501,Z6824,Z1501,Z1501⟩,⟨Z2630,Z7544,Z2630,Z2630⟩,Z3550⟩,⟨⟨Z930,Z5587,Z930,Z930⟩,⟨Z1634,(R (R Z6982 u34 34) u98 98),Z1634,Z1634⟩,⟨(R u56 Z2866 56),(R (R Z7764 u34 34) u98 98),(R u56 Z2866 56),(R u56 Z2866 56)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4595,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z995,Z5724,Z995,Z995⟩,⟨Z1765,Z7022,Z1765,Z1765⟩,⟨(R u121 Z2935 121),Z7836,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),(R (R Z4819 u8 8) u72 72),(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨Z1138,Z6162,Z1138,Z1138⟩,⟨(R u44 (R Z2244 u36 36) 44),(R (R Z7310 u34 34) u98 98),(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,Z3197⟩,⟨⟨(R u10 Z677 10),Z4963,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u27 Z1377 27),Z6610,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2459,(R (R Z7449 u34 34) u98 98),Z2459,Z2459⟩,Z3373⟩,⟨⟨Z790,Z5292,Z790,Z790⟩,⟨Z1527,Z6870,Z1527,Z1527⟩,⟨Z2682,Z7661,Z2682,Z2682⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4755 u8 8) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1028,(R Z5776 u36 36),Z1028,Z1028⟩,⟨(R Z1869 u108 108),Z7057,(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u10 Z484 10),(R (R Z4852 u8 8) u72 72),(R u10 Z484 10),(R u10 Z484 10)⟩,⟨Z1167,(R (R Z6361 u34 34) u98 98),Z1167,Z1167⟩,⟨(R Z2353 u38 38),Z7351,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3245⟩,⟨⟨Z700,(R Z5014 u36 36),Z700,Z700⟩,⟨(R u27 Z1395 27),Z6739,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u57 Z2490 57),Z7477,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3441⟩,⟨⟨(R Z824 u72 72),Z5400,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1549,Z6900,Z1549,Z1549⟩,⟨(R u56 Z2768 56),(R (R Z7696 u34 34) u98 98),(R u56 Z2768 56),(R u56 Z2768 56)⟩,Z3742⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R (R Z4777 u8 8) u72 72),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u21 Z1051 21),Z6006,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u103 Z2009 103),Z7089,(R u103 Z2009 103),(R u103 Z2009 103)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z582,(R (R Z4876 u8 8) u72 72),Z582,Z582⟩,⟨(R u56 Z1214 56),(R (R Z6534 u34 34) u98 98),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2395,Z7388,Z2395,Z2395⟩,Z3277⟩,⟨⟨Z727,Z5102,Z727,Z727⟩,⟨Z1446,Z6785,Z1446,Z1446⟩,⟨Z2585,(R (R Z7523 u34 34) u98 98),Z2585,Z2585⟩,Z3495⟩,⟨⟨Z910,(R Z5466 u36 36),Z910,Z910⟩,⟨(R u91 Z1592 91),Z6951,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u56 Z2815 56),(R (R Z7746 u34 34) u98 98),(R u56 Z2815 56),(R u56 Z2815 56)⟩,Z3792⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R (R Z4799 u8 8) u72 72),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1105 21),Z6088,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R Z7135 u34 34) u98 98),(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,(R u121 Z3132 121)⟩,⟨⟨(R Z639 u5 5),Z4910,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z6554 u34 34) u98 98),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u44 Z2440 44),(R (R Z7424 u34 34) u98 98),(R u44 Z2440 44),(R u44 Z2440 44)⟩,(R Z3316 u120 120)⟩,⟨⟨Z761,(R Z5156 u36 36),Z761,Z761⟩,⟨Z1505,Z6835,Z1505,Z1505⟩,⟨Z2644,Z7559,Z2644,Z2644⟩,Z3574⟩,⟨⟨Z934,Z5606,Z934,Z934⟩,⟨Z1642,(R (R Z6992 u34 34) u98 98),Z1642,Z1642⟩,⟨(R u56 Z2870 56),(R (R Z7768 u34 34) u98 98),(R u56 Z2870 56),(R u56 Z2870 56)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4735 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1005,Z5750,Z1005,Z1005⟩,⟨(R Z1791 u39 39),Z7026,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u121 Z2939 121),Z7847,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4831 u8 8) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1142 u85 85),(R (R Z6256 u34 34) u98 98),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u37 Z2278 37),Z7317,(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3201⟩,⟨⟨Z681,Z4970,Z681,Z681⟩,⟨(R u91 Z1381 91),Z6680,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2469,Z7453,Z2469,Z2469⟩,Z3380⟩,⟨⟨(R Z801 u8 8),Z5354,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1533,Z6877,Z1533,Z1533⟩,⟨(R Z2694 u120 120),Z7673,(R Z2694 u120 120),(R Z2694 u120 120)⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4759 u8 8) u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1032,Z5816,Z1032,Z1032⟩,⟨(R u37 Z1885 37),Z7064,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u121 Z2975 121)⟩,⟨⟨(R u27 Z531 27),(R (R Z4858 u8 8) u72 72),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1182,Z6366,Z1182,Z1182⟩,⟨Z2371,(R (R Z7357 u34 34) u98 98),Z2371,Z2371⟩,Z3260⟩,⟨⟨Z707,Z5058,Z707,Z707⟩,⟨(R u27 Z1402 27),Z6767,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R (R Z2537 u97 97) u117 117),(R (R Z7502 u34 34) u98 98),(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩,Z3447⟩,⟨⟨(R Z828 u72 72),Z5431,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1553,Z6927,Z1553,Z1553⟩,⟨(R (R (R Z2800 u102 102) u117 117) u120 120),Z7727,(R (R (R Z2800 u102 102) u117 117) u120 120),(R (R (R Z2800 u102 102) u117 117) u120 120)⟩,Z3747⟩⟩,⟨⟨⟨Z176,(R (R Z4783 u8 8) u72 72),Z176,Z176⟩,⟨(R u21 (R Z1067 u5 5) 21),Z6022,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R (R (R Z2063 u72 72) u102 102) u120 120),(R (R Z7108 u34 34) u98 98),(R (R (R Z2063 u72 72) u102 102) u120 120),(R (R (R Z2063 u72 72) u102 102) u120 120)⟩,(R u44 Z3069 44)⟩,⟨⟨(R Z612 u74 74),(R (R Z4886 u8 8) u72 72),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1228,(R (R Z6538 u34 34) u98 98),Z1228,Z1228⟩,⟨(R Z2406 u39 39),Z7393,(R Z2406 u39 39),(R Z2406 u39 39)⟩,(R u56 Z3282 56)⟩,⟨⟨Z732,Z5116,Z732,Z732⟩,⟨Z1470,Z6798,Z1470,Z1470⟩,⟨(R Z2592 u98 98),(R (R Z7528 u34 34) u98 98),(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3517⟩,⟨⟨Z920,Z5475,Z920,Z920⟩,⟨Z1603,(R (R Z6972 u34 34) u98 98),Z1603,Z1603⟩,⟨(R u103 Z2852 103),(R (R Z7756 u34 34) u98 98),(R u103 Z2852 103),(R u103 Z2852 103)⟩,Z3824⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z4803 u8 8) u36 36) u72 72),(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨Z1109,Z6098,Z1109,Z1109⟩,⟨(R Z2219 u108 108),Z7140,(R Z2219 u108 108),(R Z2219 u108 108)⟩,Z3158⟩,⟨⟨(R Z644 u5 5),Z4914,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z6560 u34 34) u98 98),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2444,Z7429,Z2444,Z2444⟩,Z3323⟩,⟨⟨Z771,Z5175,Z771,Z771⟩,⟨Z1509,(R (R Z6842 u34 34) u98 98),Z1509,Z1509⟩,⟨(R u56 Z2648 56),(R (R Z7643 u34 34) u98 98),(R u56 Z2648 56),(R u56 Z2648 56)⟩,Z3595⟩,⟨⟨(R u27 Z947 27),Z5618,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨Z1648,(R (R Z6997 u34 34) u98 98),Z1648,Z1648⟩,⟨(R u56 Z2874 56),Z7783,(R u56 Z2874 56),(R u56 Z2874 56)⟩,(R (R Z3975 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33017 ok33017)
