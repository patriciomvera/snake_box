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
private def s39848 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277083) (lf 87970325725196) (lf 57349)) (node (lf 10625612834976808796184) (lf 1116979578335592478) (lf 15838576720) (lf 10625612834976808796184)) (node (lf 1135012671697354924) (lf 1008922874427998292) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 59930162520101) (lf 1112496869227397128) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 756688309476966532) (lf 3342667) (lf 8117288046444081840142) (lf 756688309476966532)) (node (lf 11342766243) (lf 1008901983371526190) (lf 999920069864292432) (lf 11342766243)) (node (lf 180325276221448) (lf 8264852999531353325596) (lf 180325276221448) (lf 180325276221448)) (node (lf 68726792478765) (lf 1112496870838009888) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 14295670937) (lf 3441021) (lf 10335813658) (lf 14295670937)) (node (lf 131404458745999) (lf 1135014321366990912) (lf 131404458745999) (lf 131404458745999)) (node (lf 16443416773) (lf 8264916051025648255006) (lf 16443416773) (lf 16443416773)) (node (lf 2056403) (lf 129754385449030) (lf 2056403) (lf 2056403))) (node (node (lf 1279072873855819788) (lf 954846693215076376) (lf 8781650066171335786528) (lf 1279072873855819788)) (node (lf 93696104730989123072213014) (lf 138554572365948) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 9298167940976811344076) (lf 1144046258291195948) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 14020088513050675347548) (lf 8707601867903835865096) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1597573) (lf 3408169) (lf 96766418878476) (lf 1597573)) (node (lf 106113677893785) (lf 954855489308098600) (lf 8707746005082144538672) (lf 106113677893785)) (node (lf 12953575583) (lf 1117019161089736806) (lf 12953575583) (lf 12953575583)) (node (lf 16443547845) (lf 806234502648332300) (lf 16443547845) (lf 16443547845))) (node (node (lf 95118293082253) (lf 3277149) (lf 122055320911886) (lf 95118293082253)) (node (lf 10920724719606218145800) (lf 878307492533633076) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1925339) (lf 8412490002516081475612) (lf 1925339) (lf 1925339)) (node (lf 139104127590573) (lf 1112518861339328548) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14429642899) (lf 107212988088350) (lf 999883785980395546) (lf 14429642899)) (node (lf 106114751783085) (lf 1135023667417153620) (lf 106114751783085) (lf 106114751783085)) (node (lf 14967038103) (lf 9297996769550045495326) (lf 14967038103) (lf 14967038103)) (node (lf 7852433461) (lf 999920075568562268) (lf 7852433461) (lf 7852433461))) (node (node (lf 1286285) (lf 711654512359882780) (lf 8707655926492527198244) (lf 1286285)) (node (lf 1515577) (lf 954848892573876252) (lf 1515577) (lf 1515577)) (node (lf 105785658228184424664121374) (lf 9297996781644673400884) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 140204578824415) (lf 8707655911099364409352) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 4630814725) (lf 3473717) (lf 8117450174931155845132) (lf 4630814725)) (node (lf 11208532131) (lf 1144006673658003496) (lf 990899676335620164) (lf 11208532131)) (node (lf 12953575601) (lf 8486204919017992585240) (lf 12953575601) (lf 12953575601)) (node (lf 16040911015) (lf 1112518859728715788) (lf 16040911015) (lf 16040911015))) (node (node (lf 7600842263877932630150) (lf 3408231) (lf 78070694854670) (lf 7600842263877932630150)) (node (lf 6789194545579406164104) (lf 864793392365174842) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 6375989319) (lf 8264979100320919928860) (lf 6375989319) (lf 6375989319)) (node (lf 140203907735783) (lf 14765416540) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10805780631) (lf 117660831580246) (lf 8117306070738196004896) (lf 10805780631)) (node (lf 132503030800529) (lf 1026943869671735392) (lf 132503030800529) (lf 132503030800529)) (node (lf 136353804877976) (lf 8486340035802906968104) (lf 136353804877976) (lf 136353804877976)) (node (lf 2040055) (lf 8190984947447971807240) (lf 2040055) (lf 2040055))) (node (node (lf 88521357615255) (lf 1035913685531148316) (lf 1062939679261327396) (lf 88521357615255)) (node (lf 16711688377) (lf 774711504548495400) (lf 16711688377) (lf 16711688377)) (node (lf 9371954918370892693662) (lf 8412724220483030745172) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 70926889394241) (lf 999873890375827464) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 4764852231) (lf 3375425) (lf 8707854071681992327180) (lf 4764852231)) (node (lf 88255274414894044227608580) (lf 131954482970668) (lf 8781713136357328388164) (lf 88255274414894044227608580)) (node (lf 11953940565910645915652) (lf 9297969744653746339864) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 136355549855912) (lf 1112496870435356698) (lf 136355549855912) (lf 136355549855912))) (node (node (lf 792721505079378060) (lf 3359091) (lf 720660608143589402) (lf 792721505079378060)) (node (lf 1062946280693858444) (lf 1144021520219095098) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1744981) (lf 9371909845535072895004) (lf 1744981) (lf 1744981)) (node (lf 1007733) (lf 107764152664132) (lf 1007733) (lf 1007733))) (node (node (lf 85232590831888008332066826) (lf 139651064135806) (lf 882793493264105504) (lf 85232590831888008332066826)) (node (lf 1466515) (lf 1117018061242564708) (lf 1466515) (lf 1466515)) (node (lf 14698569883) (lf 1080969475228434476) (lf 14698569883) (lf 14698569883)) (node (lf 8523833403) (lf 6051252706886319079432) (lf 8523833403) (lf 8523833403))) (node (node (lf 8191075032088930599054) (lf 810734803673841694) (lf 11812208688) (lf 8191075032088930599054)) (node (lf 12550840477) (lf 1144008873016803372) (lf 12550840477) (lf 12550840477)) (node (lf 15101321437) (lf 9298276029010826690656) (lf 15101321437) (lf 15101321437)) (node (lf 3293453) (lf 639588117598289932) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 548869) (lf 3490077) (lf 720652911562194956) (lf 548869)) (node (lf 10625756967207516225560) (lf 1144001176099864606) (lf 129757136912476) (lf 10625756967207516225560)) (node (lf 1564735) (lf 1008923973939626070) (lf 1564735) (lf 1564735)) (node (lf 13134604257418382426180) (lf 98415418146824) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 106507) (lf 3293521) (lf 7231862345302922264590) (lf 106507)) (node (lf 11745419427) (lf 1035923581135798318) (lf 1062971565098647632) (lf 11745419427)) (node (lf 12175328519692063621130) (lf 6420223628153316507676) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 1639378441399517228) (lf 1112510064977739808) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 954862087519273106) (lf 3383707) (lf 8117360110635189665818) (lf 954862087519273106)) (node (lf 1071961176731410574) (lf 963886881576763476) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14832804037) (lf 9371720695450234617886) (lf 14832804037) (lf 14832804037)) (node (lf 1728691) (lf 16576938054) (lf 1728691) (lf 1728691))) (node (node (lf 10537361549) (lf 1008913529116033048) (lf 107763145932836) (lf 10537361549)) (node (lf 1515671) (lf 1135043454868357240) (lf 1515671) (lf 1515671)) (node (lf 9298154428528259072156) (lf 6862999539014284247086) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 139104664527069) (lf 107761266884616) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1597575) (lf 3522857) (lf 120955675049996) (lf 1597575)) (node (lf 123708011454621) (lf 1008898684836642856) (lf 999895880608301104) (lf 123708011454621)) (node (lf 17114325179) (lf 139654084034686) (lf 17114325179) (lf 17114325179)) (node (lf 134706081079461) (lf 882803942651101196) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 7527046280383705464964) (lf 3211615) (lf 792711604440793102) (lf 7527046280383705464964)) (node (lf 97318121824393) (lf 1008905281906409524) (lf 97318121824393) (lf 97318121824393)) (node (lf 14832738501) (lf 9371720694350722990108) (lf 14832738501) (lf 14832738501)) (node (lf 9298240007368015970476) (lf 13153894451) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 7895918115861830975622) (lf 107213927612460) (lf 990876586591518746) (lf 7895918115861830975622)) (node (lf 97318524493969) (lf 1008923977362178134) (lf 97318524493969) (lf 97318524493969)) (node (lf 16711868629) (lf 8486511167091189219358) (lf 16711868629) (lf 16711868629)) (node (lf 16712114357) (lf 120958292590684) (lf 16712114357) (lf 16712114357))) (node (node (lf 1302559) (lf 878296495806578716) (lf 8117450188125295378468) (lf 1302559)) (node (lf 8120639541) (lf 1116978479159509020) (lf 8120639541) (lf 8120639541)) (node (lf 123710025162911) (lf 1080987068354265146) (lf 123710025162911) (lf 123710025162911)) (node (lf 1148555360443678910) (lf 8117450172732132589576) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 13221568645) (lf 3408183) (lf 76971183226892) (lf 13221568645)) (node (lf 1351717) (lf 810742500255236140) (lf 107760730030148) (lf 1351717)) (node (lf 12953526433) (lf 6420178589958019465240) (lf 12953526433) (lf 12953526433)) (node (lf 15504023721) (lf 806229005224329230) (lf 15504023721) (lf 15504023721))) (node (node (lf 88520417992845) (lf 3539303) (lf 1071934784022298638) (lf 88520417992845)) (node (lf 59926672416781) (lf 963872584167505978) (lf 59926672416781) (lf 59926672416781)) (node (lf 6375989263) (lf 9150422815860589019164) (lf 6375989263) (lf 6375989263)) (node (lf 140203773452463) (lf 15973376110) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1319065) (lf 125353990381668) (lf 10737991712) (lf 1319065)) (node (lf 8855234388183685070992) (lf 131956428857440) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 6376104027) (lf 9298113868637915480104) (lf 6376104027) (lf 6376104027)) (node (lf 2039929) (lf 5903597689503081414664) (lf 2039929) (lf 2039929))) (node (node (lf 88521357582479) (lf 1116999920441557020) (lf 8707854084876131860516) (lf 88521357582479)) (node (lf 1531963) (lf 131952670801960) (lf 1531963) (lf 1531963)) (node (lf 70925010329693) (lf 9298185950421209350228) (lf 70925010329693) (lf 70925010329693)) (node (lf 3326211) (lf 8191345235418162102280) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10134610055) (lf 3547567) (lf 8781713105571002810380) (lf 10134610055)) (node (lf 125906229469349) (lf 1135014320024813612) (lf 130849266335814) (lf 125906229469349)) (node (lf 1026932878448541828) (lf 8412553050711841521688) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7315742819) (lf 990890334647713818) (lf 7315742819) (lf 7315742819))) (node (node (lf 1812127763) (lf 3375481) (lf 738675005982015514) (lf 1812127763)) (node (lf 61026184060943) (lf 963877535526600768) (lf 61026184060943) (lf 61026184060943)) (node (lf 1531287651155091538) (lf 9298185919634883772444) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 1007699) (lf 1112511166905303108) (lf 1007699) (lf 1007699))) (node (node (lf 8043492070650799079562) (lf 756688309610414104) (lf 8781532972581023940640) (lf 8043492070650799079562)) (node (lf 11363716797751741530148) (lf 1144039659006836836) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 68725987057755) (lf 9150539918246993887276) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980598971) (lf 720650712538939400) (lf 16980598971) (lf 16980598971))) (node (node (lf 8191210140077751713934) (lf 878307491057238046) (lf 122058944790596) (lf 8191210140077751713934)) (node (lf 16980074653) (lf 1144009972528431150) (lf 16980074653) (lf 16980074653)) (node (lf 123709958095008) (lf 806221308240166920) (lf 123709958095008) (lf 123709958095008)) (node (lf 3244303) (lf 6051225687487578062860) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 548871) (lf 3178785) (lf 720652914783420428) (lf 548871)) (node (lf 123705863954589) (lf 783718703467708456) (lf 14899216478) (lf 123705863954589)) (node (lf 8523358271) (lf 1026943870007279712) (lf 8523358271) (lf 8523358271)) (node (lf 15369789637) (lf 999897532694511624) (lf 15369789637) (lf 15369789637))) (node (node (lf 1171595) (lf 3490133) (lf 8191093037137563779086) (lf 1171595)) (node (lf 15503515783) (lf 1116988374428614702) (lf 129750962896976) (lf 15503515783)) (node (lf 1925325) (lf 8264898035527627112476) (lf 1925325) (lf 1925325)) (node (lf 139104396091627) (lf 882803944261713956) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1237015) (lf 3309953) (lf 882790194058133530) (lf 1237015)) (node (lf 26941189365801) (lf 1026937276360065108) (lf 26941189365801) (lf 26941189365801)) (node (lf 47834326425623) (lf 7896017198347805163550) (lf 47834326425623) (lf 47834326425623)) (node (lf 8121131109) (lf 135804450734160) (lf 8121131109) (lf 8121131109))) (node (node (lf 121506572230797) (lf 131951597019160) (lf 122056797306916) (lf 121506572230797)) (node (lf 1466519) (lf 1144052853146370172) (lf 1466519) (lf 1466519)) (node (lf 53332690034719) (lf 1080987067548958766) (lf 53332690034719) (lf 53332690034719)) (node (lf 1139548161054703836) (lf 122054918258696) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1335443) (lf 3457327) (lf 9396289548) (lf 1335443)) (node (lf 123708011454609) (lf 1035920282600914984) (lf 999895880608383024) (lf 123708011454609)) (node (lf 1581121) (lf 5829873772398985314328) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 135799081844748) (lf 1892455) (lf 1892455))) (node (node (lf 9961593097067773902854) (lf 3375457) (lf 8781442890692871716878) (lf 9961593097067773902854)) (node (lf 11879653541) (lf 1035926879670681652) (lf 11879653541) (lf 11879653541)) (node (lf 14832738445) (lf 7895990175650529263644) (lf 14832738445) (lf 14832738445)) (node (lf 69826438324271) (lf 573491) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1261038684137005078) (lf 107214464483380) (lf 84670985928730) (lf 1261038684137005078)) (node (lf 132503030849681) (lf 131955757768790) (lf 132503030849681) (lf 132503030849681)) (node (lf 16711868569) (lf 7822194198753371848744) (lf 16711868569) (lf 16711868569)) (node (lf 16443547861) (lf 5903588682303826657288) (lf 16443547861) (lf 16443547861))) (node (node (lf 18144022421519) (lf 954848892238331932) (lf 90165322760228) (lf 18144022421519)) (node (lf 3825541145) (lf 810734804009386014) (lf 3825541145) (lf 3825541145)) (node (lf 140202699612319) (lf 9150620990736868098106) (lf 140202699612319) (lf 140202699612319)) (node (lf 70927023841401) (lf 882780302345797640) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 1351813) (lf 3522871) (lf 1071933684510670860) (lf 1351813)) (node (lf 55528357437477) (lf 954870334929666092) (lf 1071964470836330564) (lf 55528357437477)) (node (lf 1597507) (lf 9297870665461944008728) (lf 1597507) (lf 1597507)) (node (lf 16712081637) (lf 98415820718094) (lf 16712081637) (lf 16712081637))) (node (node (lf 97317584773263) (lf 3260781) (lf 8191345238716696985614) (lf 97317584773263)) (node (lf 130304007577765) (lf 1026927929907249210) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040714383) (lf 1080969474154692636) (lf 16040714383) (lf 16040714383)) (node (lf 9372026984762365821102) (lf 1048695) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 101715631349897) (lf 16107307019) (lf 129753110380576) (lf 101715631349897)) (node (lf 1466419) (lf 1135030260728823904) (lf 1466419) (lf 1466419)) (node (lf 6376087579) (lf 1135039058768003112) (lf 6376087579) (lf 6376087579)) (node (lf 1693423836756623416) (lf 8117206978352254140424) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 122608365609119) (lf 1144021518205829148) (lf 8781713118765142343716) (lf 122608365609119)) (node (lf 12819325083) (lf 954857688666898476) (lf 12819325083) (lf 12819325083)) (node (lf 70925010329633) (lf 9298167937122211463254) (lf 70925010329633) (lf 70925010329633)) (node (lf 3514795) (lf 8781650052977196253192) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2751668233) (lf 3162439) (lf 7231817309306648477710) (lf 2751668233)) (node (lf 8412490009117514285188) (lf 878300895061114926) (lf 1071977664975962182) (lf 8412490009117514285188)) (node (lf 6912925767) (lf 8265006119719660945432) (lf 6912925767) (lf 6912925767)) (node (lf 16040960235) (lf 1071955127940530202) (lf 16040960235) (lf 16040960235))) (node (node (lf 1728659) (lf 3473785) (lf 738675009874329626) (lf 1728659)) (node (lf 91277957943850287122137102) (lf 1026927930309902400) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14295916741) (lf 1144046257217454108) (lf 14295916741) (lf 14295916741)) (node (lf 111830139851395718072385586) (lf 107764153057348) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1286173) (lf 783709907374686232) (lf 990879885126402080) (lf 1286173)) (node (lf 1482917) (lf 1117019160754192486) (lf 1482917) (lf 1482917)) (node (lf 68725718556701) (lf 9150548925446248644652) (lf 68725718556701) (lf 68725718556701)) (node (lf 16846119099) (lf 8781370829800298774536) (lf 16846119099) (lf 16846119099))) (node (node (lf 53328528793629) (lf 963877533244899358) (lf 655430) (lf 53328528793629)) (node (lf 12953428125) (lf 1116994971833925690) (lf 12953428125) (lf 12953428125)) (node (lf 15504023779) (lf 806232303356608520) (lf 15504023779) (lf 15504023779)) (node (lf 3375385) (lf 693631313126834188) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1106053) (lf 3195173) (lf 738667309400621068) (lf 1106053)) (node (lf 106113677910161) (lf 837761898996252712) (lf 882802288686039088) (lf 106113677910161)) (node (lf 4228243487) (lf 1144037460319125600) (lf 4228243487) (lf 4228243487)) (node (lf 125909316706469) (lf 806222408020246540) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1206988890263601156) (lf 3473751) (lf 107761669537806) (lf 1206988890263601156)) (node (lf 31339370061861) (lf 1144021519413788718) (lf 8781713149551467921500) (lf 31339370061861)) (node (lf 1925327) (lf 9371702679952213475356) (lf 1925327) (lf 1925327)) (node (lf 132507057823917) (lf 98417297195044) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10268893331) (lf 107212585435160) (lf 8781532969282489057306) (lf 10268893331)) (node (lf 11215908654132681343016) (lf 131955624009812) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 12618104419007622332438) (lf 8264979101420431556638) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8389566549) (lf 130853897093200) (lf 8389566549) (lf 8389566549))) (node (node (lf 14832378013) (lf 1134990678310223896) (lf 7231916400593078714404) (lf 14832378013)) (node (lf 1368215) (lf 711654512695427100) (lf 1368215) (lf 1368215)) (node (lf 69825364451359) (lf 8264979113515059462196) (lf 69825364451359) (lf 69825364451359)) (node (lf 70927023595583) (lf 7231916385199915925512) (lf 70927023595583) (lf 70927023595583)))) (node (node (node (lf 1089541) (lf 3326257) (lf 8191147079233580695564) (lf 1089541)) (node (lf 8265006124671624741008) (lf 1116985075893731368) (lf 8707854091473201627184) (lf 8265006124671624741008)) (node (lf 70922862469153) (lf 6862891440528599253016) (lf 70922862469153) (lf 70922862469153)) (node (lf 13208400238163494748198) (lf 990890333708189708) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 96217938927759) (lf 3375461) (lf 8191237152325639897102) (lf 96217938927759)) (node (lf 101716705222793) (lf 1135006071473012788) (lf 101716705222793) (lf 101716705222793)) (node (lf 5436465223) (lf 9297942725255005323292) (lf 5436465223) (lf 5436465223)) (node (lf 13503584176538449985582) (lf 1466448) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 10805780631) (lf 107215269789760) (lf 6493992592248802672672) (lf 10805780631)) (node (lf 132504104607917) (lf 1135024763170685014) (lf 132504104607917) (lf 132504104607917)) (node (lf 16711950489) (lf 9371720700947792756776) (lf 16711950489) (lf 16711950489)) (node (lf 991351) (lf 7231754255613330292744) (lf 991351) (lf 991351))) (node (node (lf 52228882882575) (lf 1008892087766876188) (lf 1071946878650204196) (lf 52228882882575)) (node (lf 12416622761) (lf 131951999713310) (lf 12416622761) (lf 12416622761)) (node (lf 9371954918371161194702) (lf 9298167925027583557696) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 70927023808577) (lf 1062924286098456584) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 1006706695) (lf 3473723) (lf 1062926485121794060) (lf 1006706695)) (node (lf 88253503491431971867082756) (lf 1026915282369413164) (lf 8781641078763290329156) (lf 88253503491431971867082756)) (node (lf 1728707) (lf 6862972505321892069400) (lf 1728707) (lf 1728707)) (node (lf 136355549855972) (lf 98415821193230) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 97317584773257) (lf 3211631) (lf 1062927585975828494) (lf 97317584773257)) (node (lf 11611185293) (lf 1116994971498381370) (lf 11611185293) (lf 11611185293)) (node (lf 14698602707) (lf 8265105201110486532124) (lf 14698602707) (lf 14698602707)) (node (lf 132507192107185) (lf 135801497845808) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1269787) (lf 136352529252472) (lf 792721500045443104) (lf 1269787)) (node (lf 417811) (lf 1035953267949748324) (lf 417811) (lf 417811)) (node (lf 14832853147) (lf 9150422824656682041388) (lf 14832853147) (lf 14832853147)) (node (lf 8523849851) (lf 7231817306008113594376) (lf 8523849851) (lf 8523849851))) (node (node (lf 122606218076303) (lf 878296495940796446) (lf 11811815472) (lf 122606218076303)) (node (lf 12953542829) (lf 1035922481959714860) (lf 12953542829) (lf 12953542829)) (node (lf 70925010214945) (lf 9298194964217533874272) (lf 70925010214945) (lf 70925010214945)) (node (lf 3178765) (lf 6051171644292049518604) (lf 3178765) (lf 3178765)))) (node (node (node (lf 92919001391241) (lf 3162443) (lf 6493974567954688507918) (lf 92919001391241)) (node (lf 1368103) (lf 878307492130979886) (lf 122054381387846) (lf 1368103)) (node (lf 4765294601) (lf 6420178592157042720796) (lf 4765294601) (lf 4765294601)) (node (lf 16846282987) (lf 12013797408) (lf 16846282987) (lf 16846282987))) (node (node (lf 12147957907) (lf 3219847) (lf 10335420442) (lf 12147957907)) (node (lf 105015240155279) (lf 131954483134528) (lf 105015240155279) (lf 105015240155279)) (node (lf 14295916741) (lf 6862945487022662680606) (lf 14295916741) (lf 14295916741)) (node (lf 2007219) (lf 120958292295750) (lf 2007219) (lf 2007219))) (node (node (lf 51129505521677) (lf 837753102903230488) (lf 87969520812064) (lf 51129505521677)) (node (lf 466983) (lf 1144040758518464614) (lf 466983) (lf 466983)) (node (lf 12839492374438441811996) (lf 9298167914032467279916) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 70926889492573) (lf 7231862342004387381256) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 35736342732825) (lf 1026927928028200990) (lf 15972810822) (lf 35736342732825)) (node (lf 16980025517) (lf 131954281414720) (lf 16980025517) (lf 16980025517)) (node (lf 15772442787) (lf 16577003528) (lf 15772442787) (lf 15772442787)) (node (lf 3490073) (lf 8707556834106585333772) (lf 3490073) (lf 3490073)))))) (node (node (node (node (node (lf 90117) (lf 3326235) (lf 6493974566855176880140) (lf 90117)) (node (lf 10625756950164884652056) (lf 1116999920575774750) (lf 15972810832) (lf 10625756950164884652056)) (node (lf 1135012671697354908) (lf 1026937272937513044) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 64328745918533) (lf 74771488727048) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 756688309946753158) (lf 3178833) (lf 8707583856803861233678) (lf 756688309946753158)) (node (lf 11745435815) (lf 1008913530592428078) (lf 1062970465587003472) (lf 11745435815)) (node (lf 745551) (lf 1080950782456741916) (lf 745551) (lf 745551)) (node (lf 68726792429613) (lf 98417028677664) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 14295670941) (lf 3473789) (lf 7231916395095520575514) (lf 14295670941)) (node (lf 855780697969049742) (lf 1144019867797536832) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1745093) (lf 1080958479172468766) (lf 1745093) (lf 1745093)) (node (lf 2056371) (lf 135805524607046) (lf 2056371) (lf 2056371))) (node (node (lf 10805813403) (lf 954870333587488792) (lf 999887086797176864) (lf 10805813403)) (node (lf 1515699) (lf 138554572824700) (lf 1515699) (lf 1515699)) (node (lf 8265136760400524181660) (lf 9298276000423524368428) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 139105067180253) (lf 8781388844198808289288) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 1138823) (lf 3424553) (lf 107761535320076) (lf 1138823)) (node (lf 123705863938201) (lf 954870334661230632) (lf 8781532981377116962864) (lf 123705863938201)) (node (lf 17114341567) (lf 1135033559599251558) (lf 17114341567) (lf 17114341567)) (node (lf 16443547813) (lf 1112479277309526028) (lf 16443547813) (lf 16443547813))) (node (node (lf 112711552868493) (lf 3293533) (lf 129751902421006) (lf 112711552868493)) (node (lf 10920724719606218129416) (lf 954862086377865268) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 1794187) (lf 1080958479038251036) (lf 1794187) (lf 1794187)) (node (lf 9298240007368016167116) (lf 98417297588260) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10671546503) (lf 92368641548328) (lf 1062934181703106586) (lf 10671546503)) (node (lf 97318524526737) (lf 1144030862913814612) (lf 97318524526737) (lf 97318524526737)) (node (lf 122609976631447) (lf 8265105202209998159902) (lf 122609976631447) (lf 122609976631447)) (node (lf 16980582645) (lf 1112511168515915868) (lf 16980582645) (lf 16980582645))) (node (node (lf 14832345229) (lf 878288799225069596) (lf 8781442902787499622436) (lf 14832345229)) (node (lf 4362543157) (lf 1008892088102420508) (lf 4362543157) (lf 4362543157)) (node (lf 123710025195735) (lf 9298122882434240004148) (lf 123710025195735) (lf 123710025195735)) (node (lf 140204578824383) (lf 8781442887394336833544) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 9463472261) (lf 3506485) (lf 8191237151226128269324) (lf 9463472261)) (node (lf 15235063971) (lf 1144021519011135528) (lf 999906875724578884) (lf 15235063971)) (node (lf 12953575585) (lf 1080949682676662296) (lf 12953575585) (lf 12953575585)) (node (lf 1108016365720846502) (lf 1112519959240359948) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 7600842271574581174410) (lf 3424615) (lf 990869989521670158) (lf 7600842271574581174410)) (node (lf 1417261) (lf 878307492936286266) (lf 1417261) (lf 1417261)) (node (lf 7449731143) (lf 8412553052910864777244) (lf 7449731143) (lf 7449731143)) (node (lf 132507192058031) (lf 16577691740) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10268893321) (lf 123154967126112) (lf 738678308409212960) (lf 10268893321)) (node (lf 132504104607889) (lf 1026943873429831776) (lf 132504104607889) (lf 132504104607889)) (node (lf 136354475983000) (lf 1080966176425066536) (lf 136354475983000) (lf 136354475983000)) (node (lf 2089207) (lf 8707493781512778776584) (lf 2089207) (lf 2089207))) (node (node (lf 88521357615247) (lf 131951865454620) (lf 1071946878650286116) (lf 88521357615247)) (node (lf 12416524441) (lf 837761899331797032) (lf 12416524441) (lf 12416524441)) (node (lf 9371950412022486253726) (lf 1080987070099095636) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 70926620958785) (lf 1062924286098538504) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 9597689991) (lf 3408193) (lf 8781641047976964751372) (lf 9597689991)) (node (lf 125906229436579) (lf 1116987274916986924) (lf 120952453726278) (lf 125906229436579)) (node (lf 125908377247941) (lf 7822257240352062128152) (lf 125908377247941) (lf 125908377247941)) (node (lf 136355549839528) (lf 98416626024474) (lf 136355549839528) (lf 136355549839528))) (node (node (lf 792721505079378056) (lf 3391859) (lf 90170288537626) (lf 792721505079378056)) (node (lf 1433647) (lf 954868683447631936) (lf 1433647) (lf 1433647)) (node (lf 51132995625029) (lf 8412724189696705167388) (lf 51132995625029) (lf 51132995625029)) (node (lf 958563) (lf 990899682174271556) (lf 958563) (lf 958563))) (node (node (lf 85232590957989897477251082) (lf 702645114081869848) (lf 8117450185926272122912) (lf 85232590957989897477251082)) (node (lf 1482805) (lf 1117018065000661092) (lf 1482805) (lf 1482805)) (node (lf 16846119067) (lf 9371810775139363586092) (lf 16846119067) (lf 16846119067)) (node (lf 17114833147) (lf 87970057289736) (lf 17114833147) (lf 17114833147))) (node (node (lf 8191210140627843104918) (lf 837756401438113822) (lf 13153910852) (lf 8191210140627843104918)) (node (lf 16980074677) (lf 1008901983707070510) (lf 16980074677) (lf 16980074677)) (node (lf 123710025212065) (lf 1135043461646352504) (lf 123710025212065) (lf 123710025212065)) (node (lf 3326221) (lf 8117206980551277395980) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 90119) (lf 3359007) (lf 8191075021639542636556) (lf 90119)) (node (lf 10625756967207516209176) (lf 1144021518340046878) (lf 130856648556636) (lf 10625756967207516209176)) (node (lf 4362592315) (lf 131955757809750) (lf 4362592315) (lf 4362592315)) (node (lf 13134604257418382426148) (lf 135798813491208) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 122891) (lf 3342673) (lf 738668408912248846) (lf 122891)) (node (lf 15503515811) (lf 1035935128356700206) (lf 1071978764487606352) (lf 15503515811)) (node (lf 1695949) (lf 6641584557038233780252) (lf 1695949) (lf 1695949)) (node (lf 13429788191944845590572) (lf 1112518861070893088) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 954862087250788484) (lf 3408255) (lf 8191147086930162090010) (lf 954862087250788484)) (node (lf 8781505959783715618958) (lf 1008922874092453972) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16443482325) (lf 7895990176750040891422) (lf 16443482325) (lf 16443482325)) (node (lf 9224480056518695862450) (lf 120952453726259) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1286299) (lf 1026904287253135384) (lf 11006427172) (lf 1286299)) (node (lf 2023609) (lf 1135043458626453624) (lf 2023609) (lf 2023609)) (node (lf 9298167940976408625308) (lf 9150422825756193669166) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 16980549869) (lf 9127378952) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 1204363) (lf 3359023) (lf 122055186694156) (lf 1204363)) (node (lf 106113677861009) (lf 1008913530189774888) (lf 1062946276331012144) (lf 106113677861009)) (node (lf 12819226783) (lf 1135043455203901560) (lf 12819226783) (lf 12819226783)) (node (lf 130307497435301) (lf 1112496869495832588) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 7527046286980976582794) (lf 3277151) (lf 792711605111881742) (lf 7527046286980976582794)) (node (lf 11879653543) (lf 1008913530995081268) (lf 11879653543) (lf 11879653543)) (node (lf 15906480325) (lf 6641611578635998052380) (lf 15906480325) (lf 15906480325)) (node (lf 9298226494919463764140) (lf 13154803780) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1253401) (lf 95667176431662) (lf 999883785980477466) (lf 1253401)) (node (lf 132503030849705) (lf 1026938372113596502) (lf 132503030849705) (lf 132503030849705)) (node (lf 14430150809) (lf 1080987066475216926) (lf 14430150809) (lf 14430150809)) (node (lf 16980549861) (lf 135804451029084) (lf 16980549861) (lf 16980549861))) (node (node (lf 18144022454295) (lf 878300893853155356) (lf 8191237164420267802660) (lf 18144022454295)) (node (lf 4362543145) (lf 1134992877669023772) (lf 4362543145) (lf 4362543145)) (node (lf 140202833862863) (lf 9150593969139103825978) (lf 140202833862863) (lf 140202833862863)) (node (lf 1148555360443547838) (lf 8191237149027105013768) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 1155205) (lf 3424567) (lf 990868890010042380) (lf 1155205)) (node (lf 29139809902627) (lf 878300894926897196) (lf 990899676335702084) (lf 29139809902627)) (node (lf 12953460897) (lf 6641539518842936737816) (lf 12953460897) (lf 12953460897)) (node (lf 16712081639) (lf 806232303759261710) (lf 16712081639) (lf 16712081639))) (node (node (lf 97316511015053) (lf 3178861) (lf 78073916080142) (lf 97316511015053)) (node (lf 59926403915789) (lf 1008908580441292858) (lf 59926403915789) (lf 59926403915789)) (node (lf 7449731087) (lf 9297996768450533867548) (lf 7449731087) (lf 7449731087)) (node (lf 9372026984762366017742) (lf 16577839214) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 12416393353) (lf 125357412974692) (lf 10738073632) (lf 12416393353)) (node (lf 8855301943827497320592) (lf 131956429316192) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 8255152219) (lf 1080987067146305576) (lf 8255152219) (lf 8255152219)) (node (lf 1693423836756623476) (lf 6051171642093026263048) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 122606352326807) (lf 1134992877333479452) (lf 8707863092075386617892) (lf 122606352326807)) (node (lf 1414164371814629402) (lf 1116985076229275688) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 53332690051105) (lf 1135039061720793172) (lf 53332690051105) (lf 53332690051105)) (node (lf 3416479) (lf 8707854069482969071624) (lf 3416479) (lf 3416479)))) (node (node (node (lf 11208351879) (lf 3195205) (lf 6051225688587089690638) (lf 11208351879)) (node (lf 125906229436549) (lf 1144008872681259052) (lf 8590590022) (lf 125906229436549)) (node (lf 1026937276495052932) (lf 8486340027006813945880) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8255283307) (lf 1112510064575086618) (lf 8255283307) (lf 8255283307))) (node (node (lf 5570256915) (lf 3408249) (lf 738675006653104154) (lf 5570256915)) (node (lf 61026049777679) (lf 1008911878976176192) (lf 61026049777679) (lf 61026049777679)) (node (lf 1531287650685304900) (lf 1080990364875931676) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 1007667) (lf 1062957276212330564) (lf 1007667) (lf 1007667))) (node (node (lf 8043618172539944263818) (lf 878294296514854936) (lf 87966299504672) (lf 8043618172539944263818)) (node (lf 1387172460461703204) (lf 1144039662764933220) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 68725987057749) (lf 9298113870836938735660) (lf 68725987057749) (lf 68725987057749)) (node (lf 17114816747) (lf 8117288043145546956808) (lf 17114816747) (lf 17114816747))) (node (node (lf 1318945) (lf 954849991749959710) (lf 129755526299716) (lf 1318945)) (node (lf 12953493677) (lf 1008908580776837178) (lf 12953493677) (lf 12953493677)) (node (lf 1859683) (lf 806222407751811080) (lf 1859683) (lf 1859683)) (node (lf 3260687) (lf 84671790792716) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 286739) (lf 3211553) (lf 90169349013516) (lf 286739)) (node (lf 88521357598865) (lf 878297596123529256) (lf 130857722298476) (lf 88521357598865)) (node (lf 4228341807) (lf 131956428898400) (lf 4228341807) (lf 4228341807)) (node (lf 15369789605) (lf 1062947927477813256) (lf 15369789605) (lf 15369789605))) (node (node (lf 1269899) (lf 3359063) (lf 8707601871202370748430) (lf 1269899)) (node (lf 8486285992611741450374) (lf 1116999921649516590) (lf 130850474541136) (lf 8486285992611741450374)) (node (lf 1679499) (lf 1080956280014962716) (lf 1679499) (lf 1679499)) (node (lf 139104127639781) (lf 1112496871106445348) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 2080579607) (lf 107215269134347) (lf 882790194729222170) (lf 2080579607)) (node (lf 35737416622125) (lf 1035944471856726100) (lf 35737416622125) (lf 35737416622125)) (node (lf 52232641372183) (lf 8264952079822667284510) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121131093) (lf 129754385449040) (lf 8121131093) (lf 8121131093))) (node (node (lf 14832345243) (lf 131954482806808) (lf 129753378816036) (lf 14832345243)) (node (lf 1564839) (lf 1144052856904466556) (lf 1564839) (lf 1564839)) (node (lf 69825498701911) (lf 9298167915131978907694) (lf 69825498701911) (lf 69825498701911)) (node (lf 2089087) (lf 129751499767816) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1597587) (lf 3178801) (lf 7231916387398939181068) (lf 1597587)) (node (lf 7084274890716363292816) (lf 1035935127954047016) (lf 1062946276331094064) (lf 7084274890716363292816)) (node (lf 70922862583857) (lf 6198808653873847435288) (lf 70922862583857) (lf 70922862583857)) (node (lf 61029808136231) (lf 98415686582284) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 9961593105863866925062) (lf 3440993) (lf 882783596988366862) (lf 9961593105863866925062)) (node (lf 101716168319113) (lf 131953476067380) (lf 101716168319113) (lf 101716168319113)) (node (lf 15906480269) (lf 8486285986010308657180) (lf 15906480269) (lf 15906480269)) (node (lf 69826438291503) (lf 1466438) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1261038683667218440) (lf 102264246198330) (lf 8191345245313766752282) (lf 1261038683667218440)) (node (lf 97318390276241) (lf 131955758227542) (lf 97318390276241) (lf 97318390276241)) (node (lf 16711950549) (lf 8412490009113151242280) (lf 16711950549) (lf 16711950549)) (node (lf 16443547829) (lf 6051162634893771505672) (lf 16443547829) (lf 16443547829))) (node (node (lf 52229017165847) (lf 954870333855924252) (lf 990882084149575716) (lf 52229017165847)) (node (lf 8120639529) (lf 954849992085504030) (lf 8120639529) (lf 8120639529)) (node (lf 140202699579599) (lf 9298194943326812946490) (lf 140202699579599) (lf 140202699579599)) (node (lf 70927023841377) (lf 74772159971336) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 1613957) (lf 3359035) (lf 76974404452364) (lf 1613957)) (node (lf 55528894308389) (lf 963877534184423468) (lf 107760730112068) (lf 55528894308389)) (node (lf 565315) (lf 6862945483724127797272) (lf 565315) (lf 565315)) (node (lf 16175112361) (lf 135799216062478) (lf 16175112361) (lf 16175112361))) (node (node (lf 88520417976457) (lf 3309933) (lf 8707854072781503954958) (lf 88520417976457)) (node (lf 11879686285) (lf 1035930178205564986) (lf 11879686285) (lf 11879686285)) (node (lf 184724396580942) (lf 8412670146501176623132) (lf 184724396580942) (lf 184724396580942)) (node (lf 9372026984762097385646) (lf 882803945067020336) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10805780617) (lf 16107307147) (lf 130852622024736) (lf 10805780617)) (node (lf 434227) (lf 1135030264486920288) (lf 434227) (lf 434227)) (node (lf 14967087323) (lf 1144046258022760488) (lf 14967087323) (lf 14967087323)) (node (lf 2040053) (lf 5903651732698609958920) (lf 2040053) (lf 2040053))) (node (node (lf 87421577519247) (lf 756691608145297438) (lf 1062939680603734052) (lf 87421577519247)) (node (lf 16845856923) (lf 963864887921655852) (lf 16845856923) (lf 16845856923)) (node (lf 70925010313297) (lf 9150621006130030886998) (lf 70925010313297) (lf 70925010313297)) (node (lf 3547567) (lf 999873892657643528) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9740061028098481635332) (lf 3227975) (lf 693632412638461966) (lf 9740061028098481635332)) (node (lf 8412526037914533249156) (lf 837765197531136046) (lf 120954869743686) (lf 8412526037914533249156)) (node (lf 6912794631) (lf 9298122867041077215256) (lf 6912794631) (lf 6912794631)) (node (lf 15906726115) (lf 1112519960179884058) (lf 15906726115) (lf 15906726115))) (node (node (lf 10403111059) (lf 3506553) (lf 96767358402586) (lf 10403111059)) (node (lf 11142328850567594819598) (lf 1035933476740448320) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1745107) (lf 9298275991627431346204) (lf 1745107) (lf 1745107)) (node (lf 2023669) (lf 12013142086) (lf 2023669) (lf 2023669))) (node (node (lf 18143888236557) (lf 878297595049787416) (lf 999887084515360800) (lf 18143888236557)) (node (lf 16443154597) (lf 1117019164512288870) (lf 16443154597) (lf 16443154597)) (node (lf 12839492374438441861204) (lf 9371909854331165917228) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 9372081034554964132026) (lf 720650715760164872) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 35736342749209) (lf 1008893187278503966) (lf 14764703814) (lf 35736342749209)) (node (lf 16980123821) (lf 1135009370343440442) (lf 16980123821) (lf 16980123821)) (node (lf 15772459235) (lf 806234502379896840) (lf 15772459235) (lf 15772459235)) (node (lf 3408153) (lf 693631313797922828) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1138821) (lf 3227941) (lf 738667310071709708) (lf 1138821)) (node (lf 123705863954577) (lf 878304193193394216) (lf 882802289357127728) (lf 123705863954577)) (node (lf 8523341855) (lf 1117018061578109028) (lf 8523341855) (lf 8523341855)) (node (lf 16443613413) (lf 806229005090111500) (lf 16443613413) (lf 16443613413))) (node (node (lf 1206988891270258698) (lf 3490135) (lf 9530032142) (lf 1206988891270258698)) (node (lf 26940786647049) (lf 837768496066019380) (lf 26940786647049) (lf 26940786647049)) (node (lf 1695883) (lf 6862963500321660567580) (lf 1695883) (lf 1695883)) (node (lf 139104396091565) (lf 90167940087844) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10671562903) (lf 85771571781660) (lf 882790197950447642) (lf 10671562903)) (node (lf 1369121227842879528) (lf 1117009265149542484) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 12618104422856248573974) (lf 8412553054010376405022) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8389566517) (lf 130849870561360) (lf 8389566517) (lf 8389566517))) (node (node (lf 10805813389) (lf 1135014318682636312) (lf 792723699068698660) (lf 10805813389)) (node (lf 2023591) (lf 756690508969213980) (lf 2023591) (lf 2023591)) (node (lf 69825364418591) (lf 8412553066105004310580) (lf 69825364418591) (lf 69825364418591)) (node (lf 115457138711704186634747966) (lf 792708305905909768) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 872488965) (lf 3375413) (lf 8781442889593360089100) (lf 872488965)) (node (lf 8265006124671490523280) (lf 1116999921246863400) (lf 8781641067768174051376) (lf 8265006124671490523280)) (node (lf 11806208975238511067168) (lf 7084252369413516525592) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 13208400242012120989734) (lf 1112510063635562508) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 113810124972175) (lf 3391845) (lf 8707745986390446866446) (lf 113810124972175)) (node (lf 12416589993) (lf 1135014320561684532) (lf 12416589993) (lf 12416589993)) (node (lf 6376005711) (lf 9371729701549977747484) (lf 6376005711) (lf 6376005711)) (node (lf 13503584176538181550126) (lf 974928) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 10268893321) (lf 116557897359444) (lf 7231862355198526914592) (lf 10268893321)) (node (lf 132503030833297) (lf 1135024766928781398) (lf 132503030833297) (lf 132503030833297)) (node (lf 136354475983060) (lf 6862999535715749363752) (lf 136354475983060) (lf 136354475983060)) (node (lf 1040503) (lf 630578719320277000) (lf 1040503) (lf 1040503))) (node (node (lf 52231030431759) (lf 1008913529384468508) (lf 90168543985700) (lf 52231030431759)) (node (lf 12416622745) (lf 1116979578671136798) (lf 12416622745) (lf 12416622745)) (node (lf 8265145767599913156766) (lf 1117024661869101120) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 70927023611969) (lf 1071931485487415304) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 4764803079) (lf 3506491) (lf 1071933684510752780) (lf 4764803079)) (node (lf 88255274414894044227608610) (lf 1026927928967725100) (lf 990899678751719492) (lf 88255274414894044227608610)) (node (lf 1859779) (lf 6862999526919656341528) (lf 1859779) (lf 1859779)) (node (lf 1117024664420122792) (lf 806234503587856410) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 6493974569610265067656) (lf 3285391) (lf 87971265249306) (lf 6493974569610265067656)) (node (lf 15906218149) (lf 1116999922454822970) (lf 15906218149) (lf 15906218149)) (node (lf 14430134419) (lf 8486466129995403804700) (lf 14430134419) (lf 14430134419)) (node (lf 16175194289) (lf 1112519961656279088) (lf 16175194289) (lf 16175194289))) (node (node (lf 32437673631771) (lf 138548129915004) (lf 792721500716531744) (lf 32437673631771)) (node (lf 1482931) (lf 1035953271707844708) (lf 1482931) (lf 1482931)) (node (lf 14967070931) (lf 9297996777246626889772) (lf 14967070931) (lf 14967070931)) (node (lf 8389615707) (lf 693629114103578632) (lf 8389615707) (lf 8389615707))) (node (node (lf 122606218043535) (lf 783713205909569566) (lf 120958090969136) (lf 122606218043535)) (node (lf 12953542813) (lf 131952939237420) (lf 12953542813) (lf 12953542813)) (node (lf 12986944728738600452128) (lf 1117024664016584800) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3195149) (lf 78074720927756) (lf 3195149) (lf 3195149)))) (node (node (node (lf 6198790635083801870468) (lf 3195211) (lf 7231844330904412749838) (lf 6198790635083801870468)) (node (lf 3154452519) (lf 954870335063883822) (lf 1071986461069115462) (lf 3154452519)) (node (lf 5436399625) (lf 6641539521041959993372) (lf 5436399625) (lf 5436399625)) (node (lf 1941613) (lf 16577200160) (lf 1941613) (lf 1941613))) (node (node (lf 12147990681) (lf 3375485) (lf 120956614574106) (lf 12147990681)) (node (lf 131404458762415) (lf 1116998270033264704) (lf 131404458762415) (lf 131404458762415)) (node (lf 14832804037) (lf 1080956280149180446) (lf 14832804037) (lf 14832804037)) (node (lf 2056439) (lf 120954265763910) (lf 2056439) (lf 2056439))) (node (node (lf 1279039888305635340) (lf 878304192119652376) (lf 8191345248612301635616) (lf 1279039888305635340)) (node (lf 466967) (lf 1144040762276560998) (lf 466967) (lf 466967)) (node (lf 139103322218709) (lf 9371954890327439704108) (lf 139103322218709) (lf 139103322218709)) (node (lf 68727329366109) (lf 738665110377365512) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 53328528777241) (lf 1035914785042776094) (lf 1048646) (lf 53328528777241)) (node (lf 16980025501) (lf 1116998270368809024) (lf 16980025501) (lf 16980025501)) (node (lf 8634112179769926238370) (lf 806241099449761800) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3522841) (lf 8781343810401557757964) (lf 3522841) (lf 3522841)))))) (node (node (node (node (node (lf 155653) (lf 3375389) (lf 7231844329804901122060) (lf 155653)) (node (lf 87046201075363972919820312) (lf 1134993976845107230) (lf 1048656) (lf 87046201075363972919820312)) (node (lf 1135012671697289372) (lf 1117009265485086804) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 64328745918501) (lf 98415418064904) (lf 64328745918501) (lf 64328745918501))) (node (node (lf 756688309946753156) (lf 3211601) (lf 90169483231246) (lf 756688309946753156)) (node (lf 11342766215) (lf 1026916381881040942) (lf 1071977664975962192) (lf 11342766215)) (node (lf 876623) (lf 9371657643955939688476) (lf 876623) (lf 876623)) (node (lf 1639378441399517284) (lf 135800424022048) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 810733705035399300) (lf 3539325) (lf 792718201510559770) (lf 810733705035399300)) (node (lf 1071961176731410598) (lf 1144021520621748288) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 2007253) (lf 9150359766565317345310) (lf 2007253) (lf 2007253)) (node (lf 1859795) (lf 130853897093190) (lf 1859795) (lf 1859795))) (node (node (lf 10805813403) (lf 963853892469833752) (lf 8781713116566119088160) (lf 10805813403)) (node (lf 1564857) (lf 139654083993726) (lf 1564857) (lf 1564857)) (node (lf 9298167940976811344028) (lf 9372062976718496792620) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 16980599021) (lf 738665114269679624) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 1204359) (lf 3457321) (lf 9395814412) (lf 1204359)) (node (lf 106113677893777) (lf 963862688562855976) (lf 96762392526896) (lf 106113677893777)) (node (lf 12819325103) (lf 136355549151352) (lf 12819325103) (lf 12819325103)) (node (lf 15369543845) (lf 12013633548) (lf 15369543845) (lf 15369543845))) (node (node (lf 6346382602072256233604) (lf 3342685) (lf 9530507278) (lf 6346382602072256233604)) (node (lf 92919941079177) (lf 954870335466537012) (lf 92919941079177) (lf 92919941079177)) (node (lf 1925259) (lf 9150359765465805717532) (lf 1925259) (lf 1925259)) (node (lf 9298240007368016167084) (lf 135800692932644) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 14429708439) (lf 107213659177000) (lf 1071941381092065306) (lf 14429708439)) (node (lf 132503030849709) (lf 1144030866671910996) (lf 132503030849709) (lf 132503030849709)) (node (lf 1108007568553951382) (lf 9150548917749667250206) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16712114405) (lf 1071977669606621276) (lf 16712114405) (lf 16712114405))) (node (node (lf 1810589) (lf 756690508633669660) (lf 882795691616272420) (lf 1810589)) (node (lf 3825639465) (lf 1026906486611935260) (lf 3825639465) (lf 3825639465)) (node (lf 140202833862875) (lf 9298167918430513791028) (lf 140202833862875) (lf 140202833862875)) (node (lf 140203773386943) (lf 882780298453483528) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1122437) (lf 3522869) (lf 8707745985290935238668) (lf 1122437)) (node (lf 15235080355) (lf 783720902490964012) (lf 1062957271447289924) (lf 15235080355)) (node (lf 106115691323553) (lf 9297861658262689251352) (lf 106115691323553) (lf 106115691323553)) (node (lf 16175128805) (lf 98415686975500) (lf 16175128805) (lf 16175128805))) (node (node (lf 7600842271574514024582) (lf 3457383) (lf 999877188910628878) (lf 7600842271574514024582)) (node (lf 26941055082509) (lf 954865384912748602) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302181903) (lf 8486340029205837201436) (lf 5302181903) (lf 5302181903)) (node (lf 140203907735759) (lf 14899634270) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10805780617) (lf 123154966773827) (lf 96767761055776) (lf 10805780617)) (node (lf 7084346957107568115856) (lf 1035951068926492768) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 136354475966616) (lf 1080969474959999016) (lf 136354475966616) (lf 136354475966616)) (node (lf 2023655) (lf 8781280757807751200776) (lf 2023655) (lf 2023655))) (node (node (lf 105014166282395) (lf 131954482839580) (lf 90168544067620) (lf 105014166282395)) (node (lf 16711622825) (lf 963862688898400296) (lf 16711622825) (lf 16711622825)) (node (lf 1843297) (lf 9150593983432754987092) (lf 1843297) (lf 1843297)) (node (lf 14167680482238421270592) (lf 1071931485487497224) (lf 14167680482238421270592) (lf 14167680482238421270592)))) (node (node (node (lf 10134560903) (lf 3440961) (lf 990868892426141708) (lf 10134560903)) (node (lf 99517413531813) (lf 1116999921515298860) (lf 122052099571782) (lf 99517413531813)) (node (lf 1026937276964839618) (lf 7896044216647034552344) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1925227) (lf 135800021368858) (lf 1925227) (lf 1925227))) (node (node (lf 792721505079361672) (lf 3424627) (lf 6493992588950267789338) (lf 792721505079361672)) (node (lf 26941189316623) (lf 954870336271843392) (lf 26941189316623) (lf 26941189316623)) (node (lf 64327672045637) (lf 1080987066340999196) (lf 64327672045637) (lf 64327672045637)) (node (lf 958547) (lf 1112510067393658948) (lf 958547) (lf 958547))) (node (node (lf 120407194837147) (lf 878287699444989976) (lf 8191237162221244547104) (lf 120407194837147)) (node (lf 11363716797751741530148) (lf 1135032459752079460) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 9224371956933029675162) (lf 7896161321232462676012) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599019) (lf 6493974564656153624584) (lf 16980599019) (lf 16980599019))) (node (node (lf 8191210140627843104910) (lf 878304192522305566) (lf 13153992772) (lf 8191210140627843104910)) (node (lf 12550774941) (lf 131953073455150) (lf 12550774941) (lf 12550774941)) (node (lf 15101321377) (lf 1144050660901109880) (lf 15101321377) (lf 15101321377)) (node (lf 3162383) (lf 8190993956846249820172) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 155655) (lf 3440927) (lf 8707583855704349605900) (lf 155655)) (node (lf 88521357631641) (lf 774711504212951080) (lf 14764998748) (lf 88521357631641)) (node (lf 4362592303) (lf 1135024763506229334) (lf 4362592303) (lf 4362592303)) (node (lf 13134604253569890156580) (lf 990890333439754248) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 221195) (lf 3375445) (lf 738668409583337486) (lf 221195)) (node (lf 11745419399) (lf 131953073414190) (lf 122054381387856) (lf 11745419399)) (node (lf 1679555) (lf 6862945485923151052828) (lf 1679555) (lf 1679555)) (node (lf 1639378441399468076) (lf 12013830180) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 954862087519223940) (lf 3441023) (lf 8707655920994969059354) (lf 954862087519223940)) (node (lf 1071961176664227982) (lf 1008922877850550356) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16443416773) (lf 1080959578684112926) (lf 16443416773) (lf 16443416773)) (node (lf 2007157) (lf 120958292295760) (lf 2007157) (lf 2007157))) (node (node (lf 14832345243) (lf 1026927927625547800) (lf 11006509092) (lf 14832345243)) (node (lf 1564851) (lf 1144050654123114616) (lf 1564851) (lf 1564851)) (node (lf 1826911) (lf 8265096203806836424750) (lf 1826911) (lf 1826911)) (node (lf 16980549853) (lf 9127460872) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 1335435) (lf 3408175) (lf 129751768203276) (lf 1335435)) (node (lf 123705863905425) (lf 1026913083346157608) (lf 1071953475719970864) (lf 123705863905425)) (node (lf 17114325167) (lf 1144050654458658936) (lf 17114325167) (lf 17114325167)) (node (lf 134705543946405) (lf 76970511982604) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 7527046286980775231620) (lf 3318163) (lf 8117360104038119899150) (lf 7527046286980775231620)) (node (lf 11342766217) (lf 1026919680415924276) (lf 11342766217) (lf 11342766217)) (node (lf 13758931085) (lf 6862972507520915324956) (lf 13758931085) (lf 13758931085)) (node (lf 9298240007367613317292) (lf 13154312260) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10330428900450345598984) (lf 107214061830190) (lf 1062934181703188506) (lf 10330428900450345598984)) (node (lf 106114751783057) (lf 1026938375871692886) (lf 106114751783057) (lf 106114751783057)) (node (lf 16711950551) (lf 1144046257351671838) (lf 16711950551) (lf 16711950551)) (node (lf 16980549845) (lf 135804585246814) (lf 16980549845) (lf 16980549845))) (node (node (lf 18144022454287) (lf 864776899690758172) (lf 8707745998485074772004) (lf 18144022454287)) (node (lf 4362543129) (lf 756691608480841758) (lf 4362543129) (lf 4362543129)) (node (lf 140202833862815) (lf 8486529196882861523002) (lf 140202833862815) (lf 140202833862815)) (node (lf 1148553160883421374) (lf 8707745983091911983112) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 11074117765) (lf 3473719) (lf 999876089399001100) (lf 11074117765)) (node (lf 55528894275619) (lf 864785695783780396) (lf 999906875724660804) (lf 55528894275619)) (node (lf 106115288670369) (lf 6862900447727854010392) (lf 106115288670369) (lf 106115288670369)) (node (lf 16175128745) (lf 12013649934) (lf 16175128745) (lf 16175128745))) (node (node (lf 88520417992841) (lf 3195245) (lf 1071934784022380558) (lf 88520417992841)) (node (lf 11879686309) (lf 1008913531397734458) (lf 11879686309) (lf 11879686309)) (node (lf 16040845519) (lf 9371783744745506291740) (lf 16040845519) (lf 16040845519)) (node (lf 9372026984762366017710) (lf 1048627) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1253513) (lf 126453502009446) (lf 120957017227296) (lf 1253513)) (node (lf 8855301943827497287824) (lf 1117015862219309152) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 6241869851) (lf 9298167911833444024360) (lf 6241869851) (lf 6241869851)) (node (lf 13872528070710259515448) (lf 78074452492296) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 105014166282383) (lf 1135014318951071772) (lf 8781650068370359042084) (lf 105014166282383)) (node (lf 1414197357364863026) (lf 783720902826508332) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 70925010329681) (lf 9298276022413756923988) (lf 70925010329681) (lf 70925010329681)) (node (lf 3449251) (lf 8781641045777941495816) (lf 3449251) (lf 3449251)))) (node (node (node (lf 747680011046158471) (lf 3227973) (lf 84671925010446) (lf 747680011046158471)) (node (lf 6641602578041397330052) (lf 1144021519279570988) (lf 999920069864292422) (lf 6641602578041397330052)) (node (lf 8412670172895966150788) (lf 9150422813661565763608) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449960547) (lf 1112511164086730778) (lf 7449960547) (lf 7449960547))) (node (node (lf 1237139) (lf 3424633) (lf 8117306067439661121562) (lf 1237139)) (node (lf 11142112670088899641358) (lf 1008913531800387648) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1531287651155091524) (lf 1117024659453181980) (lf 1531287651155091524) (lf 1531287651155091524)) (node (lf 811091) (lf 1112518863486812228) (lf 811091) (lf 811091))) (node (node (lf 8043618171440365453450) (lf 774702708119928856) (lf 990879885126320160) (lf 8043618171440365453450)) (node (lf 12416622757) (lf 131956831510630) (lf 12416622757) (lf 12416622757)) (node (lf 53332555767837) (lf 9371900847131911159852) (lf 53332555767837) (lf 53332555767837)) (node (lf 17114816731) (lf 8191075019440519381000) (lf 17114816731) (lf 17114816731))) (node (node (lf 18144022470681) (lf 954870333990141982) (lf 130855037943876) (lf 18144022470681)) (node (lf 12953493661) (lf 1026922979286351930) (lf 12953493661) (lf 12953493661)) (node (lf 6913040483) (lf 806229004821676040) (lf 6913040483) (lf 6913040483)) (node (lf 3293455) (lf 6493947545257412608012) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 548883) (lf 3277089) (lf 6493992581253686394892) (lf 548883)) (node (lf 106113677910169) (lf 810740301231980584) (lf 15838740588) (lf 106113677910169)) (node (lf 4228341791) (lf 1117015862554853472) (lf 4228341791) (lf 4228341791)) (node (lf 130307497681093) (lf 1071955126732570632) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 1155085) (lf 3408215) (lf 738668412804562958) (lf 1155085)) (node (lf 1384489) (lf 1135002772938129454) (lf 8781650099156684619868) (lf 1384489)) (node (lf 1695939) (lf 9150341751067296202780) (lf 1695939) (lf 1695939)) (node (lf 139104396091621) (lf 98417297113124) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5838675991) (lf 125353654517827) (lf 8117450182627737239578) (lf 5838675991)) (node (lf 35737416622121) (lf 1035944475614822484) (lf 35737416622121) (lf 35737416622121)) (node (lf 12618104422856248672326) (lf 8486313008707584557086) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 8121131061) (lf 135805524607056) (lf 8121131061) (lf 8121131061))) (node (node (lf 10805813389) (lf 1116976279800709144) (lf 130852890460196) (lf 10805813389)) (node (lf 1564823) (lf 774702708455473176) (lf 1564823) (lf 1564823)) (node (lf 53332690001951) (lf 1135039059170656302) (lf 53332690001951) (lf 53332690001951)) (node (lf 70927023726687) (lf 130851011411976) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 1597603) (lf 3211569) (lf 792710504929165324) (lf 1597603)) (node (lf 8264866511433774596240) (lf 131952670761000) (lf 1071953475720052784) (lf 8264866511433774596240)) (node (lf 70922862583841) (lf 6420169582758764707864) (lf 70922862583841) (lf 70922862583841)) (node (lf 13208400242012121219142) (lf 135799081926668) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 9961593105864873598986) (lf 3514795) (lf 882783597659455502) (lf 9961593105864873598986)) (node (lf 12416524453) (lf 131954483036212) (lf 12416524453) (lf 12416524453)) (node (lf 1062970472097415308) (lf 1080959578549895196) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 13503584176538450182222) (lf 2023494) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 10330428900450345598984) (lf 107214867136570) (lf 8781641055673546145818) (lf 10330428900450345598984)) (node (lf 132503030833321) (lf 1117010364661170262) (lf 132503030833321) (lf 132503030833321)) (node (lf 15101239449) (lf 1080958479843557416) (lf 15101239449) (lf 15101239449)) (node (lf 16443416757) (lf 76974940848136) (lf 16443416757) (lf 16443416757))) (node (node (lf 52229017165839) (lf 963856091493089308) (lf 999889283538534436) (lf 52229017165839)) (node (lf 8120639513) (lf 963857191340261406) (lf 8120639513) (lf 8120639513)) (node (lf 140202699579551) (lf 9298276008120105762874) (lf 140202699579551) (lf 140202699579551)) (node (lf 70927023841345) (lf 990866690986786824) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 13221798021) (lf 3391803) (lf 990868890010124300) (lf 13221798021)) (node (lf 55528894341157) (lf 1008900883859898412) (lf 8191345268403510935620) (lf 55528894341157)) (node (lf 581699) (lf 1080956279746527256) (lf 581699) (lf 581699)) (node (lf 16711983273) (lf 990890333842407438) (lf 16711983273) (lf 16711983273))) (node (node (lf 97316510998665) (lf 3342701) (lf 990869991937769486) (lf 97316510998665)) (node (lf 15906250925) (lf 131953878720570) (lf 15906250925) (lf 15906250925)) (node (lf 5839167571) (lf 1080980469271134236) (lf 5839167571) (lf 5839167571)) (node (lf 9372022478413690945710) (lf 1112496871911751728) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 12416458905) (lf 16107724944) (lf 10738466848) (lf 12416458905)) (node (lf 483379) (lf 1144037459983581280) (lf 483379) (lf 483379)) (node (lf 14832853203) (lf 7822257251347178405932) (lf 14832853203) (lf 14832853203)) (node (lf 2039993) (lf 6051225685288554807304) (lf 2039993) (lf 2039993))) (node (node (lf 122606218076311) (lf 878294296917508126) (lf 107763951239216) (lf 122606218076311)) (node (lf 1126004372998078618) (lf 1008900884195442732) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 53332555735073) (lf 9298185957018279116896) (lf 53332555735073) (lf 53332555735073)) (node (lf 3383707) (lf 8781713103371979554824) (lf 3383707) (lf 3383707)))) (node (node (node (lf 84122371432583) (lf 3490121) (lf 693632413309550606) (lf 84122371432583)) (node (lf 8412526040113556504708) (lf 878304193596047406) (lf 1062971565098647622) (lf 8412526040113556504708)) (node (lf 98531217821735768159698950) (lf 1080987066072563736) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16846266603) (lf 806234503990509600) (lf 16846266603) (lf 16846266603))) (node (node (lf 14161207443) (lf 3539321) (lf 107762474844186) (lf 14161207443)) (node (lf 97318524477583) (lf 1035935129564659776) (lf 97318524477583) (lf 97318524477583)) (node (lf 121510330785989) (lf 9372080982320913285148) (lf 121510330785989) (lf 121510330785989)) (node (lf 2056437) (lf 16576544838) (lf 2056437) (lf 2056437))) (node (node (lf 51129505521691) (lf 810731505138958360) (lf 1062937480238071840) (lf 51129505521691)) (node (lf 2007221) (lf 1135033559263707238) (lf 2007221) (lf 2007221)) (node (lf 12839366271999406669852) (lf 1080987067414741036) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2072701) (lf 90169080578056) (lf 2072701) (lf 2072701))) (node (node (lf 53328528793625) (lf 1008913529518686238) (lf 14898937926) (lf 53328528793625)) (node (lf 16980123805) (lf 1144016569598197818) (lf 16980123805) (lf 16980123805)) (node (lf 15369789603) (lf 1112479277041090568) (lf 15369789603) (lf 15369789603)) (node (lf 3424537) (lf 8117261023746805940236) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1204357) (lf 3309861) (lf 8117306059743079727116) (lf 1204357)) (node (lf 123708011454623) (lf 864783496760524840) (lf 8117450194722365145136) (lf 123708011454623)) (node (lf 12953575611) (lf 1135032460087623780) (lf 12953575611) (lf 12953575611)) (node (lf 15906676933) (lf 1112473779751305228) (lf 15906676933) (lf 15906676933))) (node (node (lf 9887652997285959254020) (lf 3178845) (lf 9530114062) (lf 9887652997285959254020)) (node (lf 10920724719606218145828) (lf 878304193998700596) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1794243) (lf 7822194192156302082076) (lf 1794243) (lf 1794243)) (node (lf 132507057627309) (lf 135800692539428) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10268893319) (lf 107212853870620) (lf 84667764621338) (lf 10268893319)) (node (lf 1369129474381430828) (lf 1117009268907638868) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14967038163) (lf 8486340030305348829214) (lf 14967038163) (lf 14967038163)) (node (lf 7852564565) (lf 135805658841168) (lf 7852564565) (lf 7852564565))) (node (node (lf 121506840682637) (lf 1143997877564981272) (lf 792723699739787300) (lf 121506840682637)) (node (lf 2023575) (lf 774704907478728732) (lf 2023575) (lf 2023575)) (node (lf 105785658228184424664186958) (lf 8486340042399976734772) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 115457138711704186634616894) (lf 792708306576998408) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 2483134469) (lf 3391797) (lf 882782497476739084) (lf 2483134469)) (node (lf 1335331) (lf 1134999474403246120) (lf 8781650074967428808752) (lf 1335331)) (node (lf 11806492703664705568816) (lf 7895909108658213191704) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 16040911075) (lf 999897532962947084) (lf 16040911075) (lf 16040911075))) (node (node (lf 6420178585566483398790) (lf 3457381) (lf 8781532962685419290638) (lf 6420178585566483398790)) (node (lf 11879653513) (lf 1144013270727770164) (lf 11879653513) (lf 11879653513)) (node (lf 7449747535) (lf 6862999529118679597084) (lf 7449747535) (lf 7449747535)) (node (lf 140203907735787) (lf 2023504) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1253527) (lf 116561319952468) (lf 738678304516898848) (lf 1253527)) (node (lf 106114751733905) (lf 1144031962425442390) (lf 106114751733905) (lf 106114751733905)) (node (lf 123159665344664) (lf 7084360464600666636328) (lf 123159665344664) (lf 123159665344664)) (node (lf 974951) (lf 630578719991365640) (lf 974951) (lf 974951))) (node (node (lf 86441664369572614550798358) (lf 1026906486276390940) (lf 990882084149657636) (lf 86441664369572614550798358)) (node (lf 12953526441) (lf 1134993977180651550) (lf 12953526441) (lf 12953526441)) (node (lf 9371954918371161194654) (lf 1135039060378615872) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 70926889590881) (lf 74775381196808) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 1543626759) (lf 3522875) (lf 76974404534284) (lf 1543626759)) (node (lf 88255274378863047984037892) (lf 1035935128222482476) (lf 8781650085962545086532) (lf 88255274378863047984037892)) (node (lf 1613893) (lf 7896017195049270280216) (lf 1613893) (lf 1613893)) (node (lf 131956832239784) (lf 12013748250) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 720655664502898824) (lf 3309935) (lf 7231844337501482516506) (lf 720655664502898824)) (node (lf 130303739076749) (lf 1135009370007896122) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698569875) (lf 1080981568782778396) (lf 14698569875) (lf 14698569875)) (node (lf 16175177905) (lf 107764152582212) (lf 16175177905) (lf 16175177905))) (node (node (lf 32437673615379) (lf 138551552508028) (lf 8117360113933724549152) (lf 32437673615379)) (node (lf 1532083) (lf 131956697292900) (lf 1532083) (lf 1532083)) (node (lf 16846151899) (lf 9371783753541599313964) (lf 16846151899) (lf 16846151899)) (node (lf 8389615675) (lf 693629114774667272) (lf 8389615675) (lf 8389615675))) (node (node (lf 122608365592719) (lf 783713201077731358) (lf 122057602613296) (lf 122608365592719)) (node (lf 16980123835) (lf 1116987275252531244) (lf 16980123835) (lf 16980123835)) (node (lf 12987084341976450695200) (lf 1135039062526099552) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3244301) (lf 6493893502061884063756) (lf 3244301) (lf 3244301)))) (node (node (node (lf 684626317392527492) (lf 3260747) (lf 720654010402734094) (lf 684626317392527492)) (node (lf 6912548903) (lf 963865987097739310) (lf 129750962896966) (lf 6912548903)) (node (lf 5436383241) (lf 6862900449926877265948) (lf 5436383241) (lf 5436383241)) (node (lf 68726792478821) (lf 792721498770374688) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 14295474329) (lf 3391869) (lf 122056126218266) (lf 14295474329)) (node (lf 131403519221903) (lf 1116999922857476160) (lf 131403519221903) (lf 131403519221903)) (node (lf 16443482325) (lf 7822194193255813709854) (lf 16443482325) (lf 16443482325)) (node (lf 2023651) (lf 135804450734150) (lf 2023651) (lf 2023651))) (node (node (lf 1279072873855819802) (lf 864774700667502616) (lf 8781641058972081029152) (lf 1279072873855819802)) (node (lf 417815) (lf 136355549110392) (lf 417815) (lf 417815)) (node (lf 139103322218653) (lf 1117024660526923820) (lf 139103322218653) (lf 139103322218653)) (node (lf 14020102025499227619436) (lf 738665111048454152) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 53330676293661) (lf 131951999672350) (lf 14764703824) (lf 53330676293661)) (node (lf 16979959965) (lf 1135012668878323776) (lf 16979959965) (lf 16979959965)) (node (lf 1876069) (lf 882780298319126536) (lf 1876069) (lf 1876069)) (node (lf 3162395) (lf 693631317019148300) (lf 3162395) (lf 3162395)))))) (node (node (node (node (node (lf 286725) (lf 3391773) (lf 720652910891106316) (lf 286725)) (node (lf 10625756967207516225564) (lf 1135014319085289502) (lf 122060555403356) (lf 10625756967207516225564)) (node (lf 1135009372759752860) (lf 1135023663994601556) (lf 1135009372759752860) (lf 1135009372759752860)) (node (lf 59930162274341) (lf 135798813409288) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 1138699) (lf 3260753) (lf 6493992582353198022670) (lf 1138699)) (node (lf 15503532199) (lf 1026927929101942830) (lf 120954869743696) (lf 15503532199)) (node (lf 876635) (lf 6346436651858344083484) (lf 876635) (lf 876635)) (node (lf 1639370194860933164) (lf 135800424103968) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 954848893111255172) (lf 3359103) (lf 792718202181648410) (lf 954848893111255172)) (node (lf 1071953480082833550) (lf 963886877818667092) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 134705007206597) (lf 9297933719155262193694) (lf 134705007206597) (lf 134705007206597)) (node (lf 1859763) (lf 12013535302) (lf 1859763) (lf 1859763))) (node (node (lf 121506840682651) (lf 1008889888743620632) (lf 96768029491236) (lf 121506840682651)) (node (lf 1515687) (lf 139654084452478) (lf 1515687) (lf 1515687)) (node (lf 9298167940976811278492) (lf 9372080991117006307372) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 16980599005) (lf 96766150443016) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 1335431) (lf 3506473) (lf 9395896332) (lf 1335431)) (node (lf 123705863938193) (lf 963877533915988008) (lf 990888681219342384) (lf 123705863938193)) (node (lf 12819325087) (lf 138554572406908) (lf 12819325087) (lf 12819325087)) (node (lf 134706081079493) (lf 16577036300) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 7526974222789667537028) (lf 3162463) (lf 7231916388498450808846) (lf 7526974222789667537028)) (node (lf 11342766245) (lf 963869285632622644) (lf 11342766245) (lf 11342766245)) (node (lf 8634058124478226382986) (lf 9297933718055750565916) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 8855504637150434525356) (lf 12013928496) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14429642887) (lf 94567664803884) (lf 84670985846810) (lf 14429642887)) (node (lf 106114751783081) (lf 1008923973604081750) (lf 106114751783081) (lf 106114751783081)) (node (lf 15101255893) (lf 9298122870339612098590) (lf 15101255893) (lf 15101255893)) (node (lf 16712114389) (lf 1112519964609069148) (lf 16712114389) (lf 16712114389))) (node (node (lf 14832345229) (lf 878294296783290396) (lf 882795692287361060) (lf 14832345229)) (node (lf 3825639449) (lf 131951865495580) (lf 3825639449) (lf 3825639449)) (node (lf 140202833862871) (lf 9150548933142830039098) (lf 140202833862871) (lf 140202833862871)) (node (lf 1148555360443678942) (lf 882780299124572168) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 11074084997) (lf 3359031) (lf 8781532961585907662860) (lf 11074084997)) (node (lf 1017911383462019235) (lf 878297596391964716) (lf 1071964470836248644) (lf 1017911383462019235)) (node (lf 12953526449) (lf 6198817661073102192664) (lf 12953526449) (lf 12953526449)) (node (lf 16711999717) (lf 135799082319884) (lf 16711999717) (lf 16711999717))) (node (node (lf 79724190736521) (lf 3506535) (lf 1062927584633339918) (lf 79724190736521)) (node (lf 59926672416805) (lf 954870335869190202) (lf 59926672416805) (lf 59926672416805)) (node (lf 7449862223) (lf 1080966175619760156) (lf 7449862223) (lf 7449862223)) (node (lf 140203907735727) (lf 15839158380) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 12416458905) (lf 123158389719136) (lf 107762877497376) (lf 12416458905)) (node (lf 8855301943827497320616) (lf 1035951072684589152) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1794139) (lf 8265096200508301541416) (lf 1794139) (lf 1794139)) (node (lf 2023639) (lf 630578723212591112) (lf 2023639) (lf 2023639))) (node (node (lf 122606352326811) (lf 1116978478823964700) (lf 8191345250811324891172) (lf 122606352326811)) (node (lf 9150449853405299277976) (lf 1035920282936459304) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 53332690051153) (lf 9298167936022699835476) (lf 53332690051153) (lf 53332690051153)) (node (lf 3162371) (lf 74775381278728) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11208302727) (lf 3522881) (lf 8781650055176219508748) (lf 11208302727)) (node (lf 125905692598437) (lf 1135001673426501676) (lf 129749620490310) (lf 125905692598437)) (node (lf 954875284410613892) (lf 8264979098121896673304) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7449976939) (lf 135800021450778) (lf 7449976939) (lf 7449976939))) (node (node (lf 1204243) (lf 3252619) (lf 7231862351899992031258) (lf 1204243)) (node (lf 34637904994319) (lf 963875882702389312) (lf 34637904994319) (lf 34637904994319)) (node (lf 12544308438262509879364) (lf 9371954881531346681884) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1007715) (lf 999906881429028932) (lf 1007715) (lf 1007715))) (node (node (lf 6862900449933387776138) (lf 711652313336627224) (lf 8707745996286051516448) (lf 6862900449933387776138)) (node (lf 1387172460663054386) (lf 1135032463510175844) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 1810525) (lf 8265096202707324796972) (lf 1810525) (lf 1810525)) (node (lf 16980599003) (lf 720650711867850760) (lf 16980599003) (lf 16980599003))) (node (node (lf 8191210140627843072142) (lf 864777999202385950) (lf 120959433146436) (lf 8191210140627843072142)) (node (lf 16980074669) (lf 1116988374764159022) (lf 16980074669) (lf 16980074669)) (node (lf 15101304993) (lf 1144052859924365436) (lf 15101304993) (lf 15101304993)) (node (lf 3211535) (lf 8781289767206029213708) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 286727) (lf 3490079) (lf 8781370831999322030092) (lf 286727)) (node (lf 88521357631633) (lf 878296496611885096) (lf 130856782774366) (lf 88521357631633)) (node (lf 4362592287) (lf 1144031962760986710) (lf 4362592287) (lf 4362592287)) (node (lf 15906676963) (lf 1112510063367127048) (lf 15906676963) (lf 15906676963))) (node (node (lf 1155211) (lf 3391829) (lf 8117306060842591354894) (lf 1155211)) (node (lf 15503581351) (lf 131954482987054) (lf 1071986461069115472) (lf 15503581351)) (node (lf 1794253) (lf 7822176177757792567324) (lf 1794253) (lf 1794253)) (node (lf 132507057873125) (lf 792723702357032996) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 954862087519273092) (lf 3539327) (lf 8781442897289941483546) (lf 954862087519273092)) (node (lf 1450033) (lf 1026937272601968724) (lf 1450033) (lf 1450033)) (node (lf 1761367) (lf 6862999530218191224862) (lf 1761367) (lf 1761367)) (node (lf 8389599349) (lf 120954265763920) (lf 8389599349) (lf 8389599349))) (node (node (lf 10537361549) (lf 1035911486507892760) (lf 120957285662756) (lf 10537361549)) (node (lf 1466535) (lf 1144050657881211000) (lf 1466535) (lf 1466535)) (node (lf 69825498701915) (lf 9298113871936450363438) (lf 69825498701915) (lf 69825498701915)) (node (lf 16980484317) (lf 120955406614536) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 1597579) (lf 3440943) (lf 130851279847436) (lf 1597579)) (node (lf 123708011454617) (lf 1026927928699289640) (lf 990888681219424304) (lf 123708011454617)) (node (lf 17114325151) (lf 1144052853481914492) (lf 17114325151) (lf 17114325151)) (node (lf 9003074083391570215076) (lf 98415686500364) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1171471) (lf 3342687) (lf 8191147080333092323342) (lf 1171471)) (node (lf 97318121808009) (lf 1026927929504596020) (lf 97318121808009) (lf 97318121808009)) (node (lf 15906611405) (lf 7822203199355556839452) (lf 15906611405) (lf 15906611405)) (node (lf 1957999) (lf 16577495108) (lf 1957999) (lf 1957999))) (node (node (lf 1261025489527685128) (lf 98965711314996) (lf 1071941381092147226) (lf 1261025489527685128)) (node (lf 132504104607919) (lf 1035945571368353878) (lf 132504104607919) (lf 132504104607919)) (node (lf 15101255833) (lf 6862963506918730334248) (lf 15101255833) (lf 15101255833)) (node (lf 16980549813) (lf 5239505895649074839560) (lf 16980549813) (lf 16980549813))) (node (node (lf 52229017165851) (lf 878307490923020316) (lf 882795695508586532) (lf 52229017165851)) (node (lf 8120705081) (lf 774706006990356510) (lf 8120705081) (lf 8120705081)) (node (lf 140202699612375) (lf 9298185936127558189114) (lf 140202699612375) (lf 140202699612375)) (node (lf 9408965512754617893054) (lf 8781532959386884407304) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13221601413) (lf 3506487) (lf 1062926485121712140) (lf 13221601413)) (node (lf 29140078370853) (lf 878307491996762156) (lf 1062957271447371844) (lf 29140078370853)) (node (lf 869299194036617376) (lf 9150296712871999160344) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 16711999657) (lf 882803942785318926) (lf 16711999657) (lf 16711999657))) (node (node (lf 97316511015049) (lf 3244397) (lf 78073916162062) (lf 97316511015049)) (node (lf 97318390243469) (lf 1026922978950807610) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972559) (lf 8265006121918684200988) (lf 14966972559) (lf 14966972559)) (node (lf 8855513644349823500462) (lf 1466496) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1515673) (lf 126456924602470) (lf 122056528871456) (lf 1515673)) (node (lf 8855301943827363070096) (lf 1117015865977405536) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 6376087635) (lf 1117024660258488360) (lf 6376087635) (lf 6376087635)) (node (lf 1693419988264583224) (lf 639585919246123016) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 122606352326799) (lf 1144000076588236828) (lf 999889285820432420) (lf 122606352326799)) (node (lf 11585104751532957909018) (lf 837764098355052588) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 53332689952801) (lf 1080987070233313366) (lf 53332689952801) (lf 53332689952801)) (node (lf 3482023) (lf 990866693402886152) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1122313) (lf 3342661) (lf 6493947546356924235790) (lf 1122313)) (node (lf 8412526040113757855906) (lf 810743599766863918) (lf 1062970465587003462) (lf 8412526040113757855906)) (node (lf 6912860231) (lf 9297996766251510611992) (lf 6912860231) (lf 6912860231)) (node (lf 8255299691) (lf 1062947928685772826) (lf 8255299691) (lf 8255299691))) (node (node (lf 1269907) (lf 3449251) (lf 8707601877799440515098) (lf 1269907)) (node (lf 11142328850567662002214) (lf 1026926277485690944) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 14832804051) (lf 1135039057962696732) (lf 14832804051) (lf 14832804051)) (node (lf 679987) (lf 1112519962998456388) (lf 679987) (lf 679987))) (node (node (lf 8043618172539877081226) (lf 878296495538143256) (lf 999887084515278880) (lf 8043618172539877081226)) (node (lf 1515701) (lf 131956831969382) (lf 1515701) (lf 1515701)) (node (lf 68725987057693) (lf 8265105209906579554348) (lf 68725987057693) (lf 68725987057693)) (node (lf 17114816699) (lf 8707583853505326350344) (lf 17114816699) (lf 17114816699))) (node (node (lf 35736342749213) (lf 963857191004717086) (lf 13154385988) (lf 35736342749213)) (node (lf 16980123829) (lf 131953878761530) (lf 16980123829) (lf 16980123829)) (node (lf 7181492323) (lf 720650710592782344) (lf 7181492323) (lf 7181492323)) (node (lf 3326223) (lf 7231817308207136849932) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326241) (lf 7231862344203410636812) (lf 77978150488493595035746308)) (node (lf 123705863954585) (lf 878300894658461736) (lf 15972958318) (lf 123705863954585)) (node (lf 8523341883) (lf 1135030261064368224) (lf 8523341883) (lf 8523341883)) (node (lf 130307497681061) (lf 1112519958971924488) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 1206980094170578948) (lf 3424599) (lf 96766553096206) (lf 1206980094170578948)) (node (lf 26940786663461) (lf 1135014320159031342) (lf 999920072146010204) (lf 26940786663461)) (node (lf 1794255) (lf 9297915703657241051164) (lf 1794255) (lf 1794255)) (node (lf 132507057823949) (lf 90165322604580) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 5838725143) (lf 83572548526104) (lf 8191237158922709663770) (lf 5838725143)) (node (lf 35737416605737) (lf 131955623551060) (lf 35737416605737) (lf 35737416605737)) (node (lf 12618104422856248672278) (lf 9297969747952281223198) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8389566565) (lf 130849266335795) (lf 8389566565) (lf 8389566565))) (node (node (lf 1319069) (lf 1116999920173121560) (lf 11006902308) (lf 1319069)) (node (lf 2023615) (lf 131951597060120) (lf 2023615) (lf 2023615)) (node (lf 69825498701855) (lf 7896044232040197341236) (lf 69825498701855) (lf 69825498701855)) (node (lf 70927023726655) (lf 9127854088) (lf 70927023726655) (lf 70927023726655)))) (node (node (node (lf 7158066364012550996100) (lf 3309873) (lf 792710505600253964) (lf 7158066364012550996100)) (node (lf 8265006124671624773784) (lf 131954482937896) (lf 8191345257408394657840) (lf 8265006124671624773784)) (node (lf 70922862534689) (lf 6641530511643681980440) (lf 70922862534689) (lf 70922862534689)) (node (lf 13208400242012121219110) (lf 990868890009886732) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 87420906365063) (lf 3539297) (lf 8117450176030667472910) (lf 87420906365063)) (node (lf 11342749833) (lf 1116999922052169780) (lf 11342749833) (lf 11342749833)) (node (lf 1695823) (lf 9150368772665060474908) (lf 1695823) (lf 1695823)) (node (lf 13503516619794991923246) (lf 655411) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1261038684137005064) (lf 105562781081664) (lf 90170691190816) (lf 1261038684137005064)) (node (lf 106114751766673) (lf 1117010368419266646) (lf 106114751766673) (lf 106114751766673)) (node (lf 16711852185) (lf 9297933724652820332584) (lf 16711852185) (lf 16711852185)) (node (lf 9298276040562678857908) (lf 6493884492663606050824) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 52228882915343) (lf 963877533110681628) (lf 1062939679261245476) (lf 52228882915343)) (node (lf 12953526453) (lf 1008893187614048286) (lf 12953526453) (lf 12953526453)) (node (lf 140202699514015) (lf 1080987068756918336) (lf 140202699514015) (lf 140202699514015)) (node (lf 70927023808609) (lf 999873890375745544) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 1105927) (lf 3440955) (lf 999876089399083020) (lf 1105927)) (node (lf 55528894275589) (lf 1008913530458210348) (lf 8707854102468317904964) (lf 55528894275589)) (node (lf 1614019) (lf 1080958478769815576) (lf 1614019) (lf 1614019)) (node (lf 16712081577) (lf 1062947927880466446) (lf 16712081577) (lf 16712081577))) (node (node (lf 97317584773261) (lf 3162479) (lf 8781650056275731136526) (lf 97317584773261)) (node (lf 130304007577741) (lf 131954483085370) (lf 130304007577741) (lf 130304007577741)) (node (lf 14430150867) (lf 9298113862040845713436) (lf 14430150867) (lf 14430150867)) (node (lf 16175194349) (lf 135801497763888) (lf 16175194349) (lf 16175194349))) (node (node (lf 12416393353) (lf 136349106659448) (lf 7231916398394055458848) (lf 12416393353)) (node (lf 417827) (lf 1144037463741677664) (lf 417827) (lf 417827)) (node (lf 16846135515) (lf 1080966176693501996) (lf 16846135515) (lf 16846135515)) (node (lf 2056315) (lf 84671522357256) (lf 2056315) (lf 2056315))) (node (node (lf 105014032031887) (lf 774706006654812190) (lf 11811733552) (lf 105014032031887)) (node (lf 12953542837) (lf 1026915282704957484) (lf 12953542837) (lf 12953542837)) (node (lf 70925010313249) (lf 1080990369439334496) (lf 70925010313249) (lf 70925010313249)) (node (lf 3227913) (lf 1062924287440945160) (lf 3227913) (lf 3227913)))) (node (node (node (lf 84122371432581) (lf 3539273) (lf 87970459942926) (lf 84122371432581)) (node (lf 8412526040113757855876) (lf 864786795295408174) (lf 1071978764487606342) (lf 8412526040113757855876)) (node (lf 5436399685) (lf 1144046256949018648) (lf 5436399685) (lf 5436399685)) (node (lf 16040943843) (lf 10737836064) (lf 16040943843) (lf 16040943843))) (node (node (lf 14161240211) (lf 3187075) (lf 10335338522) (lf 14161240211)) (node (lf 131403519221927) (lf 131954281373760) (lf 131403519221927) (lf 131403519221927)) (node (lf 14832804051) (lf 6346436652957855711262) (lf 14832804051) (lf 14832804051)) (node (lf 2007251) (lf 120952453644339) (lf 2007251) (lf 2007251))) (node (node (lf 51129237069837) (lf 878300893584719896) (lf 1071944679627030560) (lf 51129237069837)) (node (lf 516153) (lf 1135033563021803622) (lf 516153) (lf 516153)) (node (lf 12839492374438441861148) (lf 9150593961442522431532) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 70926889607277) (lf 6493992579054663139336) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 53330676293663) (lf 1026907585788018718) (lf 15838576710) (lf 53330676293663)) (node (lf 12148121757) (lf 1008911879311720512) (lf 12148121757) (lf 12148121757)) (node (lf 15504007331) (lf 12013600776) (lf 15504007331) (lf 15504007331)) (node (lf 3473689) (lf 8191048000041778364428) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 1335429) (lf 3375401) (lf 738667313292935180) (lf 1335429)) (node (lf 88521223381137) (lf 878307491728326696) (lf 8191237171017337569328) (lf 88521223381137)) (node (lf 12953575599) (lf 131956831551590) (lf 12953575599) (lf 12953575599)) (node (lf 15906676901) (lf 1112477078286237708) (lf 15906676901) (lf 15906676901))) (node (node (lf 95117487743109) (lf 3195229) (lf 120955809267726) (lf 95117487743109)) (node (lf 10920724715757726105608) (lf 864790093830291508) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1925315) (lf 8264916049926136627228) (lf 1925315) (lf 1925315)) (node (lf 139104127590605) (lf 990890335318802468) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10671546515) (lf 86871083409438) (lf 990876586591436826) (lf 10671546515)) (node (lf 1369129474381414440) (lf 1135023663659057236) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 14430134423) (lf 9150422816960100646942) (lf 14430134423) (lf 14430134423)) (node (lf 7852564533) (lf 16576938064) (lf 7852564533) (lf 7852564533))) (node (node (lf 14832378013) (lf 1144021517937393688) (lf 8117360116132747804708) (lf 14832378013)) (node (lf 9076653869361316282518) (lf 837755302262030364) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 105784551419033653416149022) (lf 9150422829054728552500) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 115457101795695841518534718) (lf 8117360100739585015816) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 4630618117) (lf 3424565) (lf 882782498147827724) (lf 4630618117)) (node (lf 2617548835) (lf 1135014319756378152) (lf 107757508804676) (lf 2617548835)) (node (lf 11806492703664705568800) (lf 8264843990133075312664) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15504007335) (lf 1062947927746248716) (lf 15504007335) (lf 15504007335))) (node (node (lf 7600770206283894702214) (lf 3359079) (lf 882783600880680974) (lf 7600770206283894702214)) (node (lf 12416524425) (lf 1144021519816441908) (lf 12416524425) (lf 12416524425)) (node (lf 5436465167) (lf 9297969746852769595420) (lf 5436465167) (lf 5436465167)) (node (lf 132507192090799) (lf 14764703795) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 88520954929289) (lf 117657408987222) (lf 738678305187987488) (lf 88520954929289)) (node (lf 132504104607913) (lf 1144031966183538774) (lf 132504104607913) (lf 132504104607913)) (node (lf 1117015867253227672) (lf 8412553059507934543912) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 974935) (lf 8117197971152999383048) (lf 974935) (lf 974935))) (node (node (lf 86441664369572614550765582) (lf 1026927927893983260) (lf 999889283538616356) (lf 86441664369572614550765582)) (node (lf 12953526425) (lf 1144001176435408926) (lf 12953526425) (lf 12953526425)) (node (lf 9371954918371161129118) (lf 1144046259633373248) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 70926889590849) (lf 990866690986868744) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 2617368583) (lf 3350935) (lf 8191345237617185357836) (lf 2617368583)) (node (lf 88255274414894044026257412) (lf 131952939196460) (lf 999906878006476868) (lf 88255274414894044026257412)) (node (lf 6778691653) (lf 9150395792063801491480) (lf 6778691653) (lf 6778691653)) (node (lf 136354878750888) (lf 882803943590625306) (lf 136354878750888) (lf 136354878750888))) (node (node (lf 792713258540826760) (lf 3482023) (lf 720660607472500762) (lf 792713258540826760)) (node (lf 15906218125) (lf 1135014320964337722) (lf 15906218125) (lf 15906218125)) (node (lf 8043744303020015894674) (lf 9298122869240100470812) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 132507124990128) (lf 135802839941188) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 50031738740763) (lf 139647641542782) (lf 8707655924293503942688) (lf 50031738740763)) (node (lf 1466531) (lf 131956697751652) (lf 1466531) (lf 1466531)) (node (lf 14967070875) (lf 8265006130714777223212) (lf 14967070875) (lf 14967070875)) (node (lf 8523833435) (lf 8117261021547782684680) (lf 8523833435) (lf 8523833435))) (node (node (lf 7010483411371519295630) (lf 878297595452440606) (lf 129754184122416) (lf 7010483411371519295630)) (node (lf 12550840493) (lf 1135001673762045996) (lf 12550840493) (lf 12550840493)) (node (lf 12987084341976450596896) (lf 1144046261780856928) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3260685) (lf 7231763265011608305676) (lf 3260685) (lf 3260685)))) (node (node (node (lf 756683911430455428) (lf 3293515) (lf 720654011073822734) (lf 756683911430455428)) (node (lf 6912598055) (lf 963877534318641198) (lf 130850474541126) (lf 6912598055)) (node (lf 180325276237832) (lf 7895918118056491204636) (lf 180325276237832) (lf 180325276237832)) (node (lf 59930565189677) (lf 882803943993278496) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 12147957893) (lf 3416479) (lf 130852219371546) (lf 12147957893)) (node (lf 131403384938639) (lf 1135012668542779456) (lf 131403384938639) (lf 131403384938639)) (node (lf 1810645) (lf 7895981169550786134046) (lf 1810645) (lf 1810645)) (node (lf 2056419) (lf 122057803939910) (lf 2056419) (lf 2056419))) (node (node (lf 10478164982626875817996) (lf 878307490654584856) (lf 990879887542419488) (lf 10478164982626875817996)) (node (lf 319511) (lf 136355549569144) (lf 319511) (lf 319511)) (node (lf 139103053717661) (lf 1135039059036438572) (lf 139103053717661) (lf 139103053717661)) (node (lf 14020102025499227619420) (lf 8117306057544056471560) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 53330676293657) (lf 131954482855966) (lf 14898937936) (lf 53330676293657)) (node (lf 864793395117523100) (lf 1144019868133081152) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 59930162520133) (lf 882803942382665736) (lf 59930162520133) (lf 59930162520133)) (node (lf 3195163) (lf 6051252709085342334988) (lf 3195163) (lf 3195163)))))))
set_option maxRecDepth 524288 in
private def p39848 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21d643a91e5131f11e48f8487588fa11ec8f1447f80464c1c9858493003600bc3288469131e11fc04088279f1a3e2423b8f8a88ff263c13d864b0926006c017865108d20c3c29885370a724c5499683ab0542207c4108823104e1f543e587cd0fa2224c45f888f10ca21d423f8b1316b22c3c5958b410e7a135423885cd0a292c4e9988b13165e2d1438e845f09aa174c2735331881a1cf42f6863908e22c9c2ec843aa65b2bcc5778ae70d922b8a98ac0230926006c017846906864c524c7c27b0c9600bc3288493003611a4038898f0a6214dc996532f871a1c2a996c06f265a24fc49d894d0d922522996c091011e052406e4a49949209441278aac949329641298a48a63b2bbc1288a4c931f124c00d802f08d20c3c016898b131e4c742f6873d06760d0c138896d12fa09441d5829d103e1f5445f8639265711ec23c91a6a61728d4985932b0a6e01c44c8532b811e0244037895301ba128c24d8493005e006c58b846700e2264429885390426087c5988b4913fa16ec4e185830b2a15b4940847d24a94ca63f88130a61728d413d830f0046006c994853926154ca618793290a6214dc9928b490946126c2498091011e3e342e985cd12a60374109821f0b76160c7e45329946a09ec011801b2617264404083b1054220943e787f712a6024404780dd03d604da983d30b260d11fe23f8481264e11c45ac845f16254c9e595845f160d4c96011801b264705340405321811e4c7e8c391df0596408298dc41326331d741e652b18ede4ac298bc2e107d609ca985c091011e008c00d930b0c96255c06f931101014c2e98b8091011e008c00d931b2632124c0178023003601ec4ab894d0ca211a44a48f8b08e224fc294930b12754c6e249802f0046006c98889570ca214c429b846926294c5e2498091011e00bc00d806f01be255c49186510c9611a44a4894d00e2245c2988537127e24ec364c47108be478a184c091011e0c2435786c9260e1b5c36186c7262e01bc06f892326364c760388916a6370244047806f01be25344af84a30936124c017801b12ae194429885370a7211a42dc8949127e24ec4a1859308e2117c9215317a62e4c6c9888956a637024404780230036255c98cc08101bd4c5e048808f0046006c32893170102037c4918949129a1cf4047809101be09f494e88bf0faa207c98c83b1122d4c66048808f01be0a7c124825105c2249a98bc0230926006c01784690a6214dc988931580fe25244a6893f1276117c989c4711f494c46048808f2622037a983c091011e008c00d9307010201fc988c15301c14c1e048808f01be254a364c3090946126c048808f05f61b6c51a8b7d0e821b2403780711322254c2988539065a2d2457b80dd0f761f041098b85170216ec3b187aa96db094414e46c98e821b6c51a82fb061e1abc252849b0d92191c3658b6d0e7a09f44a9832d15ee0eac150881f104a1f543e788bf0fee18ec2388b310a5a14c45a489910f8207fc5c081350ec6044c3d585b513f91b2636d8023003619743648b85260e020403f8539065a2d24987c7bb15ed4c1e5c2930f16921eec983530f96ba124c00d802f08d214cc58b930b88be3e22184c4a30936124c048802f0046006c18383090e8a0a3c186841f085a10ac9878a3516fa2bdc5c289fd0c8e4c2c2348b5d169214e4299852d0102264458b8b310b8601c422f859b1f554c3e198864b12ad4c1e57b832d12a50c260488307061e0c249838a3516fa2db413e87410e7a254c1968af707564c2c5a485390a6614b44c88b17166201c408a847109aa0a8428c881f261b2424449530b8f821eec5c08b85085a4c263b187a8a60f0cc4328895686130c3c32e865f06620c94197894d003600b4138802300fe0c244915305811e3cec9828f749e773cf479c84771e754c161658f92861309f439e8493003600bc2348949126e249c1d58251053a207c18485ed0faa24fc45f84710c710c2629485311276245c22f80711ef10c1e183839306114c0e2f38149033208ea980c24105254bfe2ac81689a7b0ebc1d48d3ca5fb0e049648860a5f736ec6f187b51bc94be62848582a5ef108c3d552f5832a4bc2979c0fd25e3023c02580a6a5df023c16e84b3009a02a2436c8e710d9146e39f851aa5db12c402581a3014d4ab602792ac85e30bc41c0882f25d723bc42552e9811e013c25680a8a5cf2e345a687bb15f54b9616780a89063237c41852e386c2047c9594119823604642dd84a3006d4b8604880c0a5bf00f4162809925bb0c6c3ed88f910694b6e3ef88a191b6228296cc671094d4b5e0a28104903b22b440e52d58ab61c2a969c2e901654b462af84a6a57700f495d809981120262059c08b01654b3e15e807ea59b0efc22748e391fe238a438c8f710e14b2e1c0883b2593242442352c780c202ca962c2b700fd4b0e217876325694b063ec87e591ee1f9209fc13f073d4afe47b87fca57b234c45687e0a57709743ee881b91ce206a95cc40b079b0d541e652b789aa145a95ac7430b5a1eaa959c745050e0e7a1e5c35507954ac621483d4a55f134406252ad895a11a2955c7430d924aa61478642a54f17b430552a587460d4c12a8364a5470aec155839e9ba71cf439f8dd2a543102c2068d8aa53f0e8c21e529d8bda18da94dcbdd06262f9a3a5c7390e95317e1d183ad18bd) (ReplayFast.packedGroup 6 0x4d24136897512ce093c8439139035a43929d4c02b00360fac9cbc3f102094dc6118891695bb0e044238a0d8faa26e6474874e930f045408989ee91870c2446189b91452261c52a83b3141a4eb456e936927424e9c540827b16a21c3c9b4873907d60f649b88acb06a6104c965836695bb00ac00d937f26fa0412506d3ab16aa0fcc9c749b991860c243de87b71372283456e93a907e629aa506ca3d07e6283256ec9b906121ef4461873907664e5c53393a113320ce49d38a9504f64ebc9da93b702661fc43ea88470702104c1ec8adca76f0d4c1f59370a76b0244047806f01be256a9d7c11502262ce44138a04a72f26e4461939707e6297a9cbc9b908461d0c3b187a9272e0c243a493af0a7e4ece39693b18dae1e429d7c9b908461d0c3b187a911864e5c048808f0046006c9d893af0e5a1e4404083f30db2037c49353b188461d0c1ad83b70d914ebe015801b021526e618487c3118600ac00d9369149a0ff49bf810491870c24461938f13724e4e58187c316a926e618488c326d24e5c3b193951452261c5758b49062e0ecc39c936f15521cbc3c883e307f61a5456589b91682102c0fc8711272523b647788eca72b0c249b482c30f862bdc50e939526de2a7a9cac3b30ec61d0c39c84a309360d6c39787910cf61a5498e8aef0e221d3c47587cb1176182c2f585ed0e162bcc36087a90f4e4dce217851d0b75230e9cb8309273e4eac9b987bd11860fb41db939513954dce184939f26ea4e5c9b993ab07da0edc9ca89b8a75b04540898b27104e27ca9d5d3a916aa1ec45a853a98f7a1edc5c85395a7424dd4049808f272a1ef44cc81fb274e2a549d2844b229a436c0bb9000a74f0244197938aa72b108c048939508964e949c58a80a74b024c047831123b643cc0bb9020a74700b401186c10d8e0a4a9cad395089d4e865a487bd1701230e9b9937490574dbc35783b30e722acc36086c7156229bc13e831108260bbc415882f0faa1f3447488c30e9e1b8c31b539f803600ac1fa939d87de04129cdc72f02154e66015801b02094e5e251849309fe06942c153958686250a9bec3f507fa4df29c9c43b10ca1f34476874ea72328e4479538f8f6e1ee4575538d8e2a4e129c5c6c7060d4e26150874f270f209446f88f0a70b0d9c9c1c83d27031f2c475874ea6ff0fbc1fc937d949a1f0c52a537b82b6436a9bcd13722a20b2c8005377a6d20fc49b3937507da4dca9baca290f7a28f29b9d36f26e32aa43de8ab8a6df0ecc39c83530e2a093c9b6c74f06ca4dae9a588eaa6d34da45a887bf15d54da63de87c315fd4d9e52a87bd14cd22de21781de8bb71fec2ed87d3116d4d96015801b03cb13fc08641e183c20e540f253398e864ce29b1c20326c31f6c9afc8f910254d7637f8790904f10bc413535b868603829acc423089d4cf621d933d02691fd647787f4904f024c0488125104d4d5e44c88c591be23129aad34f02614d4e47f87f291c31f5447086f0a6a34c343f8534fa6961fca9a6c863269723fc41e534987120e14049809103be17940f453478ede1eaa9a2c7d5108e0e02411c8ef10454d0e48488be8d9300b401187a90f561b1c36085210d914d0609892c987024b243f8533f826210ec99ec7f511de219299dc091011e179406e533988461d8c08c87aaa66f1c0c1cf533587620a8409a87f7904a237c3fb53338056008c29081cb02514cc6011801b01010466251849b01260244017802d0046006c2dd8119042a077a996c641073d4c96015801b07da042a7a4cf49036e3d4a430c86108754c563a1842d0f561eb438182f7073d4c1e29c8956969b008c00d8b2f82a60202548c4771c092916136862e944304a41cf46c985260e7a23fc4710c750c26983830f0612129424d8091011e1b2423f86af0db628d45be86cf0da21d543238641144229141a68af715224c9406e4a9196ba00ac00d8a9104a62acc0a4819707f2041c5c085330f822d22548c40d075609ec14e881f14fb1f5441582ee948b0cdc4a94a398fa21fe2510cb5d0926006c0178469146a00b40118a5f06920d1c1388251084628844c88081165d28863a08091011e14dc1158b1701ba117c0a18e91073d1b261878a9114222a3436e86510c962a24495833b06861b241d58a768d932a142f68a1104fa1cf4249801b005e11a4016802304e22914128829d103e1f5445f863908e229f4298808112e201c4982447fa60e11fc3648b7c904f16d40f446c99472008c00d86c908ba28843228b712616209c040807f0e7a09ec187809306862bec1d5840d0542207c41187d50f9a214c45f8865169a2cd4238863b0c721acc3738b8d25722b64958c35d25612d3657d830f0e8e14bc5a692e70f822e243b187a70b6a10ec0fb8a00a61711f44c74a218d9228e401680230036197c5b0874508be2c6c4ab833b068609c45318251144202044ca8b2f80e23dd2510cafb0946126c2958535169a4b9c3e08b890ec61e9c3d4842f0b751b26249802f00361b243228b711442140c2334b1386ba1d0c3b7870a944b462c16591f69443008c00d91e523c611ec2388f8912ae2cd406c80810a5e451c2ec8b4c8d9328e4249802f005a006c2348b6112ae0cec1388a6304a2462223fd307092600bc00d930b0ca2192c234847f146228b458985310a6e28943648a209627008c00d8081104e)) (q (ReplayFast.packedGroup 6 0xa8c0a78a3d029a14bc4618a7d0f622e044ad8a898122023c1a180da94fb1c4c1d9873917222cf42b88a7789aa1d3c27488eb14e723fc44748c386121c4c1518535027a053c1ad8a3d0766053400d8493005e119c39c874308464dc41cf844f04f20c3c461933b06863e443d68ad508261abc3a78a7d11d1230e21193712746024c4ad891f126615c40ad88c31ebd28f651e8a350f7e1ec450e8a410846113c1a1892294cf135439c899908e227043a289ad1342045c95b858d0b36273c3b187a70d82270a4d6c0930122078408d85ad03be273c21087b9135928c608b81b7256d284683f847720f5266604980910a32145408b858d03c226824c2d007200a11dc80448c38126445423c911e86a3272c3df89ac85470c241518351130a230c015801b133229045c887bf0e1e2c0c50889e3076a1ce42938b3d00e204543a78a19a72204ca508c02b0036041455e83f1141b4dbc535499986120a8c1a88985118600ac00d87b90f622e0457f8a3d13322ae408283f126de299a4ccc02b003626644f1c3ed020d266651e83b50e72149c59c8071022a04cc3f887f90faa1f4444988f30e9e1b94388851916ca11c43228b74930b26643d8899c92d3170c2f4492b8e261d3a1a8d39f11860d441848739125625f450e83b515ee25a42938ae700e2045409987f10ff21f543e8889311e61d3c37287110a322bbc23893b892d300ac00d8107044e24da495c8c305460c24015801b0f720ebc5c28a41133a24ac083822712bd24ae39c852712550d4615188c306121ce4493852706a21ee41d78b8514822674495cb3d00e2045409987f10ff21f543e8889311e61d3c37287110a322da4238864516f10d46581897d06a22872493c02b0036041c1fd810a86a30ed439c80930122149c5738071022a04cc3f887f90faa1f4444988f30e9e1b9428b858d0b3607844f342a3918600ac00d82a3124e0c2446182a306a224ac2f28968930307b49bd497187ea04124b4c091011e008c00d895301020372495c7630e864bdc3d587a7081210a4217842d0d5e27f451a899102260ed439c809312561cac3c886a1068e25a456a8a8d06aa09ec18a82f121e606dc8ee496994ee29349d2936f135a0fec54f492b8e722b545468b5d06aa09ec3888adc86a31d8c3a1802b00360d442f385e50f4e4ecc9cd93b08ddb0cec17043518ec6024c011801b27460d44376870d0e221c4c38a892b0f221a545778a2d13ee262c55681f307f60f8c04089bd159e01c40ad8f5292574e8c3b18743012617842be857b0f562b8c4c089eb136210a40f9937b15891bb6015801b0dda249e2be857b020d1bb61a893a30ec61d0c39c86ed081210a421689e30f4e16342d3892712d2287450c8a1113a60ed44c3835503e628344058847037e0e041759152924f1d8c3a186ed13c61e9c2d3842d085210241a893a30e720ecc493874f11d21f54423892b12ce25c44c2827b022e0e02495c7630e861e9c2d393a3130e24aa4f1c7a50bd124ae1d9842d08124e8c39c8091011e1d3c47488f30faa1f4442387f9070209ec53b89db03e604d403780dd1255249e1aa8ac112f2278c0f98e768ddb0d449d187630e861ce49b887a90f561abc36086c70b1a169c49383b5130e28c4376835306aa2a6c5608a7313c61cbc18a81f30f221b6473e4a31943a286450889d314620d5420581f3144309fc9a04351a7461d8c3a187390122023c21192f7274e4dc43d4858d0bc2169c35786c1124e0ed44c38a9506a228645088a3106aa104c13f838110961f3441782ef061e038449143518e864bdc2d393a708464dc42c687a90d82249c4c383b50d5e1bb41a8835314420edc54d46ed8e721bb45448ad304f6104c56e46ed8e7209f43a788e90faa211c44988bf070218dc3768517159210544f74a9b8e7229bc54d827b08260d5456e4b4d921223a254ac70d0e221c543c883ef0d2a2ab2493c73912d2259c4b88979130a0ecc13d841306aa045c1c08847109e1f543e888e911361d3c37285168547249c15149b98e7226e2151c309054625b65c087bf15ed0a8e4618309169a25b41518a3d13324ebc57f83b3062e4ef49df93b512b60cc454a840d267d4efe9dd93af26694ef60f581f3274628129ddc09104f209f413d8b75152a4c76360842d06190a8e18480910f7e1c3c50e897d00e20a8c1878311271629da151c3b30e721d3c47887cf104a4e24151827d263a4ee63228af2a7130ecc39c9388969b0c245a693b792b61efc49b53a991be20929adc091064a4e2a5a6c091011e0cec0708b4d01bd25b652687bf14cd249e4618091011e4ea44b68a5f124e08c49ad496d8846230c4b68f9112a6230c211896d1f224e9c4954f918122023c1188f9126b62a327c8c091065a113c1c3830292db230c184896d276e08c49d18091011e008c00d808101b60d0c51a89fd02260c4413d88c304624e8c211937106120ed43a187390122023c011801b0102036c99d83430f5a2b544fe86af06aa104c0388f9105e206d499a53b788464dc41da873912b624cc387875d08260f345068852a747024c04885ad03c128863a1802b00461ea43d586c9274616b45105371812625d61ae876f07a925b69d48423118626449d3897126e225b44b4831112ea0d0c48b53ada00240a40ba8fea92eb25b44b48093012200b400d844f076e) (q (ReplayFast.packedGroup 6 0x17ec0488a050d9e10b414183030652254a514c875260928761f783f506120a8c4a9802b00360cf49888104942b054c03e4a0d86a628324d2c355082a056c4d24a0d8e2a28324d2c739076a044c4d249c182a608da4a6c4ef0e1520ae37485168f9f1084227435185060c0a184c02b00362534396872f06120fd40864309929a1cb415186570a8a0c2436d931110550c261518657129a1cb43e786f30a8a0f0c397870d0dea194c016801b0f520e4c21489c106aa0c241fe8275029a0b041a0894312ae4df41a887c315de095454f435186a2283639c83a926d9253601784a5005a0a8c329864d0bf6195c4a6838b077a0ee43e78a15140925361518657141a0e5c3a187470f9e150c19f844f04562532506c49b0546194c32b84a3005a006c5068a1d0f9e0cfc1f9827514520b041c98399089e253411582190a8a150c2df84d70a4925364a68956946b00ac00d8a3182920412514c3f5067e006c24d8657094600ac514844f072a10842df8a3109e60432518c525029a150a514c3f50056006c96b4a1d941a00bc252802d0546194c32685fb0ec6281436b8a150f220fd49b24a058ec61ea4502932e942b024415189d30ec600bc252802d0ca619342fd8657011e1b6c36b8791142a15fc2778b1307fe0b8415b80df105528562518493005a006c2a2858326220ff44a18275126e1f0c94d932114c5283601784a5005a0a8c329864d0bf6195c251849306b60fbc1fd87cf0ec61c2c50286d70f2213bc2c14a058ec6128c24d8a7726e61ea24e9c42d0d8e0a0c18649c195b22b043e18aca936b10b436749a196922df43e18af69057255c4a187c3126d1f3e4d092e68d932d249878b8486cb14dc082435195521f0c54f43098056006c08642a38d920c241a882a313421f3c3e18a1d15ee128c2498365153e0fec9bf939506fb13fc2c1436587661ce404783530e2a4dbc3a78a4d11d61a6c3e5883d06ca0924170833b126d0a8e18487cf0f6e1b241518a35170a1d0c211876326e21ea456a83f307de20ac52f42a386121f3c4e086c906a20a8c1be83ef0f6e290455e83f3141926b639c8713256e1d3c413cb4d11250df61fa83bf0946124c3a1933908461d8c29588270f52113c1be8583104b1b643c847cf8d920d4418487cf104a1b241f787ce904b28a455483f326de29523e7c30906a228a41d986c905461ce404789a115d61d8c5a489ad136a274c3a788f10f9e209414e8249140a2aa49b78a550d360b8419d8942940b128c249872f01f604049bf858304a21e4434a8b4093a71c4c38a8b0b02022aa24e0c149054526d618a831715024d6c52a49ad812209e413e827b168a4c7454049a5837a0e04975880c93434e3c9c9494d92861edc4af46c985460524151830906a21b2409e936927424eac2119371274e1d0c9ba83b3077e1ce40168023089e0c3c19c834326ce101c1ad8101073e253413c82930c8a1d3c47887cf104a0a7412889489333124c017801b0a56119a364c30906a24dda1bec7430946126c37a86f90f561b242dd435185460c241be8350929b1c3c3898b1e924710a49b8437d8126088c048837d03c214bc29a80fb029a248c38987151545248e4918739129a28549c0836786a60d9a4a6c9230e720244047884513c22a8c553811709aa1d3c47488eb0faa1f2c449888f256e1464275859b08f211c422f8abd15622ab42f892ab14de09ec9c4830f01b624ba422c3530e724e121b3c83d06cd0df629785350e7203ec0a6933b12460df4551835327190df649187390e2621143a788e90faa224c1be847f154d211638989230e724e0a3e9c7d31089248e1d983a9142911fe1a9836686fb163439c92b706f60df438987390e9e23ac3e5883d06ce24ba1a8c2a30a5e14d4184873908fe26944d889b507661c4c3a788e90faa224c1a8858d0bca4adc4d6811713410d46151853508fe26c429789b509aa0c2438989a507661ce43a788e90faa224c0a48a671332272c4e1835108e21ec44e089cf0e8a1b0421187ac88ff0a8c2978535061211fc2f28217045e08b49db89530e72248c48f893f126e24ec1d9811709aa1ee4389895f0e9e29dc47486c10faa2534449884788e2146223fc2a30a5e14d41848847140a053423f89d3146129de3a187630f4d28c6048808f0bd203742b38a3d127e006c249802f08ce24ec508c1170e72024c048871309aa13a444687d5112614645088a3121ba11dc87049d38b1a4cec49f89d3124528f60f7893693a7006c249802f08ce28f449d447f85460c2429a852f029a006c249802f08ce11fc99d89d3123e16b453e8a7715ce1ee459e4a7d96461ee457149d393a628742d687b9148129de2c68a3d8766135438987390126023c3a788e911d61f543e58893111e1454275847908ee3cec7ae81731ed111fe39c8093012207844e989eb13de279c4fe83b30e261ee43a78a0911d21d0c3b187d50f561e9c45f842d0d5e1b044ed89fb04f611fa502c2a3108e14d44b6c01b0056230e1f7810c908f0a8c29a83090946124c015801b0b1205340868847162e2c7c3df8ae3151224ea423c3090546053c51e83b3029a14bc39c87131186211c3df857114ee2b9a423c96d0e260ecc39c8b3915fe13543dc874f14fa23a447593a327761f543e58a05108e224c447811703de103c2758519070211e46f748c38612) (ReplayFast.packedGroup 6 0x108c4c3c52f0b8526168f083bd054525f6127918692db255c493496788460f04227496382f244221e7c35502b60f3a4afc355079d255e0f580911056023c433893f81c224da499c09301220e241c281de90cf024c0488866905707ac047809123c21ed441593a301c2257a415c82b124d241e4848906905747843df81a903d6023c04880e1260e20aa493c1eb011e0244493492f81260244497910b035a42ba497c093012206bc0da906e924f038448f48c38aa206dc0b048bf872a113a423c8470131225604b800502c121ae47c886a912713ec23348678842113c1c481de90a74afc3ec48478fc6217c437483f9212214c1e6483d90ce21a4482482b923e07cc48b47f98036008c3eac14d00f91f2e477883e8ea3242442943cb8e721d421b3c42b06050cd608b89ac86130cd44b683090546129424d849301260244047802f0036119c1b385e70bc215f40f087d10ff21f543e583cb123d1f2e18483670afa024c2f380910bc2078404782a312da1f4424d84a50ff21f5419a85670f951f563ea891a8ff30ef419f844f0846107c3c786df0c9a1b523eaca3d123d1f2e049809103c21f2c4f5845f0ca627da3e5c08f01221f443e5845f12751f461a080e08f971f2c3298b0e8f97195c3e5801b092600bc233802b020e28442978653264d1f2e049809103c2006c249802f08ce2c6c4e38a010f960f2c22f865316c11f2e0f681ef12ae265457d807915110f2e415916486cf0cd4151896d0cae0d9c49387d112ad0d9e151896d066a006c0158367076a0ebc1e583f511850f2e4be87d1126d0d9e18483670a5e0cd44934367866a0a8c4b686570056006c2a087d106ce1fe4461899086cf0a8c184896d066a195c2a087d1079607ac049809107ea0fec1f4813d06ce20f496181df14fa102438987cb0f722a7c560847f0ec21f3641f83cd0f9a215a3e5c71307f6211c5028abc86cf0fec49f83670f72211c49d892f11d61c4c52f4367822e0fec39c8ae3153e1c4c1b387cb112a23ac95b859b108d1f461a0931087970cd4151896d0cae150418483cb07ea088c1fd814d112620f43e88ae7160e1f5455348938126024496181e12676264241ec3fb13ce27ac4f087d58f721c4c50288468fa3126c017801b0926119c25181a9022e1f543e885c30f26211c47589ad0f962a8c41e871508fd1f5604980910faa20ac23c90df036e41f2415c093012241ec0db90dc8fab024c0488f488fa345948b784791ed90f2e19a802b0036230c19a82a312da195c2a0873906120f2c5738ae30e261934579874f08e223cc3e8889b09aa024c0488a1d0a2a279c2c6821703c10f2e0178335054625b432b85410e72006c24984670612024c048808f0f72211c47488eb0faa1f2c44988bf111e20ac1e58b23167a273c504871309aa085c0f0858d09d613a40a68515130a11e4495c1771ea50f2e017802b0946137c39c80910ec6274c961864d13b627bc1e589fb0f2211c413f872b0c7217b44fb48478e72211c3b1874f0e1a1c4438987910d2a2c3a423c73912562c8a415c73911261fe45918b3d143a11c43268b788ff300bc01584a309be006c3b1864d07960d443c843cb8ec61d0c00d802f094a00b401586950bf61b5c984838d0e160d46397810c866b0a8c4b68657061214d4293833503d6194c41582310436089c1a8897d12ce262c4ca89630f720ebc20787110e7226743a7892311d225e43ea815b10a60f2a1a8c33506120a8c4b686570a6a149c0f5865306a220ac10d89870122023c06f806f046217943fc8b3515f62d8439f83ad026a1fc43ea8893117e19345b884710bda18d428d86af0f2a29dc5c647f983d60ed409a87f10ff21f543e8889311e61ce4326874f0dca1c445ac8847165520ae4ab893f122e252439c83b5022a1c443a7882591e61f443fc813086a30c24151896d0e5a15ec19a85e50cae0cfc1a089910ec6209453b4335861215ec2f483090a4e15ec29a872d054625b432b8091011e1634329833506a2248c96186dd01c2255c4a4893f123e245c49987390e22045420a83b50e9e23a43ea8853112620ac1e64351854625b418485270936195c25185c326920d4419f8341132324dc4ab87b912bd0d46048808f01c2255c4af87b90f9e24da19ac493003600bc24d84a50ca611a432b84a301221e443b185c30c9a0cd436f86d508560d4219ac33f066a0ac415e8a67145229343dc8a6292db0c244b68af7138614cc29a852716fa264459883b50f7204545c292c313fa07cc52a83fb15662a3638a832894ab1cb42bd87630f221d0c29a84a5092600ac00d84f314aa04124e1c30912da2bdc2498093012200bc015801b162e2a342b385e70bc215f40f089c313fa07bc08385390a5e2df42338a1116612a36546830912da2bdc58b892707f614e45598b7d07461c844224a8d861225b457b84a50946124c017802b0036041c08685390a5e0d6c3978b7d09be1ee45c287430ec61e4438583f90c1e1a9a540c863087529ae015801b0292041a4b6ca6b12d929be117810692db0fd44b64a6b87ea00ac00d85352739299e5148a6a94bf1f2c1b34a5587f21a9c1ad8a418c1e1c2a50ec11709aa1462502d36b08fd26861fe86a68d931d0c2d387ab072a1492194d35508fd0c261848a1d0d92126c1518309143a26843a087230c9e00bc252802d0caa)))) (q (q (ReplayFast.packedGroup 6 0x2ca41ec83d0efd2876077810693cf10c44e049e18132000405949cf856e02024d2c2e9258d230e0db88c31223003405849098cce0ba435c48ff85520ae41cf48fd80b21f643f280b291f301144f347fd811a1ff247bc1ed134923be02289e091cf133456548e58e7e2872461c08d1185237e39e89ce91af023c97248bd8e7a4a7231cc73d0c7118ee39e863a8c6b1cf431a46378e7a18da230c45308c1145639f85148a2f1cfc28b48b58e7e4ada3a6c7390e991d3e39c874e8a331cfc28c479d8e761e723cfc73b0f3d1e6e39d879a88eb115423a4163811a058a0b0c08d02c102d604580b486d70d4c1b5436986a60da2058c08b016121a6205929e812f022404b409b8112026a04ec0890139217e57184b915a92176434885c905321a441447fb90d21fea378c8ef0de121264778848802f217c00b480390be200a3f7c85f0fdd21e647c8878903323e440c489b916a226a448c8b51121202645a88089177237c45e48ad91fe23f2453c8ff1175215647f8854900f23fc403480b9212202a43fc8ad122121ce4738872909b23dc42647c791ee1f1a43ec8f711ad21ee47b88a68de32394378448990fa122243cc87b0911213e43f8488909b21e42444381909e0e02425c84d0701212642583808f9321241c040178f92005a3e3c7c7002d4b1e262808b258d264622b89909387023c4e153058e864c222e0c4570b814bfe0a09332a5ef1d0c97b52f981264bfa69ec3b31a7905ae049816a82cf024c0b3416d812605b20b7c09302dd02f604880bca55f024495740c5812203123d3c7430f4d317e1d78c5e87ab0d741ea47af8e861eba3d4c7430f5105a6049816889bf116426f40ab811e02aa056c08f0159029604780a488cf115c23347ad8e861eb2954c7452551190e3a28642a54b1c7c95245fb88b617ea232c45708c911b622b846c88d7115c235446988ae11a2123c35f048d030e04880c2817f024405f40a9811e02a2053c08f014d14963a38524a5db115c97c40c189a203024edc45713b54ab604792ec9ba71ce46e948db88ae4ab2455c8db11554be602a84a90a0e18b423652eb8bce4b9a79dc5571e754b9e25492f8a5370bd41cf48dd915a23728b7c6110c421c2a885c45709f611b2884c7950d7143ce26882fd0d9d4386226907ca0070364801507d80ca41f286fc44505f60d3283fc2950c6219720cec0d3033941f6033839ea0df199c35c419d811e12c40ce8043014d400e0a98085857a020e041801901093e4622b84a909f6015423348e387021bc4471884884ef0ad41cf426f84ee007c13740c1812201ac17f80c09edb0efc0824f53808a042a7a4c1d3073d3cee2aa870a95c72b8c26084c3251539f615f839e90a30e0443488508fff23e43ff4e778062042a6f7c8ed0e952e46282870a913f4d7c44f4b8d8cc619842f88642970b011c15b82769127115c254804911251f6e47c87da970311642534b7d88ae01542344a8981262a225bccaed160a1edc57e4b758eda1eaa5b8c063008a01ea5acca0f149e0c545234b4d8bae15da5a4c38706092d1631282729673052411a483990be20e21bec5e106f92cd6025818901de0432598c11b0856077a595c02704e1203e45a880e96470b8c0d48ab0962f00a42534b0f95722212466c8cd11f22212583c7df1607205410548b391da22ca44bc8ef112d2bfe141830495f7018c06392e092af154c4ab4af780c6010c063807e902f217c40b4af38cf219dc3854ab181222ac2575c457009211a2573c1a9040d2b8e56a9269098e499256ac4bd097649da447d353111d2b4e01984a695971e942df4ac988b61c2a562c5c90aed2b061b182608fc7217c3f1481591b6205255ec5d923f52ae647c889e9567154c2df4ab181860314554c06301c92a9e0478063018e02fa551c457095a013c3128468953f024c07792fe9537024403180cd017d2a5601d8a66951303bc2af816894fb00ec04c4a67890a27aa531c7470e86170a52fc7470e8616e2400c8db1001295627f81a50b092936024808091a70c0c36a489584920b823fec8cb11a623dc45687fd0fc222524f5c9eb013128f60a48a298a06041a508c1490a0603bc02981069403271c45149fb86c20d7c01b49eba57a1a2241bc8ad106d279e4f082ad073d278615f814b0101276e02984a91125274e0e481cd073d273e13e929c938f22b446949c3895a02b22e0c05508d516f62e084970b79267624c84a10b75266636286bd094d26563a18429268d1eae3a187aa93230124235498b829208da4c2d00302ee45724b6c4a30926256e27f858892af178c2c3493f8c820a4a440c881091124ee3f1885f111524de2f385868faf239c3eb492f8122023c0f580e0924f1f9c48dc8f91199245e9a6847e8937478424d81eb10ce0c244ad4867811e0244070482b8cae150a24dc82b03d6023c04880e11286246c24d891703ea219c493449b925e246c4158091011e07ac07089430eea128c24981190a5626642c0893b0ad61fe4917921d08fa3e7a08cc4a30936046421185b8925f07ac049809103c224bc493491b9056024404781eb01c2250c49b87c123c120ae0f5808f012220ac49f896d125e255c0f584a30936261422784230b86262c4c8808f0122038448d8527264926460f5808f012207b407089169317255c251896d125e126c0f58985089e) (q (ReplayFast.packedGroup 6 0x53ce03689faa9e341f404054ef88ce18baa76c01d003204a2a75c667097a21329afc05926be1f62a74c6870bfa11aaa73c2c90d1153960d485baa9c724440b054e182ee15340b054df8086034c03e54dda5b615d22c5c549097621e22c2c585091e162aa6dc1730592026aa65c7db0fca532c04b54d9807e5202a6bc07d00fe0a0c0ab53e780864f9aa6ac7950b41534e0c392f8a9a312cc97854cf9276134a0a5c14b299b0dbc08254cb800202c2a64c177298f00fc04b54c589a24b829f3c4b327cd530e2688afaa9830da49a78132a97f09f414f54bd8ca209c2356c7110e951a9635284910d5952ee03893888dcb04541d381310fe21fcc986934b0a2e1b9423f54b98abe05aa144c03713f60a241cf54b7822607d409a47658eca1d9c25354b58032009c13a54b38602073406154b188ae12a425354af8ec61e42a56c7150e9d52ae3b0895ea9531c642b8877ea94f10b43639304a94b1ed4208843ea9471b043d654a1822604c2a4fc6710d5152763b187aa958b15245625459811606dc2a894590161526e2a984cd094d526601e82cb0131525e3ba8580a92b137c9db48d7809a235a4cec99d0b7210bc3d45493a7522102a19d43325c9524606881cf04714e9636d93a4a54f12843534821853a4a9c4538820a91f12842c1548d8096522e0d180aca91313bc27e93b6a90f157ca42c18925c9520e01d948182f2025a244c48928ff22842b9547d8306071c972547b8c3a442aa3cc2b105a20d3aa3bc61d270151d626781cf017d51ce3f7888aa8e3035c97a546f835a02c2a36c93b012d51ae01d94698d0e519e95e8098a8cb153443c4ad5839e2b529bfc1cf26fd20ce3f28832a8c713240da80b4a8c31f94a21545f804a0202a2ec55f03cd516e33886d0a8b31fbc4404a8983b22a22a2bc49701764b92a2ad3b30b3d514e095810a909f0b1c42754518a06042a427c667109e509aa27c1db017d51362ae855b0c29512e02584ad26d9213e4e3884ea893214447a54478aba129aa22c0410c0e1182a21c061098a02c2a04c46109c250221bec55303460df2a20caa708562beaa1fc2e9016950f615b8272a5a7132c969543b8ef2175c2bc543987521d32a1bc399060950d63b784290f5150ce213816ca863133c0ec8aa6a7cf035416b80a88c4f06d42e593e68c2b1854313870a828f032c0a3542fa6ee4f84a16c7ef114950ae26281ad253d50a602784ad27a117de14585f7048d509e303941ea84b17842c0542383524b92a10c39f02962dc2a0fc6670d0d152e2a5895e9cfb0ab473e415782ae050c1cf541d898e213294dc0bf25364b82a0dc45f15e1506617f8301073d505e27b93b6a82b17842c1541383b607741cf529b88564a6a9bbc5cb26ed50460c6940f81de05b2a06c4cf094d502e23384690c224deaa04c0e7002604341b1825ea80f0e7c3aa8662a80b098c01b54038c4a1702a00c1af0aa205829ffc06900d60e7a7a4c1d71e914ff62559370a7ef01f49fb8080a7f7014c9fcc4ab26d920062a681ad100205829fbc2bd01c14fd60a5907ca7e7009c13953f1a68a207c15053ef95e64b429f6c6d10c8a1b529f5c14f027a0e7a9f4c1a901614f9e9f0820327cb20543f54a1d829a2872991c04526454f8e0c68a1ca7c313240da80b0a7bf03bc9eec04527b313fc9ec53db808a4f660a68106a7af147426f53d580c213140d6817327a702c49608096a7a313ec23353cf895e142e3c4850b0b114f3633892d181264b429d7d3af0e154f2e02180d3014d4f2625982dd009a02b2055c4b301ae0b5c05553c7858a02629e2c50f09c215029e1d3b9258d4d960239364a78313240db80b493cf06a44f353bf820a1cd408353bd839e133c54d53bb819a134406089d315354ee63f387db01314ede33a86730e152b06270845f158204229dacf3b0e1619d425353b390f222a29d8c4570956129a514c0531451043e255810ea73f13249cf53af81e2137a5bec03104e1043e3158b7c8213043c00e8108a757158438553a581a22b5417e80c1039a07244e992a3089a0d325c0c4af0d461e243c18f3b17021c2a9d1c1c326714e86257861b0c1e3cec2c385830f06253251ec05314794e7e0db80b0a73713445535395819a018c50a53938fce1f6c04d53918c3a236a9c7c01908d111b602a862b08d91ebe214876f0f5d290630d8a40a71b122c24c86a6a70b23144255383817e01a41cf533b89964cea9c0c6710dae1a9a9bfc4cf0b7d4da69b4937d8cea19cc9bdc4f10a021c2a9bbc5490ae904fe0a8813e90df21bc9bac7e3012d4dce30f8270a6e301249b6c50308cd4da625586dd0c3a1a9a9b3c04b02194d9615b807a82470e7c08fc11f024600da9afc7e50161200640087eb01614d6e3bc868ca6a7009403e534d8e0a18ba968c4cd25a14d263bc8688802f005c440534782a6020a9a0ca3902694cfe256804f014d4cee02c92d28c27090c309533983064b92999c5e50b754cbe36a85bd0c624c9e2878474a64b1524440532185c60312487c85d121d4c7632086cea623121c2bb530f83062872316c6190c5a1c2a984c63d16254c1e95f854d02c2005442652e581de05a2870c44521c14ade01d8096a21712a4029910aa53f0164058529d859229f20a3c2fd018504e609c8147073d184e3098ae38c7a17ea56ac0d105fa13440614acb80b2) (ReplayFast.packedGroup 6 0x5236258948caa5f013ca9746138cee184aaeec4990d51576e6168bff0f7e30ba4e5c4af1395576606c844b069d3ade121936a9d633ac423b8eb6a7bf06349ef55d78236079aaeac559030e161aae9c4390639574620f830aab9f1e3ca3e55cd856e020aae5c5490b3d1ac635885a0ab931f64ae3c87b0b41571615b9322ab8707140a5907ca99b053ca664a1d808a2872ae0c045028a4c3a4dac9b50d9556c602395b0ab7f178c2c1556380a2558aadec5d309a556d63ba868c9387013c4e14a9f831a2a7aab7c5570c29509e1639426a84b154ca12547d8ab2064c2c441c5830a0f440e28166a83b071c2af818502d128560228a14a64f18c499385baa7b30ba496f536b8c861972967c15701014ad60a693d8a2030b24768d57f12765642766c1cd1cf937be02492ce96d323b442b46d38da616825b2c0f9006d2d8602c93e096bb15242bb477f91c223ec3bf4ac988b22b225a0c2dd0d552bbe06594c4959f01cc007825c955b11542a484c110992a1636786cd085e19e495a4a598abe51f2524c61d08c911b6255846c945b06d426485cb0a9255ba4fbc4c90161243e02580ac8f371524a0e46d3882e1d841e6890f0f351b3636984990d9926f6ada936b2871252625980ac924703bc0b349158a4216ea21fc7ad132a108c202443d8eba1dfa1e5c71f08fd0cce2ca84ec86470ecc3a6424b87660f2a074c7610799021e6f78900805b00b4151830916ca021c0748b68810f00b418482a312462b3c04383bd0846092c227894916ca128c2498093044a086411889bd13ee2d042c3815b0ade43ea125c02d0546021c19e8948810f00b41848b6505462bbc3df808681d31ec4043cb5d0cae2d82016c02d14b22454049808f010e02447668ed1206242948808949087e465c01e95bd155a292404e87d92b7e0c3c1998337064628b45778a85074a092c13d840d087a2194acb80e8ab7f56f452489bd155a10fc0168a59011e0b841f883e507fa19ec5778acf16ca102c38d875d0efa53ec1e655bd812644040479031005a2964251849307ee0fe44de817302ee455449b920c8f9b1d4498c443f805a29641668249005a29644a482db087e2b3c1b88aad149226f41f883fd15de2d9420583a30e361d743e683689493024c880808f206205c40b98a3522a900b6016801b058629248cb95bb86e209d2524c0932202023c81882c3094a124c16282cb23c2485435386ab0f1e48340bb8949137a0d041fd8a49145924be03882a0887f248c5b483e716ca023c17083d907be09245778aad08220e8c38d83692696218c21f8b5d067624baadcc27b053956de38d847eab6b1c541b440e9909203a43e34b318126024459855b385964632ad8c2af04e156be3ae895eab5b10b43d655ab8f6a1e763ac879cab5310941ea55a7897e4d7e9af92b6ab4b1d34ad1c77f2b4322b44755571899655c2429c88909a518a62a6862910a6026aacfc5892b3b17f42708460ab371d843ce559980e24cd2acbc05d00be21225a8d2c902692c2e1fc8588905f212441782ee936326c45a8857116152c7e483881e93971e3c35449b1936215b42b78b1e936326c42b589ca93df164c2cb89eeab2b251c4a18036ab2700140b047d5808a1f52ab7d56f0b3d0f0e1e1839ea7b30114a2f93d8ab2305e404d558f8b8a16faab2c04301a65592ac6c31b07560c729e3c03d278d562e3c6870aab130a6c162831eab0f161c2c184a70f1a1e1c27b8ac8ab0b0db415a826cab0706249785581a6760ba4419551989925462419c833063555ee026957aaaff1754269557d893e1b52abdc2d9015955c6ab880b2aaf303649a34b0f961e15daabbc49f006d55d60a68082aae7108c26787aca98b0bf4a624b2b80322caaab8c7ed11ba1ae2ab7c8af0fde02c2ab6c9d3017955ae96e809aaad312c40c8951aaacf03cc0e08168aacb066c052556386e209b2544c18b15115586076813b021518a60bb81608c2f18a430b870aaabf031410d92e0aabb171caadc4bb09a5556625e84bb24b94a9e24792a6aaaf0ea41b4555586aa1054428555384fa55462f68638aa9f12f42694ad38126158c1e98ad2921b24343ce554d8c3e12cc16e9380aa970dcc38555498a9a05d40b05547808654baaa2c8cd0d0d535e57d944129ad1a4625784a10d221622aa1c7750d0955061648098aa7f12141658686aa7b0b24533553b8c3e1a92a9cc17926eb15dc9ba88a4aa6f03dc26f55358036119aa99c853012d54c62238346a9bb537404d44ed822e22d209bc56b0e3213b2097c13706f604baa97c4ad08cd54b646187d8aa5707640b7552991ea1d3aa93d47309a554960a68544aa4700c400f810a9cef014473b8274aa430a749c3874e9ac736fc19d8d6289d3135427448e384fa17b4471551f82e6531aa8ec74f114e23aa569cad302d9546e02180a6a7e700649f95519836e4a7aa8bc4a908c954565d0845f17493046600845f1821544e0d28108aa231c4c3a6550f8af61cb43c8550d8b5a10bc3d6548b8962522aa85c739076a044c42441e586b60d840f25509807e0262a83c4bf01654d9e1ad836126cd5126a24874c91874afc3f284c9118554163078f3a8243048401b5503920e22c2a80c4bf016953fe022804b01bd53f692681b7216950e638a9438a9f71d4447d54f98942125ca7bc7450e861b2aa7ac0510209))) (q (ReplayFast.packedGroup 6 0x18c4e791c481d700fcaa087d9257e1f8441b82c900c6114c30386030bfe3a648d88e971d3a3a6c260932311de0a541568f4921d605cca0081632c2e03ac33586f10636215c7a9c413079918ceb1f84b72cae3d4c0a686329563507c9014633807e55043f08837138e0b24031806f012a273cb5b95ab099e2ac417195d30c66509c9494633a38618cc8d856b780c600fcaa087e1106e0b2495782e32ba648127a9c14d1ea55a36303918cab574a2ca1391be9ea758fc01f96572a820b2425b91ff00c6273c3ee886d0fc220740ed81dd2cd20a5458f8607288a098427083631d7a39f41b08f52963f3a6474e8e7c8c6700fcaa087e111ba20dc4e382c90cce130ca1386b929ce563418e86b7063656ac3198b1f053d59ee2ac816ea80305cca005657896e4802ab6c52129d9163e333808901321f843ec87db11ba53ac442858eaa7f025c9b2c7db110a556a96ec5e7046912de23b84b723ad2af614a93228b1f163caa744b7ac7e11dc55e958f26ca03340a984b701053c0e96e9540896f0a540a980cd00c600fc78182c92a821f843ed89c7106e221418d82e325c202f425b84d1039a072426985c5057e5a8c78294271d293c0e14a80cd00c646dc7808f0325be0ab415f82e32ad92af655e96468b1f163c35a4b23829a599255ec47722922af4b1f803f2d7e55043ed888508ee556c8fa4abdac7e00fcb5f95410fb622143f089c708ee2c8c303953f09a6452423b8abc964758fc01f96bf2a821f6c44287df102a1f8441b8477164659ac89e91b92d1a553a742c14d09fe1512591c2c9012a462c2678063139e04acb5b8b231d0a3a0cb2b4b23887259ec591831cad7f11dc8fb565780c64b14b2b89ceabf717540bc95faad7b067c2c256bb858a46dab5cc3b7073d5ade03189cf258a3c1c7849656a58b011c9625193858a464aa7cd4f914c55ad62639616ad67178c2a988e6ad630324b3b56af899e073c0624a0194021a32b56c7470e8616f2b55c04327295aa673e813f01055a9e0a496a5832e0dc408442b38eaa0e7a0a8c04702a20acab51c2ad1cfa57acb50c7410a854d96066806302a64d92b4fc41f06095a764188840ad371dd42c2564b83420dc4b259699806253d2b4bc66709862132b4ac667098621e2b49c4230f595a3e279968eaccb13fcb3256918a3a1c2ab47c0f127ad5a362ec91baad17173c9075677809a59dab40c08d2d011f1621c87950f895a263338688a81f0624a075687918a23c2b42c5d920a526e69a189b8a8a7080c0739452ad070fdc13949cf808e273ab40c54d29d550de1ca9436acff271c346567d856e2bdab3dc4390bb20822b3cc35b06be09cab3bc2d92ceb0684052413b808a04ec0768106ace71c6ca60567195e61b42b37c18b02d959b636f8662acd70adcb34c0632645599e09d80ed025159961b89512acc711f423b8e06ac0f133c0ec960702dd597e2a6965eacc3382423c8ef2aca7181c4a5563fac7e594cb2e4b35938e4d6a567c81d0fae2b3a585cb35031212c42ac8b0b2919597e0ba8574acbb47c4b2dc4791f19594eb219652acb30c040ee92aeacaf133cb2b8ab106020bfc0ab5657856e018c0ee80b92602055a427c453109d595621c85d1040d594eb1f9026aca301140a680ef0316041ab27c6410cc15936046854d2afe53ac441564b85b2558a13bc2a704ed5926abf93071105591e23b958f88fa3e2a46cc667110a2364aa7958f0d715916079816eab1f1e4cac7563f88ee11f47c5963f2c87031cb20c0630fa958fe23b9024a6031904980563d90aa1f22b1dc0ef0312041ab1cc0ef031653d2b1bc55902d551562a485cb28a9585e0469616ac6b181c1638686a9af018c063804329ad5516aa2955aac67011c170563190fa232ab17d62d0b061e3479d562d8b0e161427e8f3aa8231564a08562b8122018c02389fa86970be4061842106955016135940496fb00745be562986b60d7c13a52dba5b60272a27c069289d589e2a681770aed58960ec9623a55e00940b75621891e1284354561f80d64a6a348c4af0d4a1a443554fbb897a12e47dd4fd38b8e174c7e94b71828a2dc2b0ec2d50f1e1a927b9cf730ba63daab0dc06903b61484076813d0251460e2e385d32305586616a89caa76b12bc9da537782f24ddaaeec48b2bb9585e2a8884cac2b1b74a9d56138a9a152489541638aa206bc0b156118baa1764906560b8baa582ab07c35b06ba101ab06c36106ba05b2b05c5cf0bb24a5ab04c4e129b9581e01280be85670acc03d54238316508ab02c0ef031601441b8810ca757158c9d54a1580c6033450a560383b22a7aaadc5cf2ab5580624795ff89421aaaafec8852ab957ee2418576abf3533c04b55f7899e073c06155f5804200d413655f3899e0312af8c36d04dd57be24584990d554e0e4e99382abdb13bc2c455eb8e8e04941cf55e9895e1e3c0cf8956a213131c88455e7888e0d3aaf2c13b16e1578e1b8826eabc3536449dc93b2afd53061d394c0a8b31324a2c480182ea2002983c08d260d10fe53b843e93c312fc4f0462982ee18a2a50c3a7294126f61d489bc936305c44d855df8e221d3a0a5c045029551e636e9478aac30114ab055ab882256aaacdc4172b35555e38a9556a6db014c9b654ad875252b2a55c417295552ce26894b2a7af156c9eb414789a2051a1bec4b106f9) (q (ReplayFast.packedGroup 6 0x47cabcac47d23c559260ba96488017002c00894eaaef317a42a25469a932033c0d284ff2ef23dd23cdc79b2eb2033c7d9904900762a2488e8173012e1f7c45087e1138e199c93594692f2a498aa34c1a509fe17842c297790eea46c416586888f375d64824879b2eb2033c7d9977713b646c493182cb29061f844e396e724d51e6e9329049019e3ecc01d80890cce48fc22994690f36498aa34c667034a13fcbbc946923615e5e4088202acdf03bc1e9966eaf2b15345a6479ba9061e6c3ec57939276520aa8bc4a909f6545ca12579180125a02aa1c009012d545eaa19516af131ccc3855787a51a172c943577d8fb62214ba88fbcaed31f6c4429751249151a6165860728d15d6606797571ec611ec8a59757aec25df4bac89db2eae5e1cbc0861d2ed15e1e06797892f0e5e3e3f089c72f1b507cbc5c5fd2f015e163338509221612a42fe86850eea5e12bc4c2cb2eee3dd2bc3c0992b2200f4bbb8f7eaf0b06942c45759aefa5d6406784771f11541630d9504aefb5d84bbe57838c4a5e06029850308d55df623d977caeff05cc88a577980a20b3415883712ef15df623c977d27f64792bbed0272efa276c90080530a0611ac2fe91fd29061f844e396d124095df623c91e4aef7125c2c45779821a00c4ab1577785621894b64571785625c5abbac0cf1f1d5dce23b977188f63e22b97c0f72e5d5dbe2df85270b855db60ec80c4933b12642f0851d13395d0eba187dca92f3ceca4b558b895e562aaa1c5fd2a854da69b48a48aadf1554ab7576b803a4f5abb4c0cf1f255d9ea0f85fd221529262558a48aecb172c0d785a0aec703bcb37576181965d7e0259674aebb15340ba8b4caeb7033c7c456d18ef25b42bacc0cf1f195d5e0678f34aeab01249ca575388ae01244fd553f82e654faba8c5d909a55d3e8c4974d8596408aba5ca4b04a6296aaf3c2d52bcd5d26466941eaceb0b4cb3a544f899e513a712ce271c4a0e7ab7ec0472df95d1e24385a0ae8b1bf4123574390da1182ba0d01b08ee406289ac17322695cfe3a3853eac7f179c6ef55e5834a4f72a10d5e5284143ee0b9817921f5562e3c7963e8f0f1e1cac556dd8e821d1437986fd2db95cf62eb9280ae77094c50653378df64cdab9cd4cf01315cde0cb837107fd3d7e27b80f1020d24ae495817902e63d7a73ace7502f23a7ab9ac1970f1e3a6ab99d45d02d95cc61fb810aae5f13bc26f4911835a2444aa4572d87b605ba9d7c289051a0e7a7e9c5390cc53f3e0bb88c29f933f4c7e485cd1f9d1e0e25793cf0b121e0c9d755d9857a1b7416a95d8ab7f154c0cc95beae573944729870aae535bdc367572789421622b92c0ef03060412b91c17721b55c860d69548ae3f0f8c086571d829a58e2b8dc3712ac600c40a68104ae332cacae257178c3e5b22b8ac78f095e58844ad57138f1e12bc35557118caa1a92b87cf8f0ba63e5ab86c17722595c2e0cb8ba6925724ac7b55709ad1e1c2aa6ac4cb0aa206dca6a46918f1e1a42b83c1b528855bee3f296faa7eb01fc9fa8082ae0b108c368570380ae5712b7bc2f72ded180e1b08602a5cb062c9725701888241f2b7fc7450e821982b7ec35b06be09b2067c0cf2c815bee54f81a928855be6ab180272b895bde17d839eadeb4a8c1a456f3859644daa03d2a3280d5ae61ad96b8ade30dd41b7839f2ce31e94b479670addf01ac98056ed9f2e11f490256eb8e8218bc32c55f78aca129aa90cfc108f24992704c4791c11113606895f705f217940e796ad28ea01ac267844ca9230ecca90444d82724e0c2269490a8cf0b2c8ca4a81a6962a02739d4670d1939c67388e73073d5ba6264884c8913131c24456e78ef25a22b72c2cd068d5b8e225819f08055b86b7296e32dc15b9623c91f12dc711f423b90031f155b868018f8cadbf400c7ca567facfe1f82b6ec62f0cbd5b6e013801f00f95b662e987792a9e2334b6844898ef2199c04484530b9215243cd84891196117cb6856d78e021e42b6ad0031ee95b4e27087752d795b463338684ad9f1d0c36656cd8a9215cab4cc3712d315af62f396bcad97121c2b95699ad32558ab64c2cd2bc5519e01f9466ad8f4eac0b74f4da0063d32b62d0031e9d5b0eb5f872b0cc55b060cb83712d315afe33186610be218ba4a6c4fd12995ade0bc8b4cacbb05cc0d79654969b1de45a65453a80206bca2956578e761cf435a563f8ab2064c2c3563986e258e2b1bc6310cbd2d762e58b5cac2f0b8c96f415180c603340a893baab57157cb1244b7834a1612075c4b701d64762a99c1872c6d3a6e2f384ff0b093a5e0a485e70332161411b83ef02110f1e3aa83c695631c5442240eb896e03acb2e46338982585a075ca1501d517fe0b99533280103ae07584b7229503aeb2b863301d605342ff48f98872082a335c45b048600da2ffd63f00c612dc4e796b7059200fcaa087e1138e2ac42c6885f007e55043ec808908a6181c8e191b10cce2ab4b0b91bd153e43aa075c6332c7e12dcb2b80eb007e55043ef8815035204ac90285d108720822075c063139e18ccb1f803f2cae55043ee886d0fc2207416484b701d61184270866b0bfe05c40b990eb26460a54560466b80c6075c0e98ebd008a4c8c07788f90c070d6c08545ffaa821f7c40a81a92caa018c3ec92bf05924c8c14a85ff2576004ca0090f88bff) (ReplayFast.packedGroup 6 0x3840418dea95cf39e47178e450fb6221473484b9097e1f7c40a88350322051c1878f071df239442ec843902f22b9c5544e6989a655fc2ec8f289553134455492ae9c8b38bc6fb8e69028d38be0c8946095532aa4061483583220e3c1c68383072238940a38e791bee0b8c72295d3106a1f6c717878f1cd30c3c04d93c702e239d416d8e049c8b38bc3c787751bee39e40c88e451e5217540bc95910fbe1f6c45088850aee120cabf4e2f871e051c187838d060a1b5c1c78147061e0e3418286711cbe0b8c6fb8e7907060d741ad844f080605c4717809b0fc220dcae98e691de138be1c78147061e0e3418281911c5d39a623b8f069c7f4aac3304e2f8ce2397c71f8e2e9cbf12ac30e86a29c7f11dc7144df783220e3c1c68383072238940a382c51d1a38f4755835b08fa2e146fb4e3d80aa0b6cb954b8585b6187c5c249fd86ba0d844fe4191832238e6bb48eaa93fb4f840588e6913f9333e6678df69c0b0e341c1835d06b6113c1ff4ded831e51720c8c1a10321333e23d8eb298e306844e14c3b987607d40f68cce987731c40f88c3a93fb02c40d68e5c8e13381414d8e948323140c9b341479d4e051c73c8709032124ee25c957f2f26395248fc08f08ae013c4fd41919c9a12fc0c8893b035a05ccad3891f13fa37b4a6380971bfe000400289db100238324fec2c3256e27f47464e19a582531a4fec2cb1d8d275e44294cb1105247e0c8893b02e6026c6f684bf035a1f643f280b100ae0e341c8815903be01141af836113ae247c19d89fd13fe00da48fc921123e27ea4ebc9d913ae27ea6f6c93b035a06440b987d90fca510cad38e049277064475980611c3224ec23d87071bd924ee70c8eb300c2064425f893b0fb21f9471c80b0927724ec04d817128b938e60c88eb308ee386403096250e0e24ec3ed8893110a12fc71c4707897e51740b8809b0fb21f6c3f288850e0e02c270cceb3032211ec76382c3059637dc95b8e8c8e0f4f840d487072afe3c8249dce6f2932396c16692b68e0f0d741b0967a8aeb05e449d809683231c1c37c85751c32023c0c88e3d01aa010c72f8e3f00ae0184ba989fb1e023a5431796531db938fe25f87e5016206a49f08e3f1cb9397e16792b69c7f0d741b08e5e9c7b15d470c8e3d031238fa734c1a91cbf05bc2af8ec49c7f15d472e4e3da8ba37b471e847d1cbd38f616989c29c7355fc734419183223b0470dc8831dc5064670c85750322397270cc57506ba386c70c9411097e38e4b0694431c5d15d625f93650aea38fc71c81750a9a38f444e8b4d1c8915d62ba967581aa010cb3a4ee3897e55fa2bac1ad097e012c7718e0d0baa05d42a68e3d102222741018575025613843014ee3adfa11f4a258ee2adfb12fc0d6929f2c1b1f94441957ea6cb518402593648e1339e40a38ea7071e0e341c183912dfa1c24712960d1c995e4e23b88931c9d58360b981ad2c1a5e4c161809b0fb21f94a218eb2af274adc746803d27aa3acab07c1a52c1d58360b981ad2b4e37da71ec7e5257e2442384d6fd1d4e39e40a387089c3306a41ae83611c32386c0da816f0abe38f2a30c38d07060e441c78e24a8bb0e341c8835d06c2059ca2e960c8e130d7438494111cb91c26384976928c24fec6ff8e291dc658940bc95a6a8c35da4a3093fb1c5151869fd8ee32c4a5e4c76e94610fb15e4e0bc9591012e0b0c01e92b727f63a42bb4c4771d651c269fd87091c9d5cae1af835b0c5609d2384c7070e061be438484772e555bf675396fd27ce2a42b7ed3911d5558961ae8361035206b40da8e5f2ed23b9aa79c04f011e115ca794f2186ba0d8473497691e414d960d181e4968b0d7c1ad8b44a56f0abcb7e41479cf23a9c0a392b726ca5e4c23d8eff2c4a276c77c56259c5e520c3ef88a127f63c0430c8f0505fa5894b5b8f06ac4b0d742a3854d2c4a398abccca912f31583e3c7960ea6cb3a9c06793652f3337fc23d8edca6cb033c548c47d15214ade75380cb2f3a531400c96749e4b0d6c1b09450828f3a9c1c683910b1a5e640f1979f256e032c0a392ad1e4a5d5c77c52b79cba5e4c1c7838d07060e44712817326ca4adabcfc38d072216340f180cf2f3e5e84067847b1bed5e862e7835b1c0a38bc7318179256e11f43ec87df1dba4afc40a80530a06514abcfc1472f3b3accbab8ec8af335e64753579b85fa134433886d90d9d5e66bc9847b08fa0d6c1b08edd00a6140cbcac18b02195e4e0678df6af2317a429e52ed9bd211ec717419183224bb2bc2c4ff2a855df60d19366ac0f157cb03491780c65d4a434c3a3122e21a2bb4c55f02dd580e0c992ecaa8701140a6860286ef0ddc1e6546981d64ed616f8948a5db1564b06511f834e1e3c16f960e9eb7041c1dd810c9c0f0ac430f961507f609ba3cdc61b27691866bac879b0c32409425e80cf1c0e447c4ed8fb502f255fc442888315121f6c7ad9791012d447e70384bd2f265e62888c173223d3e9695e941e9c0f12f40678e071f4a00fc88895e11f69444606784bd2c063d6c0b9977d012d381e25e979308fa4904b01911102e65da495b46198f365d648128667019e0224bca8e051c0e3edcaad88850fb6246ca4c8f7b28d218647da81792a86162a30cd10b25da186479d9784a8d3033cbca8fb72ab622143ed8fa529b251a47da5795897a5e4cbca979993b6))))) (q (q (q (ReplayFast.packedGroup 6 0x4ee49f050e18ca21512731c9b529392c1ea418179160d386e25f81ad01621f9470d43c38086031c054411d836a50fa060c4d100c6030403e807f1cc604741e14281850200da6b7c76b0f4d23fe0d28690888b140ca9242b98c0e35ba154c09109a24b6211cc1532af20ae4154823903a2072caf596a111fd08e6abc815301b25ab411c90e1088a01f4ab688fe84c30074012841d1cfa020212dc491291d001e130800704b54bce979952eaf4717d412355f78dea1bfc31745f9806a091c38286ff0bf257dabd0c11b0b5a078a487c1a1121d5d261c983850581569e33884cd276154b60b988c30fb2547aa94c75101d1066627f81990bce04ec7af85250a7953160278b55095a13345b65447ae92553a734caf31cd14b760a992dca5f714942a14d73888639f26b7c2cb2a5113f627e94249a031d54a784b6d88ae511ca054b558922531259ec301255d243e25982df121d2c9e72d81772a59282617f8f4893e709ec1888b6c87730d6c1dc839e93df27bc5aa8b270b3627ca4f7c9ef167a16545044cff99fe35bc680859b1af533fe6b98cff0b2634226b9c5950b2e35ca6f3d5a725f6379c6df579fa7c251ccaad56ef818e546a978c4a925e1569e3c995a6854f0a9cb77463388aa18ca74bc4ff1d2d4c061539300a30717548c1490989962422a19c0ef28652d1602a8b4481d3105c074572f8aaa5cbab59c1d12d6553e626694f89d37066474d566780ca599a5b8c0cd16e1585616896149e2717047895587834a561a997c4cd265d2b060208ac0af3b1f6c9e35793a6c2531abb4c0490c4a0adc235826f020229326f7c0d91bdd583625c960d13495d4e3128990ae87014c0a48503261d5cae264808b0fca213400893e0a967134406480c129664e0ab4bc4552d2d5c7e0bb84cb035a4c1c3ec94810002001440056f5a9ba1f8427089c729d15aee4fe80c725dd4d9e442936711055a0e0d68c808f37183c3cd567b819603aaa62c67928150d2ea62806905fa1b6c1a596f4acdf22142b4954e90a7271c4294927a83e249c4d25653936a0c0aa73c66729cd50fe265943eac4b0b24b5d5353803a4d4a8c9c2c92325585e0a281970465582601e8098ac0f0b248eb55fba206487c0db90a6abe75a0c13855bf8d8e10b43d4535d8e564d7431755bb858a0b248e4432b86562bfaad3d2fb2b4e379e3dc8de6ab4f1ec46de4de78f7e379aa94c03f2e860272a8bc2cb05924662437c03f10de1182419c8330165532e9bb8179285e229400087e3290151f62b1966ea8ef031c9564ef19de251f229fc5250a7d4c0e98181991c5e0fbc74d54158aa613eca0a543d81d6037a9fcce690cca545a9e5c4cd0d9d4df616f948aa6cf1ffc3f28910a6cb1f949695311a6fa4ec2978c5092b7d4b5e0d092f0a56f07642df4f91859256443f087df138e22849a484872d6d3c9695e95909e43063cabd4f0580c657ca780c1ad28853bfe04d87e10fbe271c45093110d153bc60d280ef2e3e5042775c19501a64cfa771c1132aaa54a276ec47f02fa20244214ec586d2524c14f4e95abba1b42741ccf119da1edc6724e7580a256ea08ec11b023a02fa5fec7b117f939be33985fa9cd3115c254949a9cc74b8421580be8b5716ac2d284a69cbb06549e54e5b82ee025a47cc5d711f127de02c89f69caf19c48f6493b8b8219ec01c87030df20d741ad844b12760b340cf87910801393602a82b116891c2601c80530e1138be0cc81491c5d05863ff81609c9712b497a45c18b8238e26f8c0471be12c5e04884d1162e4aba724c35b06c228c2565c4bf1595391602292d69c5f13fc0844de988fa37a2709c1950155384616882b10c3e09ba706c4b301924bd2702c29b25bd37de33884af293537c61af835b0c3e50f26f5c0d309664bd24fec0cf01d524ee1ae835b08960b341ff4709828a3c92383c09b02e24b5a2e0c05327f23b1a105c4ab28ed051e14d96168073082c01c8707028e0c3c0758eeb122e384c23d8f008073051c187820b0e0e03ac49d81471c5e0b24187820b0e0e03ac1ad83610b8222143ed809b14fa02640b88dff0072140c08645c18322051c18780e50e1238bc164870706ba5e644fe8e831d2a556c77f96071f2218947318ef90b8205cc2ea854d2c1127f638484b908f6134c6f98df10baa3e447064709828e38bc3838091278e1f843ed89c7110a27f4bcc8709097211ec2698df10baa556c7068e110aa6545c267866529611c260a389fd049238bc9e387e1106e0b247418709063e10e478349fd828e0c3c105870701d624ee75589178122245a383c191071e0e341c183911c4a082c0a387071c96395c164893b110a1f6c04d94db02e25174724493b8e0e392c728847b127637aa383c4bf1cf21c1c3ec87e513fa01847594707828e39e41058ec705920264a6d80010e0e3972573c88511061f6c3f289e0906b3b241748e4c8417051c187838d07060d741ad844f1bee100c0d28ae70fb622141058e79106a39a26fbcae70fb622143ef88a11c5e39e43ba878f1cd257ec7604ae79c5e37dc73c8147061e026c9e38e4502e205ccb018e0505b6396a41ac4bd09723c12105c147061e0e341c1835d06b6113c573878f080605c47678df71c5e026c3ed88850fbe20543f08837106a39e40c88147061e176421c84d3063e081c10584bf052a06a409580711552) (q (ReplayFast.packedGroup 6 0xeec1b880952fd20d6c5e94bed8596463a5e9c44116070d0c79646adade64542043c0db07d60fb41f7843102561ab42e2822f010e139c0a680ff06e211ac581817922a20b2c89d8f6108f244f2581cbab174a54545818683007a46b2581cbab174a545404b86830fbe2c0c8b344e797be2e742b88bd0810f1ab431f83eb07ae0fbc1dd8c9f045e2f745eb8bdf17a21c4422f80870f622f845ed852f26b22f4c19f84d51782139c1d98a7311d61d3a356c63f07d60fb41eb83ef17da2d945ee8bd717be2f543de86ad2fe12fb61f683ef17d62fb2356d5a10d592fb64b68bed01fe11ac8f34bed8c7e0f5c1f78c11180e35e43418c1b18062fb43de83778e1e1d7421e890111f623b43a883772a2135e64b680db2411338e3ae83cf29f610f231fc3ef07da14e431f8beb0a6225b406d83eb07ae03fc1b8846b193e2f4c5eb8bdf179e2f445ea873f09aa1c5c1aa875d08be04dc8d49257111a18044704c9f92da036c90482cb1af118fe29885390e521d044b680db07d60fb41eb83ef06b608ac07f80f906e211ac64f8441067a0d0cb5c865d0c8218fc1458291192255dcbf79733087e046466c84950b765ed46718cd3144a323c607975904a2519c8e84ce396ca26a452d8a5108be5dfa64fc22b06e214c429c809512da036c1f583ed07ae0fbc67184210846248c2de97e916ca33fc8998b65193e329c65487b3252d370624b84992e65363e1cd97b72f623636bda81e3099e587a6bcc37112da463a6b3c9c301c659ec8c4408797be2f74bf88717010d35266a48d930ada363a6a4c5710ade3632669d18f05964822647cdc119a52d965b28c8f2fe635e2647c5710ade359a607cd49181e15bc2b58c8e9a9335246a6856d192d4eaeadd9061058e4072648d3ab2ec5303e6078c90afe715b46b557f197be2f3c5ee870f087955de2529576afdf128c24e803692db05344b64f2d9e5a198a603cc0708be3072bf6c06301895fae1b88cd92d72110498f57e9a3264c7abf3c45b06b65ae483e8245006d57fe24984a30b1125b61f783ed1cda08bc29a972701b60f5c1dd835b01f20dc41ba85390a5e57fc4b6844f072e108cba286630cbe18f436f57459e765cca4b6c35b077639b411783ef07da14d407c8371221614e4297896d0bc20f5caff83752e4e036c22086630cbe5b74a5196b919b218fc24e9732abff3c8c220833f1e5b4acc32c4f23ae92113a736c3ed07de04042c242a5854a5f02640c0431291036e0a680da848f0dc4123828480eb038403a80c497472cac96240dbafd2390c1f783eb2c020fb41eb80db045e08ac10a844302d657fcb5c87410e8e2efc7368f2d11ff2e8c5dd40db87de0fac35283ed02020dc447f97e701b632045f583432f593206bf48e4307de0fac64097452d713206b0095ef1e45036e06d810107d623fcbf48e4307de5804af78c811e4710844c34c8187760fbc1f586a50dba33a206dd7e707ae0fbc1f596012ec6040447f8371121e5fa472195ef07da036cb5c87471d1239ac71d8a5f02e65f1c6408f2281b7009caf78421083e110406295ff048e036c3828525177e481abf3c3bb07de0facbf497e32fc257bc14297e7089e5eb4210841f2f65261e4c385e8afcf0fac1f797e6afd30fbc1f597dd2fcf1b74352561f8736587abbfd77f22c55eb648780e4980301acbef4beb98025eb25d1d7e717d6056c5d187bd17552fae5f987bd17d55f9e5db87bd17792eee5d48bf102b62eeabf2cba30f7a2ea2bf1c493094a1aaabefc39307365f7a899d17b20be05cc89957e1891a127c35557df81220a2497057dd87760e4c0a4844eabff57bc60495ff0b7d33a6117844e99c70eec2274cd399d2334c2b58ce2afb7124c24682809167129424f8280879f10541e7479d8b2e106c3ce45dd916617724dfc9bf005a00daabec4952af95f66476824aafaf2e843898ba8817b018c05e57d589561192be9c7130e3233cabe8c9072b354e1e9c397cf876609ec14f49f3876627ca807c311201d5f361d99510af970adc5be57c98ab21602bbdc4211245375625986a29b93122cbbd4dc19b8215b42b78dc89b8337042b88dd49a8f59ec0714c9d84861c2a600c17118023272607cd470ae23532604c48b091e16fa5dfcc09181e2efc2c98bb4981f16542cb8c0eaf8f085421081e2851b107c14696b8af6b0854bda57c599de1ec467857c38f7a33babe0c24104e1403e13d9490a00f403cbac9006af7f1d043a2865eaf6f248c0b682152f6e5ed2bdec68317555c9e248972689db166c27657bba546198a604cc191812166c5db57b98c3e198abdbc4972c3d5256354962129295ed62108ce692d3119c4ed848b091e25a2bd9c0c300d95cce26f87730e15390e3a184232d71339e0ef8ce1ae66059a66cc28b05220a12600c5710ade3002642ce1f1c8218647214c819902321466c859b19cd32162cb859519c132066408c7f0b263212bd8c06b05ea02f2bd7c06b05095eb664e8ba30ad62e8264ecbab180e15b460b4b65993e329c2b58c9c850b03fc5b24281850a0a02bd5c855263120b642a882c9c97032472557a989161b3abcbc1ad11865e5abd3d69711955e963638304aaf319e425352f3895a4bca9face7d27e955b673e94f0958b1de4562552580b228b2a72c08b0fca2134058854729c9523e16e8270a7731fbc5b052d9807e) (ReplayFast.packedGroup 6 0x4044bb0844e9a675f6442b4cf78a6a0f5c1f58d5506aa04646b487391c8614bc60e82791aca33f420a83cf022e58f2675c53507ae0fac6aa81191ad21c3c21e8901afb22402671cd2f19c633da60ec4230b5a1eaca3e97c6981f16b42f44b6582ea05dc70f49b18e661bf470f837119a52236389870f1b95092e474824a8b0b52acacd81590b1a5f1a08cc5390231145681491db06670b148c7411986e203e408080ff005a1ccc328874107d60fb41eb83ef06b605240a6853118060ccc28a89b102325ed44918585138602b4669848b091e17d42dd828500ae22340ba906d21f25e7c87e488d9ec6451c23e914a8b0b0fb41f78585048b27bc9d6411987de040419981190a2a35244d883ed07d62d941ad802d0e661d0432880f906e214c4601814d029203fc1eb83bb048a22342fa828500d65ae41608421181e0c443078611263e0294b3d9157124605d4881488d87760524122935907de040408c83ed07d614c40a6837101f203fc01687330e820f5c1ad8dc1111a5ae421080c3183a334e48789c30c5d2236bee8245805a14c41f78333020214544d883eb02320d6c39987410ca203e41b88c03029203fc1eb84410caa5ae41a4806b111a032c14280bb048a3244be3968f0e1615742dc87a113de401c0ba8ffb2eb23fc24f7c1792e451456199835b07de0fac01687330e82194408080f906e214c4601814907da161407f83d7077627bc21097b52d72024428a806b01760a141228c912f8e5a3c385855d0b724d643d080cb19a65d64831913522f9334e8b691112095323ebbf904093df0464199835b07de0fac01687330e82194408080f906e214c4601814d02920fb42c280ff07ae0eec49189ef0916124c24785bb240e323c4a48c1d177e390c9ac82810691323e1f683eb005a03fc1b883ef020216140a4853106660f5c49180f9023227bc245848f0b76124490386510c8e1b3c6478289087e33fa647c10107da0fac1f78585029a270c7c791e7166311f48fe49ef87da0fbc2c287330ca21d041f5835b015a525423386470c5e57dc2f9828913de44cc2de842327961ea24f7c58d25ee33fa144ccd320510466199835b07de0fac01687330e82194408080f906e214c4601814907da161407f83bb083e0a240478093092604644d88b312266525423389ef2bee1eaa199c35b07de00b4399810107da0f5c1994c1d81ba22340724289883e0a341444c0388ae116c24694950c5d223639986510e820fac1f78441065a0cf432396b900d60314149848b2bba0914a774515af6a01ac210853102921d046008d8f2f8e4d6426785b9093a5f7a199c5310ca21d042b58cd519ca33bc6638cdd0e320d543ae873f09aa13a4446930d11c20ccc2f58c8319225f1c323858d19d611c428a456b99aa33942b58cee960719c474a496d8eda4b52016c10100590a9602382a489cf013405240db8f7a2f52043c1752d0500b61f783ed07d600b41dd80ff01f20dc42738087015a323c60e8b0312da08ac245848f1a66300c06d814d1acd34ce603844e991f0fac1f680ff010e02b4246808f09ce11ac1b880db067a5b7486e4c1d80f25f6c1604b03810e0fac1f680ff015a123c24584e7045600b44b683ef07760d6c6478c070a722c0c6744c078842108c4c34ba5891e122c21084230b85021e273802d06e20fb41f783bb1822021c6038c8e810f0eec07f84e706e23044016846b010e0fac1f683ef174a405c6018c07845614e40a68663068603925d2c0db010e0dc407f846b09ce08ac71183bb182200b45d28c0719420d0c7e94c078c0e0fac1f683ef16ca1a0c80f85d708be371a5d2c0db06e2021c07f846b1a662e92601cb6504a2303a5d2c3bb09ce0dc4608822b010e036c650844106865ae432e8641029a41a4827975901b9139e01680ff08d60dc407c808701b60fac1f683d707de0eec1ad80a51c822e946998c011806139c60395150d0605d47fc4c039fde41140ba97bd09cd2e961f6802d07de2e9460185711839390672080ff07d60fb4052846b010e4014804814d08fa3cc2720c3ed005a0fbc1178bea9c47403480286071ffd34ce7208e230c0e38aa016c0ff08d6021c4b683eb07da00b40528d332081300649197632f6a3d2424b849d180134ce82a814d08fa3cfa016c14d1a66021c4b680db005a59ec79f847d20a900b6043896d205208ac07f83eb07da02b424680e31e5a00b44b691d11e2243728e8cd331e5a00b44b6847d1c1e4372699cf2d005a03fc235837101f2021c4b680db07d60fb41dd904124ae3b94056848d029a43747d491a9005a4874163829b1a660a041604f2d81fe11ac1b8896d01b63cb4925814d1f52459e23d9240a1bb110419e83432d72336432e4f2d9e5a4a0c23e814d1f953cb630391bd029a11f47bf4de1888247826e6d31f058e404a6bcc0430149327e6f0856d1b991d2e3a58c1baa5223a231fc7190ae21d741d987b12b49021e04383bb06e218fc608c22b00f22f4e19e8f228c7f021c31f83bb06b62f4c07f846b06e203e46088087045618fc4b680db07d60fb41eb83ef0776306c64f96dd06ea02541f683d706b603940708ca101225dfc4918c9108425f9a64fcb6502ee05e41158095193e328607289fd01c1327e86e977b19d1306e6528ca11936321c38883b30e9e4d64474952919513046043863f01b6))) (q (ReplayFast.packedGroup 6 0xf5c016868f0e660d6c125844f26b20e4c21097a30c1e14bc0a697331b825eccbf7424b879a1b7403b4245877608bc29a83cd01fe0dc401680770d2e1ccc1cb86fd089e119c3c1407781fe0fac1f683bb045e0f342f580a506e203e4142807704960f5c1ad832311da0912191c3bb045e0f341cb839b10ba113a144c55f2ec50a161dd822f079a16141918289076601dc1258535005a1ccc1f583ed07ae0fbcb938dc901fe0dc4a4694110bd6053429785e113b65f1c31795f70dfa17c497b82850daa09e436f830f0efa2894480870f11f652449c482cb08f64a42480cc2308e230323bed03111f62fcc6178bbd02b61df247dc70f0f621d3c5f488fb17e90a2614483cc8efb3ff47fb87951ff50f361b880ff045e14d4016873307765bfc1e6844f0842108c3be85f1120218bc2978968920300b41dd822f07de0facb7f83cd089e107c3be85f108460e4c5818642879b0f5c1f680f9061e0d6c1f783eb005a1ccc29a8371088214bc1e697b501225ae46018900879b03fc125822f0a6a0fac1f683cd08ae270c233896909261d0c3be84ab2fd50f361b880f90a6a0464016873307d60fbc1ad96bf079a5bfca4a43cd87d60fbcb1095dd07da00b43998119045e14d41b883cd092612344c38e43120333643be43cdae4e276c4e596be851301dc016873307d60fb41eb83bb01fe0dc42f5852f079a0a244ed94110bc21e0cbe385f117862eb45e28bc702b611c487b4289879a08bc1dd80ff07d60fb42f580a506e203e403b824b07ae0d6c42e839b2f6e1b74122c24505112176220852f01fe0fac1f683bb045e14d42f580a506e203e403b824b005a1ccc1eb8e432d721bf436d878308ce25a49fd848f2f6a5d8c64289ef05111e0e36e862e879b08bc1dd814d0a5e03fc1f583ed0a6a16142f580a506e203e403b824b07ae0d6c2279359072e0e4c2108c01050a091428a428581f200b439983ed07ae0fbc1ad97271b9257fcba2845b0bea5ecc1424323864604646a783eb07da0eec07f85eb17950c8e01683230c8a0c8c1e68077049614d43c196b905220a2c01685f102321ccc1f583ed07de03fc07c83712aee334c42e8cd9092657fc5c48b1b0d5215c4144485d88ae1234354862e8f07108c210802d06460f34117853507d60fb41eb83ef0a5e17c4399835b01fe03e41b889691b8218bcb108783130d0c8e1918077049614d408c802d07d60fb41eb83ef07762e9407f83710cc217ac4808c0517ce30846158bf10e3209ec2b8875d08264c6c42c885d1062241417787810d5e1acc33d8bed185a276c21195f70f512e96191877d079a092c117811907d60fb41eb83bb06b603fc07c88ed0bd602945d284412d7236345dd8fea974b2404227842117763fb2480c31117cd17ae1a1814d045e113c072852f291a17ac05648ed924630042108343089d1df608c86608bd72e942f444edae4e272a1e6c22f02320eec3a28397089e0f341a18660879b0eec1178397089e1d0c3a2832302320fac1a486db17ce308461686b31d950c8e1dd822f0c7e161408c8c2480ef01dc19183ed02320eec117863f17510c8e1f683bb045e01dc2c28c9307de0fb411783bb00ee161467783b307de0fb408c822f0a6a0eec20f844f0b0a0f5c191852f183a4c542c68cd519ba0cd4641432389da5f141918cc711d633c420b97aa80ef0fb403b8c8907de0fb465c83d7195a1d7408c8cb70e1e08bc1dd8baf11d21d442f5830f089e10241e645eb8a6a0fb46578119196e0fbc65c870f175e23ac4568a7311e24ea4474930d07661ce41eb8cad0eba0d54016873311da4e2414e82490a5e32c426a88e109d617ac22e84790c5e239433d8c790efa30743d88cba91db0fbc1f68cb904f209f47218cb319761d143d88de12d7101de125853502320fac1f683d707de0eec03b474b8ea24c6a276d7d30e1e335a03bc07717362eacbeb8ba912022e7a03bc22f09da113c204842300ee0c4464a8c97191a32645e0870f0e9501de47691e1178233cc6648c95263609ec42c883105da0bbc05786af01c6038436f807712912f065e08c970f6232625e0cbc11996335c67a97d318362eba5e0c70f0f623334480cbaf11f72da498d48ed99da324cbe2831123c113b61a184ec911b23a45d744ed99da33bc649888d175e23a43a8931b198d092e08c83eb07da0f5c1f783bb09da2e7412583431945092e1178c871936329c652844f084632a43d89529049518fe20f832d089d161620f832f089d13b629a811907d60f5c1f783bb09da35fc69b8d831ad6356c5ef8713045e0d0c22793590842361c683876111d913b608c83eb19d616146be84ed0a5e35c2276c11907d60eec1eb8d590eba23ec11784ed084218fc22744ed9b0a34141e78857112e13b247dc22f26b218fe1a18bdc8b0b33ac11783eb07ae0eec2c28d571a5e18fc6ae935906862f3a31fc7b10eb224022c2cceb0e3215c41f583d707761d7431f8d35178234e43d88ce3295223ec3a889070b092f06117935906862f0231fc75d0e3218fc476c3cf10ae23b45d7c3b30e9d18fe1f583bb175e18fc67b4baf845e0fac1dd8423183a113c6818343175d33de1178d811a121084227834317c1240648094a899d708bc29a811907d60f5c1dd8d311ad235541d9875d19ee35b43d88ceb1a660f3ca558cfd02b205d40bb842103be) (q (ReplayFast.packedGroup 6 0x15bc41e94a4824710ac091490d8e360da2480c55d0b7123fe08a8134828300b41df814126b1049e038812c8243049c09048fd822a04ca47dc11509aa14649a8813291db1c7c1298ec4916735bc53b86a8910312f4ade4847834e534209fc13f00ce0194b54413f80fa01fc156813e8efb1c1c37c8eaa84c717f413147098cce132c44047079d723a9cb7080388bc709ac8018ea687771c2475c436189c226421aec35d06c2157ca95435f82e606b45cc4191843a02fa07fc0ff03223a9a07fc3bb06be03fc76382c71d190d7e1dd80ff0bc603fc161838f071a0e0c1af839106b61df4329870704e91df607f82c3071e0e341c1835f07220d6c1368707809a38922f1c2c91d8d064636e8f130e0e03fc16181910bc600e474c82cb1c6506460c88eb88bc7112c2f1470792763ae207fc0ff0df33ae401c835b06c2014c0a494508bc71c0c37c835d06b610041ff819f0f210f3626785e3039e2aca07fc3cd01fe033c3838eab019e11dc7044707af323bca142c8fd14f903fe75c8191079a1df414285c10e0e211c07f941f11aa1f8cb048de91c5103fe14287070b82199c01c83cd01fe1c0c1c6835d06b61ea442386071c5200f44f588ed0eea5b8a423c0392dc2211a142c77d0e0e170433383cd116639347518df3050a3884a35803b13d617f43bc910b1d3d22ce38385c1116658243f089c7283e17f41e680ff0e060e343d4910b11db1704b0487db110a553c3f089c7007a199c4f5803911da3ca43e087b30896358c5ff48ed8b825b9c76748b38efa0e3c1c8806d123e4bb242ec5692d2d211e49d8e908efb00e480183cc8e0f03fc76446978b96572a347c52b08cd183e17484cb1065166634d87b11601002e25e8667119621f4b2b88d510721f94174890925a602d418e958d0822002c2cc95970ebe24322fac4bd0cce595c3f282e912124b4c05a831d2b1a1d64208800b0b32565c48645f380c24d922f8c67b0dbd17ae1ad83611c8915aea1c856f2b4510f603084c505d220ca1e6c0ff0dbe0eee33d85c11d710dde4b081198f72256207fc0ff02310a161c7839129e504666678eb881ff046415b8b4501fd09ae01c8eb88233046475c803901a63acc01c819b267e11dc75541198dae1b6c08c8eb928c20b8401c826b0122018c066892913f509ae13587db110a0a1472c8e51097211dc2698e4f0ba6224c72a4285897e134c75984771d563b3c2e988931d8109ae01c835b06c21c1a125c7e104c6271c270969b0d19046602480ff9c723ae207cc5b5085e04942f587aa81b71064089934480ef174c2eb9160805b0eec1f683eb005a1ccc08c8077029a036c11580ff02020dc407c844f0842108c07280ad19a6302438285250a7509161cb844e81f303e4142920d029a036c11580f904d610c40958245240a17548aa42459f2e2c1c8aa40f984d6036c196833d0686110411580f9050a01dc08c83ed07ae0fbc15182450be6092c4f78376848b1d143a186cd1d060f3474481731cd6091467043cd82f239ea135c0db068608ac1b88101050a01dc08c802d0e660fac1f683ef04d61bf43a189b119a638ec72385d7087a15aa135c0db067a0d0c1b880ff023200b439983eb07da09ac1e6443d887a327c2b88dc4879b110406d833d07de0fb41f5802d0e66046403b822b01fe04041b883cd0be20a8c2f983430ad60a149d645f3ad72036c11580f9005a1ccc1f683d706b65d8c6488ce1093a17d4bd745f1a0620cf41a1826a879b0a1406d80ff06e200b41f683eb0e6604641e645eb8e021492252c5af16e910f66ee87b11bbd0f3619e8343205209ae4e189492d7d036e142807702320fac1f683d707de0eec1ad814901fe040407c80a501b611045f583cd18025ae41358d8d1fea23fc83243cd8e863a247958f110bb2305460b87b1183109ae1ad83bb07de0f5c1f6811900ee0a140a480ff01f2036c0808beb180209ac1bbd0fb229909ae22083ed07ae0fbc1ad92a304d5036e1f583ed01fe02941b88101050a01dc08c83d707de2fac28a8bd117be2f3c5ee80db06ed0c8e5b4874e81b72f7c06d8bdc84d709acbf28baa850b01dc736426b97d62e845cd8bab2fae2ea45cf843d2b425f32134d1d50592408a131c03f108e1182125cce52f8633b2123c26b04c61ccc1ad94052aee5fbc102c773159101de0a6802d00ee0eec134822f1e460aac1dd807706b600b4134822f1e461104959832701fe0fac1f68bd3014a14bc1eb86530496091c29a85c50e6610c40958e432d721b3437e862f13b625a40d481df190a0814122424ba8220a242f44247805a01dc32983eb07ae0fbcb10976307de0fb41f5822f0a6a0eec01680770ca613b4b1095dd01f203fc48785c5086204ac1ad824709225f6c60385e91c865ae422792b30a5e053436585c30352077c12282051c4d09161e68e88840b091473d820510261f6ca418df8848f0fbc1f683eb045e14d41dd802d00ee09a432984ed2c42577407c80ff121e30442e284310256119c354949f180e1294332849f0be622cc227814d048e5ae419397b300da06a412582451cf60c8c14283cd9e4e5d5c77e43239ce25d5c7324285840a204c40887db260e520c7dd8e0a849738c471584771c6909161228e3b16ca3872122c9ef21f63a2203bc24507760fbc1f683eb045e14d41e6858501fe17ac03b837101f2) (ReplayFast.packedGroup 6 0x16342d685b51b56369c0fd86e4826f108c1a1812d0432113c1e083d9191a0fc456d83bd12660e243b681350f4226640f381e3014602dc0b680e5003a020209ac76b0eda08642118343089e24ccb4985b7196504b61f983f107b20d0c21183eb03e204dc09a8d9f15b6347c6648db515b20d4c1d381ed022656dc41d8843147204b4037837b0dfe1db43b585f11b1607d46d886c1294632dc1c382910dbe4d64b5782df01bd17c61a186c72d261b7c34e940d060d0deeadf87a91b161b046d881f58e7a32b209ac13707e60fc41ec83eb03ea194432b813506fe0dec0898d0f19f2346c1e5c07111d904d61e086570ca20d0c9ac823103d6108c1e58d3b197a36846cc8d9b076215bc0388717026a1fc43f99343115a237c35787a90eae17c43c043cb87961b9c38f871b1b5d0f2e1d38d3f26aa0f2a373c3a704fa01c409a8ec50fe6094c9a595b71b5d07d632886570c9635046ce8d1d1b6636b40388253022659ca09bc1f10686108c64683d918da04dc3258c6a826f0f641a18423191a07c463683c126b208c463383eb18b631341f98c6f03ea16546328529026d07d61ec8343084632341f58c4d03e231b41f983c126b208c43738529194a07d2373cc6f18ce316c09bcc63026e195c62941378e360e9423f88430ca22244634845f026d07d629486510cae31946348c5308e2554c9ab851a83e30d0c2118c8d07e60fc41ec83eb03ea1eacadf87a90b1a1abc36086eb03d608c43a48c5b187231bc62c8c6b18ce0ea43de827f0dce07c23a4c3b50e9232f46578c7c8e930ed42ee8113137917761da8a8d1b42366438787bd0ade17743a646eb88460d0c64681f50f521b04adf87ab07e60fc41ec83eb089e0e841de89790dd6219c3a48ca9104a2792375c739156234ec6878cbd1b4236246cc81130e1e09ec20c81f10f7a1baca244cad84fe036a4bcc6c10d5e316c4bd8c3918de25e462c8c6b18a609ec6548c6703e21ef4373c6e728725a1c31b4ca98d7a16ac0518aa901c1323611592cc83eb0f641f581f507520ed462d41f58dfe0fcc1f883d90686108c1f581f50462113c1c383bd196e1d246468ab118b5323641289bd9562343a412c1ed02262a344124749997a30e46628c7d191a09f438a83530e721d3c50688e904a6036c6618cad0d3215ae36386de83eb1d5c1f983f107b20d0c21183eb0ad6113c1de8ca903e230e463e81f50e9107c64de8c4d03e2334a4dec1fb137932a61ec83f11982346463381ed199d15ae1ec83f107e60fac0f5856b1b32333468c456b83d615ac65e8ccb0f7a50e4475934b2b6d15ae3ab89bd18b631bc38a87bd0ad526f649d8d21195e36823a4c7570e920fcc1f883d906860fac6548ccf19a632f46658c39191a1c543de811323c21d344de88f305364d02669ccd318b631bc38a87bd0ade5692669c113151a368449dc7bd0ade24ea667c3d907d63664666ccaf18cd20966d0870f104a1d3a65dc113101d32e60198021020932de36086429967129c34e86de995f044c5464ca99a1e2ac468f4ca791be094c460934b2aad329608b8c64993f1c6c76e4c9d8e8a0a3c1cf4c9b8d960a3c3684c998956119a64bc4bf26ce134a64ac40d04f60eac9f84c078ef2174c6034c898ce21b5c3654c878a8a14f43a99690990b046cbe34c83895a031c96b4c2f858a408a458d7d1116130b617491ec98473084bf4902c98435fa46e64c1d8e8e5a82429c5d310a64d6a60dc4a305512c6e01f954089db1e3c27644f7a21613dc31645578aae1d942c444ed93962c6c2764c15839e08da608c7850f1611b431584f9193a2f02606c4bf2e71301ea9e8bf0980b376c6ee87bf1b6d300e27d96bc980308b40404bff8c0e5114b69868c97eb533c9e34bf3897617345f8d4cf2a8107260e48ecc84c71384131484d8fca199c426801125a513beb16962f09de1e1a5f6d56f2c012f9e96092d297bf45bc885469f8db2527a27acf3b09ea2bcca5846938d261a7c2534bd38f1e13b25e8d731020d2f3e02984a90a123bc2251c5550946125c3cd4bcba89a569a5e3c1a12af52f165d686a897870d8c0034bc185b639d24dcc9b911792ef629c80809777127c24e8773160a2b243d8872915f92eb63c2878b15912eae2e894d4975309fc35988bc901f10544af81bd101e216a5d2c42103cd2e8613d831505392e7e2af816894031de45008ac48473179411c413f8db60af406c90df027d2e6e164941f119623543f287e325a60004aa0418d831a156454f943303cd2e26163829b2b012dd63ae83ce85830ef414182c096d302e49c5416182c21f9a5b2c0f72d8d1a46164869122a113de0788051034a0dc427b810c8d231a44162861f226d1a4616282c30d22453489b8b650eea1e143c5915522962da48a9820b16892da62e98e7b1cf222044428ab91cea589c12190db0e16581427c8b45968a451a5b2d14b2fc65804af78e7b1cf22d148a3931108d92d1623b91488d230694b898e7b1cf21a4458dc4a1279e505a35dc4c905d21e5435d4b078ad2539a43ec54926b61de42e4947f11a120e617488cb11aa271c005887d10722224484831d0f76553a1a5c4d106952c0e1658a7c95671e1438549b181165ba24b4c04d014d24361a9840f2596243249dc3b50e1e569248fc3af0e2607cca50934f08fd20f62118b7480eb01d407241fd83fa)))) (q (q (ReplayFast.packedGroup 6 0x17c44d34903946e28fc33d849f091a192c3288a330d5628bc2f687170c1222ec48183f107b2269c50d875d0f0215bc2b88a2b0a66288a630ca37077a2be262ec22712b1316e3df87c1169d31664cb87bf12fd07c645381f098a700a424a92e104320312628c42d15fd313e51f87b5148531363a187631591312e24f8495189316d41de85850da9311e1128406988b16cc53c4c41987228fa61ec65504d930de61b8b769873287c3df8a3a986f2dcc3df8af4986b0c3c36e89990efa1fd2619cb8716fe1ee457c4c31866e255203bc077249617648b14bc597062dfc3df8af8962f03744aa4ad388ae2b4c7d44a9d953a2d2a56cc95d044e2d4a569c45722ce492a54ecb830f7a2dfa546c45723cd27963b189bd970e1ee45bf499988ae3aba4bdcb870f6a2e0a4bcc071133524ee22b914692674b6c2bb48fd836a4f4a46fc3bd064d234e01a8021005200ccaca48bf804200a49fb46e5893a1b92456d3850c6d0a1e1438642912b506c572488f8e8a0e5c1cd874311a5219e0d080ac907f123401080a907e2029a412c5d5192d20369b3957e900b00d4010861f291d1bae37592048feb127c24682d517891f4e09c83c68f9b1d5494d474d82a6537a03dc295025601ea375c45723de11dc8fd46e9899e02442ae95788dcf0e2445f46e5806605a41f2816e8a771d0429d46c5979612ac234469d8592183c17480011e05182e48d8ab90ba61de4b6593488b6b0ef419f93588017002cb4445b3952e1efc54945af8abe133c95b437f823610bc2d681e3132a50442f44127874e1c7c129836911da210c1bf8a39024d145e089840f268913ae26a88fd111e13aa193c41f064e113a05dc71b049e0da4a4980ba89871054194c15b0d3906f61d3871b065105ee9d985a081770c44adc40b7875617b413e82530e3e0da441d8841268622ec9d488df0c72182c14e8ba10cce130c18b906f2c621a22051c34308460fac1f88c8d016e027c0f580a3107a16bc2c6817b017631fc61886e518f502ee1f880a3107a16bc211876d0f521b040bd85b3068632341f595bf0b1a027c11881eb01760d541f98415037a311461b8c35188230f4362827f022e04b20dec1bd0eba145c65585b5076220ac64545b5822616d499445178eba169441d85b50dca32c20deccbf0dca337a0bdc343084632341f583f10212028c41e858d07e6027c24789570b5e08c40f580b7017605ec373841502b6044c2f881bd0dd21d7440687f5112e145c09883a71b451b9e41e858d0b5e0fac3738d170dca349a373c0ff084620f42d7876d0f521b04adf858d07d61b9c3758d151a2215bc23891f28dcf1d7441e858d0b5e0d541d3874d0b4a104c41d86e71a52348c39e827f022a4d12373c5a50fa6241442188090e36108c3b687a9107a16342d787430dca15bc49d81810f02349404a867b0e4e0b84309896c82f70d0c2118c8d07d6028c3b695bf107a16342d7809f03d602dc05d83f30dce05ec6248c51082620143e695b6900b0ea41d28c4f0cae311a34ed5af02fa202442d417b814620f42c685af013e07ac05d8343084632341f9841502b61a7404a817b100a1d444058b75037a045c63947f388e23ed234ec3430846323405b80a3107a16bc3b687a90d8203fc3a1809f089256fc34e83f104620faca7f80df020a41f4b338031073e20ac14946e798ba312c08b86e68dd7344c6d2815b02261baa3e6c7cd10751d363728d0a8d8b0d0c2118c8d07e20fac61b80a3107a16bc04f8231074a20ac61945b38e7a1cfc66d437b8e7e0e0444d851a8147028c9d384a481470d0c04f83eb07e202dc1bd80a3089216cc06f869d88461d0c07f85dd0d8a55ca051c2df01461b7a2d9c09f01a6108c1a183eb07e202dc1bd8c8d084611243a180ff20fa0fc44e785b30d3a0b823a4c80902f916ce4e783eb0b661b5c17045b388461d0c07f96930f521dac2db85b3146a129a373cc4b0dce3182375c75d101d1b9e3ae85f182b6203a2eed3ff0189028e04780a3133116deb338e7d264516d6209883e8b631fd409845a5874e56da252c3eb07e20decadf876b0be10dee1a18423191a32e209ac15b197504b696595b6813f02dc1a184230e8603fc2278387077a04b404782df013e028c36f86c70d7a04d41bd85a5107904d609682df016e027c051813486f7266458b813780524b3c071413586861b7c35e86c7011e108c22783bd191a04d42528999162e00a404080e2826b0d0c211844f078232342a1412d88460d0c2278387016e0394070812d2d260c14782412d8d8e2aa205bc3f107b2108c1a18219089e0e24499812d016e339c5d280330b62266405180e0816f04b410c84230686113c49983bd071232341f883d907d61d0c05b81350f5616c409b8cb9133104de051869d01ca58cc1de838701fe4b3a09ac6c50d7a1db43d085b703c504b62118343191a0fc41f587a9197204d205dc137025a08642118343089e24cc1de83a1071232341f983f107b20fac1bd876d0ed616d40f381e3016e02ec2dbc16d15a60074051808101c916d61a18423025a0864227813707420f641f587a1026a2ac454e437b8f561ea42d885ad0b6a0dec62d897b1332028c34e889514190dee2c68ab1197a36646cb81fb022a17720f8c8eb295904de2118343025a086422783c1191a0fc41ec83eb1b3e31b466481370f56) (q (ReplayFast.packedGroup 6 0x2b0c574860906aa22ea4c5c4570052125463d8a78917324ec16d80b7058219ec3758741131603fc34d86990c962c045788af504fa17b45a887170c122a8445c83df07ee2eec9a18751158626bcaa98b7508e227a407c8ae896a3115c1d2871b04a646948d3847b1d89262e05b8af892770de405b82c1186a293c57c831114f21b5c14a88f7091a115c183893b053630bc1e18f889277115c8c448f7806a00849b948bb882a22ec08b884a8d87116c36192a891c75d2c1278251155d144622b91d486f3115c61a91d4816f115c61a91d50dd602dc1bc4401804200a434c8081080203ec2024379887224ea05bc2c1062e0de433d86eb016e25ec6168c510c96194428888e1914e2e4c3dd8b52914f1f043da8b568a23229c10d8510914f25743da89608a2310cc21c83ab052a115c01080290a2225745c98b77140e08b439d827d1336020403881131bfa2d42288c43307560a5422b802100521ed44b08b7b16d6282c116873d04fa1c5c2f6899f010218240388113114e37f43e440b785820de414a86eb093e1274246845b08ae008422c8029006602dc3518b8312aa186c3e08b1316962b5c113821b045a27140b489ff132602040ad80711eb102de3c982c10dd60c541bc8431186a1b5c47b864b0ca25f8428885c50f822a5c4ae8b7716ce02dc55d83f716d2262a288c37905821b5c18a8511152e2d4c2f295ac8a230b041bc86d711ee194432586eb08660c541d58c350cf600d401080290066238c5419595168e2d0cadf873d04fa1c5c2f687570ede182456688b906aa4d0c9a288e12aa614445948b690a6227d4089898891c70de416086d711ee194432580ff0e861bac2198315075610c461a845b08b2543462d87290a722b24589852d0bca14cc3ab95ad14ea25cc53d8a8b150e29fc1aa81150e32135439e88e298b700a424a8c5b017e0c1c4964c5b893a00cc11381692562100a47bc6eb08720c54218845b188a4aacadf95ad186e1d5c3b7858d04fa318c47b8c5b0f7e31cc2d3895915b6280c59b8227022e17c44e448f79716257456f8b53044e086c11689cd140e23dc4cd4c638f821f0c5c549bd98b62e2c3e18b5286f30b0461a89bd06f130b63dc8c6f14d926f61ad8431052a115c24a83f9175a1d141cb839b0e863b546448317060a2d621bcc2c1052a30d4375845706f226f46168c63175a3b4c21c8e7e98c73b5421c8e80985b0a5450949bd88ae26f45d68ed51c020a6c7494a13804200a459749bd9da637fc14d8e9086f300d4010861f04e50b0650983790581269e3a0835b17590de63a0867b08ae318a160ca13134e116c1bc82c1294e4aac32c42c186f20b0450989a70cf61bac22d89bd01fe1b5c9548c2d16e62eb422b87471dbe11c459b4c2d875e1ee45b58b7b0e2217b4a8e8608937b127c24686a718de2dfa1bcc2c114261bac34a89bd142619ec22b84590e861d8c50d8a408583284c4d382c10dd6127c246845708b2287c6168c6706f21d0ca5387630d4e3aac520437995fa19ec5828af90f6e1a543268aed15e22bd438885ed0c1222e4453934311d60de2635c3b52bbd0de6388874f06f20ed4aa8897f08e214bc5744c2d8582284c34d8af8946711c45744a13934e0b0433d86eb142631ac6168bc50dae194c3268c3714662bf42cc8af1160231b4ad687170bda1ef44f4858d0c122bb445c85a7261a2ba423881170a3528ce3758a13185a31ac5198c6f18a32e3c3da8b8a946730d44d38a130dd60b046168bc50dae3142509c9a7058219ec375845b143e28fc6208c4f0f824aac51b8a2b14661b5c328950d2b5a28bc4ea858d0b4e1c5c2f68a270c1211c408b88b9261a146a4d3c2c1186a1bac22b8029092a269c50f8a1318fa28fc62787c1146e28ac36b950d18f531f64d38a370dd630d416089a718fa1d0407f8bac98fb284c50f8457005212546208a3b0f861ee45158a43146e4b0c36b8c7b818a240a2cccafd160a166457c4c6f8f7e1ee45c9869b170d269e16086eb134e29e46378c2d188931be3758c6f15321d0c5d680ff151d31be3dc8a8f0cae2a4a4d3c2c1186a1bac22b8c6f18fa31ec3a089a698fb115c3a189a698f7115c63d8af9160a03fc36b864d175a2bd43598eee98f7115c63e87b916fe03fc34d8bad18f6299263ec457170e03fc34d8bad14da31ee1898ed498df0b0461a86eb08ae00a424a8c6f185a240c0628c6d18e62e2c3e187b916a654345c94c738dd6316c3df87b52a1a2e3a636c6eb16022bf43d887bd160a54345764c2d893e123432b86550d45240e84c8c2d23a90b0661a845723aa2664019890318d231ac1ec849d07e205b416f82db077a30d422b8eab204643d4636844318e60a0c18182c127762bfa639c45723c631ac1618c5321320184637860f23d931be24f848d092a1b5c36786490d4531b61de8457005212548a3844f064e05cc21089a3018a06b484c4c6b893e123435486532fc131a622b8999134d319e24f848d0cae1954353490388ae00d40108903146e03fc34d8695141e28bc13883ef142e0954632ce931759318e5d68a1b8b823b824d3ceab1759240e61a86eb08b628fc51b86d7120628ec3d887bd148628ac21187a90f5a54343ab876f0b1a169c4ea8a1b144e0d5408b89a7070e0e841df83b70c8625ac50b8a33295a23a40fa83051425269e9ac81eb0452) (ReplayFast.packedGroup 6 0x43411785371539064609b80b7032230c453084570e6e0cf4158883f0e951cde530848d08ae00844b8873710ce1d2a4b8ca6108ae00d41f684a52ac61d2a49dc25514191d2eba791ea8e6f0ac4afa4599883e5c12252c48d0042029c19b80ac832304dc010803303220fc41f584a5093e115c01484950b31064609b849f08ae00a424a8191089e166620f842308421b44062859884d3308c5304191886204dc1e08c61076e298455a936f16fd04de05b86eb091a115c01a802123d624ec1348191107e0d0c3a580ad29160fd41ed83ed0e6e0e2c1c3838507420ef4ac2813706060f0c5698779147e29a455d936f171504de05b845723d603fc375849f004200a424a8971026e1b7c2f492cf018a16b49f6899915a6238c3bc8a3e92e31bac22b807712af295c5158a83155602ec5a9413781fe008409b4737868603fc375849f093a12542c29359089e23dc3b9839708422b2436f85e927da5dbc39b474b9276064441f834304d203fc05b86eb093e12740108029092a0fc41f583d907e6028c47b87730dbe1d2c2c2844f0daa4fb41cb84210c9a2b2459e873701c614d4040474b80660fac0108f6c8c1300cc24e816d13922b6c5018981132d064649d8021006618242c283bf076e4e5c49d86090b0a0edc1df80b704d21d2c375819114ca255c53487b10ad629b24abc021117300cc4b84609927602dc134874b0052125430492e1018a1084227838b070e0ef407f802100524b3c0724609927602dc134874b0dd622e41f883eb07e6038430448b983220384494474b88ae47ac187833906860cbc19f892912b22494496974f2e9a0ecc13d95f5053a0fbc1eb881f12ba1d2c49a4269816e115c8f580350042195c4ab883f04d20ce4a5e88b884d324ec4ab883f00520f042c2849525c2195c3258651016e115c8f5803500424d64abe826912064c5c523495792760f042c2864b016e0d0c9ac89569277286c49d883e92af55f436f493b92ae277c3a080ff093e127405183d907e61dcc49d4a1b93be02dc4ab8339006a19440108657262d277e4ab86570e8202dc45d80ff093a123422d8457004200a4019844b0322283c4948225043208ac11889a902d225bc04080711e723d5c0bb84ef1f51255e05b845723d603fc37589df1176255c2258191143608c4494419188ae064250dc0b70dd6116c01084590066299452b87b70f7a29b453487430ec60fbc3c387910e5a043245dc48d004222ea4efc33903d602dc22b91eb0dd60fac1f883d907e61b7c4ef8231043a256448e895d126a24c449087790752056c64f49df80660fc41f983eb08860ce407f8021005223dc3a180a30d8e20fc1708105260204e24abc44b08ae0fc41fa822904d2299453487bd14ad22e6ba789288c130084019895912ba1ec44b0839b820a0efc9ac43798b5a2652160c0210066041429a810c832309a48f540b7986a182436b8191060e06441cd8c691172182436b80b7058230d43758457120629c454b8a9306a60e9438a87b10f7a2a6454184230f525a4c2d3950d0ede29fc4ef8a75022e10541bc8a79089d0de639c845b070e190c545827d15b906461cd8c69117202dc61a86eb08b6008422c803306f20f6420e83db2fc2186c58988f7032212967b6844e86f30e6c63488b90c121b5c05b8c35094a0de420f8b490b090de601980b718d2127c2468c350c1203fc36b88b90736129437582c106f2255c50d86ab07e200840148495018a4b842108c8d0209286e24f849d08b200a424a8a1b089e0e2c1c38a41060a1dcca8680c492af1b5c14a8457004200a424a88f708464d641c383bf060a4b8404f895700ee0204a4580e492af2a0c1888a56894b1bac252819111ef23dc4ab8b570f622d4a4abc7b70f7a2e4a47bcb8b171e1ecc5a74191805212541188190894b314c24e802f00525a4ca3a84a5188d0e6e63488b90c121b5c07f80b706f20b0414a8c350dd6127c24e848d0042116401483eb076e0f5c1f688f72fc202b450d844f03d629e46298b71060a50dc1cd802d14821d5c3b996930b1a255ca3a81cf046204d45a887bd14ca27242b7851496a3115c5348c2f133104d64fa89bb159a04d44c44a7988ae0c1c4818a97152624b43de82311505286e24f849d08b20e5c211841d0ee629024ccc457234a469c23d8f789173182407f8741175a22e24c5c8e3231122e6304874101fe22e449dc753159122e630480b70ca2127c24686ab07821b5c61a849d08ae00a41ec877301464d64b499475060e240c49646098cf6115c50d849f091a1824351861b117202dc1e087410d520b0414a8c35093a116c56483eb07e20f643b99359142624ecb168ad3197208ac29b8bea92770fac29c83c1093e12741ec877326b207ac118821d12ba24c448c893b124122e624f848d0c121a8c05b8c3508b222e453c898b1332290253cc67b08ae286a4c5c49f091a1aa41ec83eb0dd62a7424e87730846113c0f5822f043a2e0c55a899313fe24ee08981bc9173127c24686a9016e008401983bf076e4e5a304c2c1052a182447b88b8917702b411280a8917302dc1f782c108ae298455a824f1d223192304c3f3016d16664818a8e816f02dc57c82c1016e22e457e83b30e721bac49d8599186a19ec34d86990dae2c045788c6d0f7a1c3c4f48aed13161b0cadf95ad15ea1dbc2d3827d0bda))) (q (ReplayFast.packedGroup 6 0x101600b81710dd601dc4de82570c4604dc5e280b70cfa10141b8867f2a1a15ac5e282570cfa19fc22b8171005212542d980c512060cec2378101029212340b8849d0b12115c647895d0ae224f2237c23308de182233fc6db05c119f622d845906ea2c4a311c49d006605b41bc816884af31443df87b9172501de12b8077016e005c0b881370dd6123422b802107f20dc42a580ad0e961ee4527460d845a24e22a5c35b0e5e3134246845700420fe41b880ad0e9629b203bc01702e20084019810d09fe01da1fbc7430ec603fc5644077802e05c40108033021a1cb409b80b70dd61e441608763049a01dc5764351a83a265212bc6eb002e04dc57e825702e202dc246845700420b041fc8371015a0fda12bc171004200cc1268b4f0e861d8c12b80ff15921cb41a8446f8f7e2572228c035004230f413a43f78e96299219acb4b04af1f0c5bf424d849a2d5c3dc8b4e849b1f0c3dd8b8e83e32e1c3dd8b4a82bf2f14620865316ce1efc5b1415d96861f0c5b140778f6e2c1200bc017034a0cd200bc335026e00d40108077002e2c041fd83fd02ba09b413a865315f1057609b8017160202dc1fe8a4f07f62a8422b935d13462bc200bc4570dd602dc0f8854b026e005c3fb8af102ba287c12982510c45057632b8af8802f115c37580b703e2152c1328775026e244c2288afd178a1ec48f58b050ef21834326865315ea2bc4238846f08e61a0c33e8ae9149e03e41fb83e50dca27a45508ac3222a095c126815d02be005a306c1370dd62bf43de8aed0f622c1405b84570eea2f148f58c390cfe2bc4322860d15e919fe34182530c47293c1fb8aa08c1b04dc05b845708b218c4238865f15d257dc36441f18dd602dc13284570eea04dc22d8035004211640f88afd178a1ce43d8870f0f7a47ac5828aed0ef21834af98c390c4619141d98b1315ea2b0c13e847115d203e429789e91dc625fa306c2b715a507c60f880350042194432b95f283e304dc57c407783e201da2a5d1ad0ef246a2132c457248a1de492041f188ae1bac05b91eb0ef2479a0d5c071262501de19a80b70dd600d4010807703560fec1fe81f104ca09d4395865313ca1e42132c0b707fa0fec3758457005212540d0874b14ca292c3e187b914ae29b453092c3295e529c4ec80c50e5a294448f896f04461f4449441f183560cd405b83fd006a0fec03b86eb08ae0084136935d03e21d2c1328035004209b450b89a3145d099624680210152115c18b88e3233203544cc41f194ca292c50783af0f721c544718a6d14c20da4a538841148e4ea45d041ab80ee0cd409b80b70dd6115c6318bc5171647ac37681ab03e219fc10682c30492115c01a802107ee0f9416c95f315762b7c2fe955708161a3441d88d111aa1d4445087e304ca487481985772c4e152a132c439013640120f8c24917162f1413282670c9a2aec5b38c370e2a17b40f8860c83571bac5c587b91726115c09b8bc514d206ac14e85b306260ac48ea429d885a1b1c19541ab94d209243758b8b0f722e4c3a183af0e7204dc5e280ff18c62d4c22d80350042116451f827104da0c5c3998ac9162619143ab8adf186e0d54205827d053a207c4118751268a21944af8f53087631140d586c72a1a281a376c6eb17161ee45c980b708ae04dc5e2848d00421bb4534871d0b660c4c3a580a923aa0d0406a8a3f13321c7e22d8457049e094455d8b670e6618ba38ec0b7091a115c01086c70e9602a419886de8ad70c942b546ed8dd604dc5e280b712ba0284376467f98c62b62106c33b12b901de19a80770cfe0fdc38e89c5157602dc3fb8b670e3e115c51f82532352262c375849d08ae125429c8b530a6217242eb91ab227608342dd498b9336262c2948b3b022a25e4a60498b804200cc5e847f788b6115c4c5471d936e00d40108b670e3a2714139471d8492099407d8a3f0206266c1d58b210e3a277c5a981ff1706192c4bc8b77025e1fdca5f49df933614b44bc84eb167519fe03b8035004219fc4db8271138b195c5c149b78ca22e0a33fc07714d20cd405b867e93171c94317467f88ae262a03bc335016e115c01a80210e460fec1fe8077130209d433f8a5b131706843a5467f87f60ff401a80210e46260413a845713162aac55a8a4b0a7247ac32b874b0cfe25dc50b818f0336238c873913b234a46a48d381f3097259224c5c3fb07fa00d40108723130209d422b89a314c2195c4c58a0e9347115c12a91889303116c22b862f0caa57d203bc723016e1e4401a83fd0ec61bac22b80210f7629b45c391eb0cae52f4ba7819b00ed0cd609b80b70dd626bc4c083351392268c3e087bb139a27444d5c723295d268e19a89c91376259629c80330042064219ac981026e26bc05b86eb075e1efc3e187b9139a26ec4e894af25861cb439789a3136626ac48f8965138a17a42c685a7066a26da4e2c9bb045a24724c0c137135e1bac22d8459130228344e487b913a227143a189de941b04dc4d7898108b611643a089c513bf03fc3c349818dd612742468587139a16243df8533139125c65bf8b870f622e0a433c7b716fd203e5a589c5170e2b5c4ff899302b6044c2cb880e832314cc0834137832204dc05b845710ce22ec530898112e20dc43a54981844a25524b8ccb904562552433c191026e0fac1f883f30e6f1bac0108033020a) (q (ReplayFast.packedGroup 6 0x194419242ed802e127c24a852d06f2543429c82ed0657191c32886ce85db04dc360832908be2a1c5178b5b131a2cb41768ad0865329ec5118b1513062c2456382ed862a1cf4038811505d90c965b5845f16490bbe37587c111c211bc54180f91652195c375846f14560eac13d83150c9619445a38b43049a11c429b955113122324414892e836304c409686eb0f8206c42378a8313ea195c51583150dd611bc470845b08b2192c5a3873d049a14dc39389891626044c0388acd05db0d5464a41b1826204b41768657026204b429982ed0362194400b864b05de2c4454389f9145e2d6c2968313075609ec596811709aa11c428c8539113226349d4892e85df1c5c341845f14f6288c58a8313075609ec128882085db04b4375845b08b225ec54789ff0a6614b42068b1916661cfc1088b5f0caa1c9451b853916260eac13d831513262b5c0f983550a2e2182108c45f002d06c6098812d002e00d40108029006606c432889bf08be14cc4d941b1826204b40148495018a06c432b8533002e084414ec93d08be19444a54211802e084419d82238ca214cc52d845f14a108460108029177a038a0dfc9f908be27b20d8c227125a089c4908131025a088c11381eb1232044c32b8403124904b637587bf086200a424a89c9178a26f412b812d140608440d88adb0ede265421495bf0b4e1ea462280c5166e1b0408b8c3704fe06fc5328c5d12b20cec05080e0837f10c412b84290ede2f143df83d507c2063c0c28ab7074624344ac824f0fa231020d8c12d0dd610c43df875d037e31640d883a301f62ada0d8c6eb05de26f411183c90862095c1088bc508b606c4955842d053a29941928017060e2bfc07586990cbd0a76375825708622f1400b849f091a0b0c14e895906620c1c07586ab08025eb20d8c2ef137a088c1aa8a03081e10c45e2845b092a31144ac832914ca0c4c7a9885710b221544188863087606c413c827f0c8630da0d8c84903620bb2177c9bd0446280c207825708622f1424a86af0d821b1c61b8c4504fe25641948a6506263d4c41682ee86530cec0508074837f0d5421886eb0f7e26f412b8211025a280c2078bc5075a044c0df884904cb099436086c7186e09fc622426584f21bac5e2845b0c8630dc13f827d188a3104216832a84231bac5e2845b0e7a1cfc61b8b370d82190c2d383930f5906fe37587bf025a280c2078857263104b63758257137a10c45e2842f18e616b4a5186c7186e311413f842f0b5a1bac3df837915b60d5463986c7254203e4a518dd3166e0844096837f0dd61efc58e871904fe0d544cb83ad022a1f2453984e90ace17a2096c0fd0206265c62f8ab7022a04b2098c6eb0f821efc2188021006605c40988bc5137a095c0df8105132e041c33e83ad03f22b6c1aa840b04ca280c2178c730a4e16b4a5186c7166e30dc6e9840484cb044c5ba85b110ad06fe0b886eb0f8204c44de82570c4610c45e287bf042e280c0f78329081e04042958ab704ca2cdc1a983a32b6e2b6c39f811710764d2c3b78995268a202c43195bf0b1a06fc21d82e518890ca60f78171004200cc0868b1d0cfa15c456d840b065104c609885370a720932098c1710dd6116c010845900664efc08385330a522384237898910562ca4589864b075a07e4515873f022a2b345a3827d02620d5420592c8880b311408a8a2084cb05c40108033156e04141d195b710761d445ba8a03042f10bc10b97a0849b005c375846f161a19440f8c45f168506ae00b86550cae04de5af845f163102de4708b0516021ecc576407783e22be200bc56b00ee005c0b88137016e1bac2468457004206ac1fc80ad0a960dc43a58965149e1eec52b41ab849a1bac0d5826500ee25ec32b8c4f0c96115c010802917262ddc3dd8b530a7214b4040897926262cea126c6eb0356099412688a684cb06ac09b86eb160a2c043d9824d15d906ae03b801702e204dc05b86eb093a123422d845708b200cc20281ab160215ac3948b1302da2b0c1268aed0b0e15bc132911515f2056c32589e915ea03e4519456b80ee005c0b88511804200cc1b2c3650219101603b801702e202dc01087230ec631340f28790835701dc00b8171016e1bac24e848d08ae00840148033049a161c23786570c96144404081070a5210144cd8b3b147e06ac5bb4511802e05c424e848d0b0e01dc05b86eb08ae14dc298840516762c845a98b7708e215b4920446f97061f045a544058f8209945948471168d100e13d83152b31093603b801702e225920afc24d16f101de00b8171026e1bac03b815f15fa2c043d887bd160a2bb431192b1002e05c409b815f0dd601dc58080b708ae47ac3bc849d091a2a342c4801702e204dc03b815f16021bac57e87b1160a02dc22b8bc523d61ddc3bc87bd15da188c20189e918da1b0457a80f915d213fc238826488072b0c0b8849d091a115c0ad83cf222a216c2c4880902fa07b40c0c53512fd057e375807704ae005c0b889bd0c4610142468021015a4ac409b8bc5014e0cec05b86df0d8e1b0461b86af012a127420187570f42057c10d895b0bd1057e2d9827f08ae47ac2888439062a057c45e88c1100e21540c0877915be0f3c5034403802e05c409b84030dd62f143a180ff06ea2b22202c01702e21bac03b89bd04ae188c958840500ee005c0b881370805) (ReplayFast.packedGroup 6 0x25541aa875d082a0f3c2f888570b1a542cb4994a30d8e253c13f892c8423084411482311239084601a8021005200cc4dd82252b2904c60968afd026208441f58a65117625641f689c9093a12341188b4f0b0e15bc1b88514842304b457e86eb06f20dec54e4131825a2bf455b837b026208442d2899684232d3c0968afd016e2e3c0f5849d006608541108a0302d227242b781bd09862b6a0dec42312e904c60968afd016e2e3c211849d006620ec3a88131132e08541108a0302d227245ba897515b504c605b8b8f0262044c08a8a0301f22cda098cab703d606f205bc12d0dd61e4c05b88f712e204c43d88afd0422091c1bdc23112b1091e37587b106f2091c20e80210066113c1ed8f6c848f1bac3d88ab70eb21cec24e803315b6105c1bc824707e227240b6837b14760ef43268c4b0b0a113c5b98a9308421acc501815b21fd0dee373871b074a0e8c549827b06f6113c2108a03079e215c3e5847e86f70d4c1c283bf132e56dc41d80db06f64d121d1c3a506a6107c361858516e60efc13e89972b6e20ec3a89345079e0dee08a8a03166e16a40f142478dd61ec456d83790dce2adc20b871b06a61d6439d845914ca0dec549841f0d8616145b9838707420ef41df8247060a28ec4cb883b0d5e09f4483879f268a163408a8525166d0dee37587b114ca2b6c1bc8ab7082e1c6c3ac849d00664c6c42b88550f96242c123844f0842280c0b7824f0c9a312c5b986b322a61e7c0d790fe849f299455b8035004228ec136831112f9091e1d083bd06d2093c51d4211816e04b437581310f622bf43c9897111ee0fb41db824707ae1bac3d88adb13920de422786e7084200b45018997022607b4108437986862562123c6eb0f6207ac10e822f0452280c4cb89c9022608441eb8ada84231d641e7815b0be2216c2cd8809166e05f42b88527163904c61088b21025a2c0409883b70dd602dc3c9897101fe23dc00b845b08ae00bc014803308be2d9c39982a107da0bbc0168ce9073a1e0c1eb824685df00840198106842302dc0968b010dd61e4c4b8821106862572108c7930dd602dc4b880ff025a2c040988735054223dc1db8211089d0a8624f849d072e1074102427988425dba108c23112b904c605b8b8b0dd61e4c4b88abb07521c54098865316ce2814aef4131947e02dc55d8131147e2d9c1298b8b0e2a0ea4aef88eb26960da2098c131164202dc5c58abb0e2a0ea41a986eb0f2625c447b864516ee09f439d85350a4e1d3c4cd8b3b11d204542389343268a1e5c31d4131957604c41088a3e82631bac05b879312e2005c329813084e70e4c1c38343049b08c42274211816e2e2c38a8baf11d64d2c1d4847e816f1bac05b8211049a09cc0ffc53303fd09ce3758211049a14cc58c8017156a14b429c8b33132604dc1d386550c8e28dc5b7825780e211c447d424d97061ecc5a542118ca208445b38793002e12740108029092a117c590824d0c96195c29b852916a62ddc51f808112f22cec2dc859308e23eda108c651016e1bac3d98211168614cc0ff85390a660084019810a84231bac3d987930e7612740108029092a08441268b0d0a6e14a44c48657165216e43258a2b010204545a38071076211c413e95531c063edc464879910a1093605b853303fe14e42998aa5049a094c12b424d8a6614b45848651049a095e32b8a22849b260c01a802100520a54038827301023dec238864b162907fe01080330a72278a05bc793025a005c37580b70a662be45728651283504b600b86eb086204b43c987b5016e095c4bd85330ca206ae590813188be2d9a096c12d17261bac09889bd08622e2c1d781ab16ce2e2c00b86eb08be2c84aef88e911ea4d0c98681ff2a1a281ca1a8adf049a149c59d424d8e72045caaa820d8dd6116c13c8643186e09fc2388c450a361634ad641ff978a1abc36386c1188a30dc13f88bc835707fc3758431026204b45c98bc50c8a30dc4de8b8b075e06ac62081b1085a1b1cadf87ad2a1a1dbc2c685a7140e2b7c59d840f06aa11c408b837a83ff1bac2188131025a2e4c5e28645186e2e2c1d781ab188206c400b8c45062a0834534824d05420bbc35781fe85df20a447a881f268618dc371874e849b11f423c895d06764892106c315075e08341508ba108fa11e4124871f0dba4892106c3af103e20a43a888f50e9e116c22c86e10e1a4ae45898ade83ff1a6410686de83632f1413e827b186e1b0c62241ab8dd6194c5e24131825a26dc09680170dd62d9c09881ab08dd04c60968b67002e04c45a981ab88be14cc5904131825a2e4c3258b7716ce005c22d84590cae28fc22f8b210a6e1c9c4cd8b1303fe2b7c13e873d08160d5429b899b075a01c42948b3b022a4b2447f412d8dd6116c3e08131025a06ac0d889bb11c211bc9558651168e2d0c32b8a2b075609f41268537131201c44768103155506c60d58131025a005c29981b105de1b0c192852d085a1b1cadf950d0f5a1dbc2c685390cae06fc207837f14462c544c18b0906f22b1a1bfc45f145e2d6c4c68b2d15a20de61d5827d022a11c41aa837a85df06c4176c137002d06c6375845b08b2195439286470a7219444bd8b19146e264c5b7852d16260eac39e827d16662b5c26a811506aa102c1c0889b08e214620d5c131025a1bac00b81b105de14cc0d582ed12f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6c629980170caa0cf4098c94b08be24f2017c0f90782049c05b8131170e4d64017833d12a900be3758131024e03e405b8b8707824d643a08017061e1c1c3fa81b10a6e1c9c0f68ab508b61254246849f093a008401780332b0e04140d083f114c211444c093790cba06f49558989074e255a0f6c0210052020422c845b0e4e2c4c24683c126b2127401983ed07d605b42c384a514c20dc49bc81bd131228ac4dd807112564eb20dec5d70bb247f20d8c131024e03e41e080b7170e4d643a08017061e1c1c3fa803505da1fdc16686552ac506060f88b0c826303e41e081270ca204c40d893590b6a06040ac41b18ca203fc3a080f9016e005c24f849d064a2afc39383d70409060614a80f9024e1bac24e848d006a0084014803326b20ce41a197e104e202a4aca8931129624a41f682510d064de42c385d7239104c607c83c1024e161432880b7002e04c4270845f064a2a1c9ac85b5067228bc0be8a5a826303e41e081270b0a194405b8017026214dc1928a7b26b216d419c8a2314a205f61d280ba826303e41e081270b0a02dc32b8131133e25cc4b59359074a02ec19c896e82630e9c07c83c1024e161432880b70cae192c0be813116d62a1c9ac80bb0672296a0beca4326b205661a1892482630e9c03888ed022309ec13e8a8a81f304b40888aa101f22be4328864b03362bc457a897f074e195c50f827d079503e6096811115421c6c1a980b7160a1bac22c8bc515fa1ef41d48aed0262056457480f90a4a14bc4f4839512fe1eb4a51847f0d8e30dc41d81f518890566375812d016e2c140888aa10e362f1457e83a90f7a2bb4098899515861d740be818118da085c3638159188a104c191895e830305f40968afd0dd60444550871b178a0ea43de8aed002e27a429a8ae508be2bc43228c3708e22394413874e82fb1bac096812715fa1ef45768131278a2b9427f85e8828306dc86d413589d222444214131825a1bac57e87bd15da0444550871b016e2c142c685a70b5a2ba44f4813112fe04b457e8353075204d45618141113623cca564141825a2bf408b87390dd62f1405b8b050a3611c457a8ee30d82083209ac117025a2bf439c86eb178a02dc582845b08b21dbc58994352b7e1abc3608c45186e106413f884b0702231444d88bd116a2bc43988ae4826304b405b8b050dd62bf43de8aed0b4e2ba42d689e9022e16340888aa1075214d44d68ae4822302dc0968b050e861bac22d845906b604c457e870f0f7a2bb409a89af02822b2458987571586060457481110b1a16b44f4817d079e045c0f6885712fe225c29a88b515c90446096845908b602dc582814116262b0c1aa812702622bf438786eb0f7a2bb409a874306b62b243ab86230e722f1400b81b113d231b4217821703c21abc36386c103c625fc0578c45186e04441da841304fe21442f482f1120a159c18787810cf603aa0d8c45908b602dc0968b0502822c4c093813115fa1c3c37587bd15da04d44d7849d091a06a40be81ed12fe14d42c485e88303116422d80b7025a2c140a08b1302622bf438786eb0f7a2bb409a89af01f214bc4f4817d03da25fa0a0c12d002e1cd43998894826b04b40818ae5025a2bf43758bc506b602dc5828743002e116c22c845f15e21ccc3298ac9162631045618baf11e24ea409a80fb12fd04d63758bc50ca631040d8812d15fa0ecc39c845700e23b8c14f89e9049231b436b95f6826304b40988af9002e19440818894826304b457c812d135e049c00b849d091a008401486510336195c578897f143e020422f807115ca14cc57685870ade07ec7b54127816e04b424e848d026204d4582814115da2be43258af5033625fc09389af046e161c2b780f915d2195c5098a1f00e21fca093c12d026a04c457c865115e2005c09381030301049e0968131026a2be40cd81eb024d066e3288af1002e14dc0c0412795422be4093897e8303117c57241278ca22bc432b8a1f00e2049a0a0c12d026a060409a812d026214cc30682ee826b04c409a8229006614cc0108a6e826b112c098813501fe05041f8819b042105060108e48826b04c40de8021006604d40a083f107d60d920dec49d091a067c2c34141832e02dc098844b0ca25f8445d81bd0e82127c24e8035004200cc20387290cae192c5648a1304e21dcc6118141020e295c4d48a0f14ba25bc294856f00e21fcc52941bd917600cc1eb8451184629b41a881bc826b112c098813511760846530849f091a1aa4611837108a104d61f883eb0e6d04c637581350422087409887bd016e0854469421d868608c454e4211826a1bac0968bc504221b6c6364211825a04c437587bd15da084405b812d04422c1209ac6eb02621ef405b812d026a2c14576821d044317944ca421d8dd604c43de812d026a2bb410e821b1271087609681350dd604c43de8aed042307ac0be8181844e24e20bec12d13d22b0c3ae86eb0f7a2bb44d783cf02b6215c42d880902fa15c45728181082a0d5405b812d160a1bac5e282652a1504d637581310f7a07ac05b849d006a00840148033042205c410a88f7153a56542118219191a27d40b48989037a2b341aa875d082a2dd409a88570b1a542cb4994a30d8e2d1c13f8a82842b1bac3de821102e207ac24e8033043a08c411781691242258448c8215037a24d210ac1130846) (ReplayFast.packedGroup 6 0x2554017872b06a10f062708955053a15021d9c45f13190e96395872f155d0e8e4d082c0874311c47d9439b86b61cbc38543818e825cfa10bc2170dd50de6208840b15c10cfe22d84570d2a18ba10bc21706f224e419f8946866b0cd457c4379805e1c8c1bc894686f7085c49c4379842e24e401787bb12aa0d461fb8960867f1f0c4ac432f95d2164c5824229865e290a10bc217005e08a41f78021006628c210bc02f042e24f43968229123a0cfc2468021014e127422c849500660fbc1ee83f302da24d44948351189a1b9c1bc844f08425dbc490852502b60b045df90fc86f30fcc1f7838b077a2eb4afa8c2286a30cfc1c1838d089d0cfe187802f002e1c1c19f872d189a25841a8802f067e1bac010822900661edc4ac853727390d461a8894686cb219c5a543538e4631321a8c229005e0fbc160433f842e24f214fc72d189908a61fa802e842f0cfc0178229042e2554357802f0ec61d0c22d845901fe1b04385894f0e561c8c397894b12b2329c498422992c225542708351128e005c19f802f08b6115c14e895907660ce439586950c5e1914124894f045209f447488f126864ea414f847900e218ec48c86b3077e08bc2c2892c8673138419c429d853a005a1a8c0170dd61edc4ac829d12a90cfe270892512aa194c19cc131002d0cbe197859713a90cbe2c6859305e2289a193c56910f10c8e23c84771f390c8622d845906b65e2213ac45b006a008422c82752c52552a188d1d905d24272143c45b050d0bc622c81250a490bb61da83ad15f90a9e212877285431d7495c429388ae46748cd8477233104b6096802d160102de01680b7172509962ca8b3e83e315540f842578e4a2602129c74312d9093e2598b40848f1ecc3ce42298e262eba110c04b2c75087617f82a6842f108c98242158bc637ea016c775005908461ad96f0841b05cca294205872e59c20ffc2bf2d4507d62aa95ec83e31c044ce41ed856e2c7a0bed6ff1719049e25e975081f307ac30c40bb88aa5a52017c95d005b03e4375802f005a2a7405d834303d902ee0be80f9024e1bac017802d153a23dc2da9359076e0e841c384232f4a07c451d8a65152602ec55b41f18f7a255a0f6c035004200a401989590f7a56520bec0f90dd600bc01688f7153a049c010803306720fc41f5839a82b3093c549409f81d6038a016c02f005a2dfc07c80b7005e00b45c3845b0e1e027c0ac8a3707661d3c474875102fa38fc547417d92aa0cdc53080bb26362ad41eb8ad682b303e409380b7170e04b4387809f061e05640148495067a0c9c41f92e1057a2c5a0acc45b077e31844c994bb04f609f454792ab16dd027e07c80b7170e108c093844f077e0edc4c98ab503ea52b2016c02f01f2049c05b801701fe00b41de833f0b6a1934193844f171e2dec54c8421083a0a8439c870f04fe282c5708653064a1cd455f83a91dc607c2016c02f01f2049c0be802d013e28ec0ac870f26b20e841df83b712d607fc50b409f8c8a108c3a180ff002e00d4014809f077e14bc2c2935905260c3c1a1839f023625643878535022207b4986888c83db4e2423c89411242239449e409f8c8a08144cb83b100e20de43228b7304fa4d640f683b715262adc38d80bb1d8a2994124809f0d3220fc1704205804200a404084950e1e0ecc10282e304f608349ac83b704221d3c475934b042a028c07280e32916303c06242158b4a24c2108c3b712ee02ec4b7809f12310836187834329762462102c70f040a0c3c1978973151609f4a5d420587661c3c9ac83b703da29c40ff897283db4d641c384232f4900b60be802f01f2049c05b8b8f14861c3c1d9802d157e07b454c8585077e267c0ffc74f03eb23ac9a585a483db02dc0be802f148600b455f8b8f07661c3c07c8127002e09ec0f683bf03ea113c19c80bb14d907d61d98739084210745058ae10a5e2cfc5d781172aaa23d20f6ca4304f60084014899f010252ec187831112c229b407286991a8d00b605b802f171e1c3c07f80f9024e127c24e83b707ae1ccc2c2877305422a64564844f04f60e74187802d2976267a0bec0ff005e03e409380b7002e05f45c7832516d6290c38781bd0b0a2a6413d81ed157e1cd429a82a1133e113c18794ba83db094c0f681f18a6a267a0f6cc6b00e24e1a0decb6b171e290c1df83b7133e2afc635807104a623c432f93a90d865f3c54c417d805e03e4093817d037a008401480f9024e00bc0be83bf0102005c0f680a301ca5f846a341ed82fa0edc4ac892512965cec49841bd888e03e20bec58526b20ce41a18959124a252c494892d0e1e0944807402f81f2049c05b8017078200bc299817d0ca20c949ac8343026106c64718a2f142e0954507417d805e14cc07c80b7002e05f40ff8325164a2afc32a86470a5a14e45218b7b167e267c1d2825682fb00bc29980f907821d04093801726b20c3c38387f5036206f4252883f01420fb431f84510fee05f20dec12701f200bc1e093590e82005c18787070fea06c40f68533037a07c41908131005e03e439281ff130107c63a0830f0e0e1fd41a482cd0fee04c20dec12701f20f049ac802f0a66005c24e848d0052125431f80dd066e0314a8685ad150a17a4323858907da05f60de845f02f907b60108029177905f65438a2f14b605f455741bd944629ec528817d1549)) (q (ReplayFast.packedGroup 6 0xadc31741bd81461bac0ad8c33026200bc118815f00f21bac61980b72dfe1cac22d8457006a00841f983ef175a29120afc383071a0a720adc079014602dc39586eb005e123401a8695067e194c0ad815f037a55ec0ef833b2ac5077e017802100523284600943c837b0ff40aec3fb2be9056e1f983ef2be905661748133807e4f0a08cc2c925b103f61c5824480f3028c07e807902b5045e23c84771f1901e608c85350a4e03f418980a30dd630cc03c864d261604ca03cc021091a00bc08b822702ba028c07e86eb186601e416083f9015a00a424a865f0d86557cb7080de822f028c07e86eb186603fc08c815d0e5a11642bd80790a6a149c189802f093a116c01a8021092a17a42e181170cbe1d14361870b0ed2056419d86db0dba09c4321829f07320e4c648860703be09cc065975901f244f20acc02f0042039407180eb0d362524402810302b206c43888d3d05261d3c5ac88eb26960da450b83171541045e61980ff005e19341a0813301c611f423c80eb1dea2eb207ec07902ba028c017849f092a03f411882170cc6045c46f86d081fb01e408c80a3005e06f407e822b005e0084375813106860394a3480e2837b0c4c0ae80a3183a1bac09881bd132e095432f8a3b0d8601c41d88a9304f623b41f78ab6837b1bac09881bd0f6e262463588e9268609e41de864d03da2d1c5d48a8284f331ac47893a9076a197c51586c300e22a0c13d89f311da295c1f58aaa837b00bc37581310686267c63588f31472095452181bd00e204bc14381eb0f9d0956017834301fe0ef432681ed2afa2eb436f41ed805e0084019858507de0894082413186ca2e1a03cc313014600bc09887470e8a0e2c1cb86590cbe01e415e81ed049a20aa0f6c02f0e8a197c03c874700de04cc3754131814607b4098815b82be1baa098c1ed02ba0464396845b08b2056c3858769014600bc24e848d0042125401982550a5603f403c822b077e16e40b68663190a0d0c2c2813100e909560ae802107de22e20f6c06f062604640ae80a3005e127401484950af6149c29a88ef26460af40f6864d0dd604cc118824d04f217a2099c25506422e3c4cb8b3716e60bb408a84710bda04cc3f89343261a18d43ca851a86431c441d787b90e9e2cfc190899e84ab2bf4574897f022a0ed450c8c6a83db00a447780a3005e127c24a81170da207b461986ea83db08c431f415b862604640ae877509c2028c017849f091a008424a803306b60e441c680ff0e0e198c08b80790da2056c2e2857b020a05c411380391e1a07b42bc8607114a3c4c3f186a7278e0284719415b8e0e0c3c1c783910146127422c849502b609540174313823205740518b6306261baa190c8f3022a28e4099431396d600bc24e8029092a1ee43db8af116862d7c10b857b046217a41a188ef0f9e5dba132c31316ae09945054313862627d42c989f08627165c2cd8b28850f2d5c4cf8321141509ce8e184772371056e2df92fa8233028c05b86eb02b604dc07f80a3064a0464017845b0f721edc44a8181068609cc10b86df0c86197c15f8bad072e09320aec0a3016d056e05180b7026e028c1928119005e1234010815b112a0d0c37587b7030208c41fa83f3015a1b5c650415b8f721baa08bc663050e1962051c15d02b6028c08b8663005e04b41898423067a093219aca912cc10576051811702b90c861da94b6862704b41de8662853f0a7c23c84771f850a7e7dc847d24cd09d673e8662822f056c0518743093e12343b18269022e09d41d1950e84eb056c0518136822f045c21880a3066a1baa08bc7430ec609a40518313022e2ad2134c45b08b20e6a08bc15b0146045c14f8136822f0ea438a8707061e0e341c1876302b6028c3a1849f091a1bac08b844f07e622ec353827504d1056e051874302b61d8c1908313156a0ea45584117871a1d8c19a87ab2586169c2c689e915d2045c3a789ad11d223cc572930d1472146c29a8479026625fa189c0a316fd095605c836682bb2a74375415b805a2e0c051c743005e03fc0ae842306863234375802d01460ddc4cd8b8b04aa2aec1db83d706424d6456f875703d608c410c822516a6281c4e6811302b60f3c2f8885b0b921d2212ac02f0686108c646802d01fe0ddc4cd871506a5028e0ae802d005e0d0c2118c8d0146127c24683130d5629a44cd8b8b16ce31ac22f88eb16424d2c1bd8abb04aa555a1bdc02f014600b45348343091a008408180ad06e2308a189c02f02ba0d0c2118c8d014603fc626829f0e1a1cbc08c831308be0ecc1d28353a95a0ed45024313954a0dec588415d81fe00bc0ae812d294e313414f837725861c3439781bf023222541d7840f06a62a945888a7b078226cc0f7831314a20cec34d86df0d5e1b0458a827f13710c4e1898a8125490f061fe837b927629421a9c3af0e1a117c42283a482bb03fc0ae8377025905760ae80ff15e2117c1a98ae482bb03fc37589bd189a0a7c395815d08be2c343e18b1c86ef1cac6264353853e04b21a8c0ff06a604b214ec707061e113a10bc02f091a00841a1823101ca0fd4098c3f3015904660988b1c805f255410b829d023224f44aa80ff005e1cb4626837b06ee1baa19ccf6708ee3da214ec533053904c622f8b628233138400b8217067214e408c81308673085c1e0852d067204661bd86eb0232) (q (ReplayFast.packedGroup 6 0x4c82191d6e7119a2202190c8d905c63c1218bc03928262aa2189c55f2e5a2e7a185d18322fd0bc62af942285df0114b8d42ed85b654ea042c6d905aa0af404295e70692050cb7b42d7856e59ac070957485830a4c800429d857a4bcc0414293968a08a4145429188ee451a110c14d044108a6256937083c7005cab484d128824e6c0478df703c60e741144165802e4e6c25982a902ca546a145c24d1ec50a1e9fe915e84f34ff48c24273849a3d8c9fe91508453005c33884b305521b5c268808f1bee08a4251863d1baa09c67318c8884d71d14b6740a995de006426880cb0db60d2c054849129ed09a6169948a84cb0b5ca46425785ae082a111c22322a50956a0985dc84a34f2416b8e06849b11ec8a442458ba64782115c7790ba62a542694229802e19c42688091095e306c5c04225802e013c5aa84ad011e0bf426884a7095a013ca0588db0eda4fb2111d7592291087e06e8b9c842f187c5e042138306248a107c0cd017907ee1ab83590f8d07e644990b883df06dc264817727a507b6348950883bf30ec0fb81f303de30fa0dfc1a3291a156408dc0ef0096503c0b4943303ce046c1ef8104837b1ed43dc8c2a83630c8c912847d1f3506ae1fc9512833701842628801000a4f520c8d4730239060625795ce82bb224c8c4415ba8da049a09bc0e12fda0392096c01705160a4401b4115875a145c994411181122c1ca75410382e64e4c78040fb81f605cc4b140fb930a436a05bc7d92931028e06792188143199c41c868680f305e447e4077807a4f4a010c7470a75005e0108016806b1924365403380c25e7a016c06114590086010802c805f5d648fb40298b823a62010c0b700f200a429c8033014200840c88078805300cc03c87230e8203ec564876900520284b768035005e0084051815f020601dc115821904ca14a4083410382be5bb4050803500f200bc32b86510c96040c10c82650a5206fc19285970301040e08182370a620992081c1eb005e084c178810313122ca45668b4714562d5c03883b10e7e045447f8355082e09f496441038b9a08a419787bb133e2cfc5bd80710741028e03c802f093a125448085bf0a52086403b8651014500a603c80210052040c04086570caa04440ef8078822301e401080290206020432b802f006a1c8c3a080fb15921da43ab81eb01421bac03b8219101d040e0a9803481f700d403c802f0e0e0cd40668153061e03fc1c7838d093e008401484950102193c365830b106a2a3a05bc079005a1c8c01a802f093e1254626838d071e03fc3838335260a0c3c0668a130c9e0c0c36740a180f200b43918035005e00840148225043e089c37580a10caa19440408077066a3132050c6eb006a00bc113820f043e089403c802d0e4612740108029092a02840408335189a16fc0af82650a52028e0c0815d1129028637580790e46127424a865700ee31341c6949d0b7614a409b402d825a127401a802f044a0864118822b00f21d040148495005a02dc5a98a07084632e41ad82ef0a5216dc59d85bb0b2a057a01ac079005e00b40ad811107ea04441fe80790e46127c24680a3006a1d8c1a886a7042e15fc3c84035814601e405086eb004200a407d8657010201e437580a301f6195c325803481f707b403c4035814600d408883fd004209c403c872301421d04017845b08b2197407f870b0ed203ec44a819b06f2088c296857d0bd216341bf8b1114460ca4128831706620a4a07dc0790e821c8c22d845901fe1c2c051803502220ff401082710dd600bc24e84950a66040c2bf85290b7206c40af826501f6027c14f947d03421b6c0f0974104e65d6424491b281f700d40108271005e12349c086dd04e6038c149879501722d6458283171485028e08880790e820fec051826b1759028603c8537014203ec0d586a10d3604da0d5c02f016e04b419b896681f703ec05080790222127c24683f50379057ea90847708fa3eda07dc0790a6e1bac088812d0e4614e41358c4d0336194403b40a180f214dc08881fb014203ec10b81f881f701e429b802d0e82116c22c815f01f61c2c12b87230355085e03c8741025a0d441348257026d02863a0802f08b611640508ca1061e0cdc383812d0e461c2a0fdc0790a6e00b4088802f0e061bd40fc8c4d025a06ac4b380fb066e095a0fcc0790a7214dc08880b701f6028c0cdc0b70dd60c940c087bb07ea2252088c1110335028e3fb8257059a028a0f6c07703bf14cc09b419b8a2201e2088c079005e00b4088815b816e04b44b383431705044603c815b005e269c04f819b061e1d041ad845b08b21ca438587630dd600bc010803307de0fe41b88965020e01dc29486570c960cc40ef8aed15d2287c4bf89af022a044403881fb2669077e010848d015a07b43dd8a6d13a2077c4cf41ed804212340568a57131226ec0efc1f926f1066e03c85370a7201e43a0835b08b61164394870b0ec61bac1f780770ca2066c0c0815d8f760c920adc15d02b605344fe88be82b7056c03c874106b6127c2468bad037b1aac32886a882b701e43a0835b175a056a0aec021091a02b41fc815b87d604b2098c18f2769028e075802f091a3284071957b05b20adc0ae407980f2028c017845b08ae00a424a86eb016e1cac0ad8c33026208c40af81bd067a237c1de824d072e10845d680c501c6) (ReplayFast.packedGroup 6 0xc82244d3fd208d0de62f0855314be12bc19b81f1895e0de40f8447f814e116622c847706fa50a408880612f3e47a2237c7410cae193c4da8e7c88b311dc22c445baeb6426222cd42908f63e24a3b909888af033c84241e3818e078a228c1a72ddd10a64ed9222884b03549564419aeb203aa1fbc1a325690f264fe83c901d50de63c484fc83e307c49db43258bb247ba053c11106f2029c19283f7082a11ec79a80611c360fc47f543618bfa0d821d0c477208238dc9d5978b014100b61d0802c88234dec4c884cd0d9e4fb432086470f4a055c2a085a70a890fc60a680ef031628a2192c379014e3f6c2088379014e0c940679020864b10441fb83f106f2029c088832508310a762688063019e00e42af81d91552298c14e4325807212e42ea84d3111220dc0678dcd1c4e0c9220cc11107ee0fc4208841906f2029c01c82790baa12e4269888512361154212964d205d10967fd8fe90cce0b1c9a48ffc88330de40538419084711dc7ef441986f2029c20889fd20450c9603196412646062ca2b8324882f11ec797441186f2029c208441588ee408a209c47b1e6d104623d8f34881f11dc82343f786f2029c814432580c60c921f8c379014e40b214ecb3d05fe03ce96781571cfa14840798128814f0f6c11483f102220a741ed80a7082211dc20783f723a9103e088840f014d104603081110baa010c25c80392c1a134cbcf88830fca510c96381a905c611dc20891e9031e52e45cf8eaf23da0f44012803101e639f449f92ce88230444207c0611c3643d2202c5212ccd029e053840487ef03541fb440588ee1014205c4772131101606791d4814f11dc05384052132175425c84d311060c3c01c80c70816152435796970dbe2542205d1ed1d5e4e6ca61818901de052c5044405a3d250c484c40a7880a11dc16385d50972134c4458817111220dc87a8175014e122c84c807b8086031c0318afb154e0b8c0d4831b00f6080a053c0432132031c0d080a6880f39f4a104405a10a27f48c4440388aa12e42ea84d3110a15244458817110621ec3ff81752d0206bc0b196550da510068d589fd21210ff683589fd21cd0fc61f8822907b50fde169818f1af10fc623b91ea87cb11dc930429d87b604441f2920907da463c01c84ad15d617f41f891db01aa0a721f8c061011e0b1cbcf8ebf1d86481c05094c524150f961ed83ed095a2baca97909f0086031c03183e487db11dc8f343e595ee01f432486530a56307c2388c0a87b711dc23d944b1f110f5617e826a87970b4c05443c9aeb23f521e0d2992eb2434a1dfc3e5068d0ee600e945e876f599c13a43b5a7ce404a1d9c4cd06820e721d7c63d1cdd0de623b83788753175421c957f1112222c41b8817040e06a455482e3185e574a1d2c5f70cb10de61bc890f27fa408a1d1ca2d0743189ca17850f09c204acbc8439d899a53dc96a8336873711ec79c437986f211ec9fd8f38870711ec79f4379a7225dc218bc063264623bc15680392c360c5a160c5d923c10a4e046946485232cacbb442758ce21334b47945b0d9e1e843d2863d14821c2c3a9827485171e3c351411182224522126c4cf00c600e414a82bf055a0c6ca0982e3026e02fa088c2912f060444126829105160b0401c80490db60af4b7f8b5527fa1ab436d82bd019e01249b88503029a4c8c245802500ca019c514810b02e2026c3ec87e520ee4b1c17186d11c860a1e5e8834684e7111c12a8994849b0a44bc1827305220a2c44982c1229a44dc1989152848b174cafc4111850e044483c82c1049a3d9414893fd22be0a4c0708101227200f41658893048a3032088c28705260a44126837902210dfe0a6935314510dee16d8c110d550de607081011ec50cd60d482e3265d044614889db02210cbeada858082230cbc16082870526038408882910972093419a837780924db42819781029a1f54aba848b09224d4c03280670ca6192408594f7136a0ee219acf611ee600f45f8432f850e0a4c07081110522093401c93fb26da5e047b78e8b091612443ea957500ca194c73e864913690c5ea0c8316848b09148ae4287849a3d8c03195c5052209340888f63007209e6031804909a202449b8814d0a065e04477932309220ab432986490caa53dc4da8541073e5e8c0904111a28a0b04197827922a60a44126811111260a1c33d829301c20cd4ae682b70c4a500c29b966c850f4f1c19887d90be6420213cc291049a09e41438f6484f30b04197829301c20a4412682791ec61a449fe9083087a0a54aba427984f23dc200bc0170dd10da600b869286cf005c2ab411f802e047a091c01702450d9600b93ae8243005c0904281802e0a02154c01705510d6e00b93cc86b3005c2d54357802e37da1a9c0170f350d4600b962a8687005c4fd4341802e1d9219fc01729350cf600b93ee8677005c9684337802e129a01bc017006d0cbe19791448663199c044803d059652644f587d90fb659bcb4b432f849a0a4416082730662018cae288930d22454c19a803d065e453219ac8930d2245041919142865f199c04484b917e20cbcaa043319eca3dc4088c4b908aa0444bc18f60865f27ac42e87d882231a4401e93c717e21f843ec89c7283e04442fe910b1ed509ce13982908203189415b92c52b9a264408093f2865314dc32f4325852a0ab415f831b1e92)))) (q (q (ReplayFast.packedGroup 6 0x13f2129c5bb0a861d4c12944fd8156408c274d3fd20591296252804c89cf4b8c01b433580c21f9443880b3066a510a252c0ab09721294811867b1b9a130e2e984d3110a214c1b0860a894b02ac818443d891e156c8b78aea809b013423d843d1f3211969fd8fa0887b11ec7c7804d08f6129426184b909a6174c2e080ab015e037c7eb86d712a60ecc7bc979d08790ece36b86710956187472f846508d21cb400f83af07663f22261c8850fb64f1c7ba44a588f601340558f3927f63d0a026c4b9009a05c423d84a509863e7c26ac49f1eed130e026847b094a05c425c82c901361f6c442970f09a5129e9bd8c86894b065c053404daee219ec05580af08f61294088804d094e3e7c7bb817905960b8410f44a789720b247688f8e894b02ac05780df097212942538f9f1eee0b2ca4c97810fc247842fe8b34894f12e416484a3293200f43ec8bf10fca1714a2181a91671128e7bf978109463e12252cf3f1e663cdc16397811e8e128e2fe8852893f00f424ec24523c1103e438806108aa16442ca81b91362103c23a449581563cd2244c78f0d3d11663d286d0887b11dc23d84b9110a134c2e98fb0884715242e38b0f2ab9107e8018f88883318f433b85fa882b19dc277428d851a42da133c0d325d24d1c13388da88271754088440f8cd222b2205ce0f1f9a4e947a8440381a64bba1f6c5cd24190f6e8018f8e8787296408840ab8156116405583c1869e52321bcc7e5288606a474b434f9c5e0fe474d42d985a631c203dd6ef078605c4161807a815702ac04a804d032a0f6c0698d790096051425c9353020a0facb0b823b03521714a939442815711dc04a804d07b602ac77581950bd6426475782d929650c369dd82d9857e2dc2154d1d501d6425a136c4cd055109462ae83368157025402682d90156094472e84b3242502ae16c847b012a01340ca826d01560b3e8018f9284db0b6404a804d032a512c1288e5d028a034c6bc84b3058611dc50a808324420b3c85d4251a8960b6423d826d04a10b661868095009a0b6423d96de861b0b6433d847b012a01340ca804b0972512c724830d08ee3ebc91190bd01a635e4030934705860a544818832861b032407592f51f5e3bbc2458b7128820afc156938285b3025402680d708f6512c04a804d032a012c16c8477061a102c0648a15014a0b0c1918fb0861b06548ea808b0cce12e422a89a50fce1f9448d888309a60c9cb448f890586034c6bc42d988f6512c04a804d032a11dc7d4921d142a034c6bc9347216e0b0c167c29508790a369de925481af035cbaf426d812a013402581952769093e267976c81e7133c1bc404d814e5e0c053824f009a1052054c2db2bc50136026826d15465dca026c3ed022202a414682b71546018470d85d5009a12e401c84d32f3e220c3f292c728860b8c0d4847721ea3abc8f4855f031e05ac0b483d1004a00c449f80f2851b02bc1e040a9807202a4186426d81aa235c248848b055e0b3c02686db05b20d3ca7b92c5004e0194146826c81532a8c054840a861b2a8c08883ed080611dcbb985d50972134c8ea88851572175425c8455061a05d42a682930aee1a0484c807b9116205c444883709a201ea186d09900de134425180c706190fb655183ec88072a8c23b954d23d50b6615b82cf0db603541a442a98aba19e419b40a9859e02a2127c0a702220aa412782d908063f6c814902f2c1a5ddc81044039fb640a420785d52a9e220c3f294430352022c44280bb0a8e018470d92e51fd50bbe2af92e485b30444551840b011601841f685d51c360b64aa78885110602ec3f28547288606a423b948521e90b6620583ed05de0adc0308e1b05de0b6487f42ef88ee11ec7d742d983120b6417743e5a8660e7a1e0c0e32ced0c360c782d909cd093e15480a7049e100c05382a9049e40b405382a9049e044430f83e508460c3415b902f08260b4436e83c088275834810430d8c3e0374207960d08260b4436e82b128f20d24028841f2f820c321f2c47720810f06ad882a51d6d093e551847b07da044412783e504a211dc85d960d2cea4882128c4771f59093e08892ef04a20354127847712064264b0692c70fca220c44091e0849f187c9e485d50972115423b90bd12064b1c3f3824f03124462128d2ef04a2038a154c0a7092a0aa41e0978309390f06053849505520f04201c10f20590f2683484891e890f060538495082a0aa608882a907822a8c33d847b07921064b3e8f8887930f24252867b01d6488c7d78403018e0b6488c818f09cd0f2692e96bb1fa10f06551847b07820f24b3e8fac878311dc1e042a995460aa433d849f0832479a24fc47724b10aa623d8aa305524bbc0638f8e85530aa492b449d8cf6103c20c9022892b11ec05384952cd63cd224ac111092a2f1c256847b093a127cbac84a5819e3e5224fc4b90cf603ac2678455093e593425194311f11128e01c8f591cc2535a24fc4cf00723ebc77794d6893b11ec5e384ad092a1274bac80cf1f99127633d84cf007203ac24e449588ee125224ecfa91dca535a24ac47b099e2a8c01c83c11dda535c7d643c1a5de031c7c4424f95724f240b882930a9a19942bb8775049d0aa605783c101d50a2e26884af0ce21b5c15494f7051511fe048835713f90a2ea82828a814f11fc0538477091b276c8114321899e) (q (ReplayFast.packedGroup 6 0x61e055867b030e418c1d08fe2830f02ac7ed84b9058e11540458061030e199c96987e70fca246c4418689064e553a0c3c0ab205d057602484a909a2024423384690a0e184427a40fb8592536cac891c7151243b2026c0fb02ba01340c3829d214e3a9c14582a8853b02ac25c9099053a0444bb882c1278e1f6c4428317864a134a160c03905163a4c8d682c1062e1002160c5cf2ab62fc444280050ffe50049ef83fc853b179cbb88153183a3aac186418781f64754026815d01f65dc425c818723ce12e40558a15022205e48c483a923dd061e85b9089278e1f6c44295bd217d03ee4ed815d009a03ec0c3849304f311ec2324187809a057407d85c1030e4ff414e827921a50a7625c80fb053a0b149e387db110a0b04768811085834ff4baa90d32b7a436214ed3fd0b8209e48494187809a057407d84b9030e0a74160847b278e1f6c44285c109a6174c7eb84ab0c3a0ecc00d8468858312e419781110baa05e4160432f8b820cbc2e99095239e474c75280912b4e2f2c36286710dae2924255855d003e14041d7839c865f098425c84d32bf222140bb87db01320b0c10591cb14b243ba14ec04d02ba03ec0c384b90b8e152414e811108f605e416082c529ba13845248f9285830984afc41878b8211ec7e58e0f1ea219c436b8a490956187472f809109a2061a14ec29d065e4f1a14ec5c709720984aae95f9110a05dc3ed80990586082cba190ee84c300ec115d3fb1f0103ee05584b904c208ac1a0835702220de48cf90ad246e00f41608049053a03ecafc4379897208ac1ab811102f2127c7538279210d0d5ebaa90ad0a2a421a1a0c22b1d4e09e4856908729320cbe3ed95fc845708ac08882e7097211ec0bc84d4845708ac173c47b1f3d08ae173949905961f6c4428f8704564782173c4b91eee00ec029850302924c3c8f090e5054705dc122426189720b2413082a3007a2fc4173811100723b442ec827921a90b9ebaa909f2eaa0b2425c84c321490a8e16484b90546044401c8ed104f2423a151c2c909725d5484784c321290986130847b007a3e3c6038f9684c311ec7ba415d814e0134055815d1fbe38a4715830d0735061e1a0846926f6007c1d7415d814e02ac23d84952eaa3f6a03ac0ab2025013603a804d11260cbc0ae85c104c2061c76a921f24420d5c24d91e102220a8cb5992ff1cf9061e1308893015e02ac0c3811101c247ac25782e7007a0b149ea833524be0d6c88d42e7a35646bc1ab85e10bb2250a130c061030e5e7c08841878b82224c0a985e7183a47ac33886d70745057603a804d112647540c3832f009a01d44499517015e02ac25c815d02220384130803d064a2fc2130d1ab0aa617848d785d908722f545fb83f314a90576197804d00ea05749e383790fb1061e197804d00ea224ca8b80af0b1a0b9c7538ed5233252643ec87e528865c1c0d495fb022215640c394d32a66559c0a985e704c22702173c06101161abc25c84552f3e04442f3815d278e00f43f087d917e220dc3f2887103f602cca2182e505ce06a42ca84750e7a103c14c831f0862067c4e0432f809a0cbc03a43a3895e179c3c7819f27421a8a197c0ab1126408a03ac07500990cae79d832e80eb276cbb8404d8656129402691e727fa01d491c919f059600f4a4c87d909723a9c1db923723c230342e285d90746054c08843b7a3c217346064075a7fa01d490443358bb2303203ad18f278e1f643f284b900c202cc1718ec1288606a401e804901562fc42e283b7099a5ab45aa83a3066a050c0a980750f4a4fd21d1c7e5288606a4b5684cd00c202cc171804916aa0cd41d187a50f4213c421e937b22de245429743b7a40e02ac9fe93ab231e00f41f68c0c87472644870851a86570cac252804d074613f48cc921f099a00f476a8ea700c212e42aa92210ce21b5c1e187d90fca21c4059944305c606a4367863108ea143c1db43c39cb652041e191028aab12e428a44fda7fa12e427e91a123c2174ca67855488231b4436787a10c7a10422aac03d07e2396c88644fd897213f428ad4990fb62214ade91e089fb02bc05584b923c2174c3bc84d3110a220c55c87e526e20ddcb139443091e038487281a926710e8e19584a5009a47541d18493a7fa477a1d1c5c7015e02ac1d1803d059630321d1c50306ee03848f095c10ef243940bb84228657013425283a3065646242a591ee865714542e0804927fa02bc05584b906560b8c96387e70fb64f1c75091cb16aa4dc4bc083770926184427e80e0865702bc055832b01c20dda195d3fd065648542a5c2c5007a14ee2e98c0c8657170402493fd1d42472c5aa85e50655145625c82c91da204440a984c30a2a171460e8049232e4f1c3ec87e5288606a49088ecf099a2d5419a87a50f4210f425389150c2214be31e85fb1cfa009c526451b8092264423385450c8e5ea2195d3712f021114245832a8a2b2fc401e91968747129402683a32aba22143ed93c723110e8e2c680610a2a04440bc83a28a2b146c9fe80612aba221444187db0fca4f1c9cf851521dd146e2e3806109720b245f884d3098600f444187e5273e43c428ac5032b8114460559020894b02ac252902889fb1334024806102a617945b684a7091e1e8460485b90352072c0e881ff0a1e55b4a2187550fd2151443984632c6e11d2252c04d094a) (ReplayFast.packedGroup 6 0xabc16696f8865718945d140ab815600cc193c145056e0ee4192c371032e53d2055c03301560b5a096c66b025a190a190c1530bce0b3c0cf8443046d0c5e3ed88852ea24782148c6250521083e080814d041e0382173c46d0a1a13e49db84ab0c560dea167c2b7008e054c4e794f100ce11241b687d285830adc36b97b90c26187cbdf804705b62e141768b2b16fa4a9c1b9878501021c2c298853709bd02a630f80a8855314241b384f685470b6cb89429d8f461b52146c1532c7109862e396cc84a35b0410b424d8bca1e849bf420f8a065a920fec19702110616bc1803282d706141e9816a83f719d41284161a78e4752053c161288500ce23d8032809b0c3c3be844c8067013401980a70156400c79a403388ee00ca0f8c44b046500ce23d81f1009a07ec8c481fd0066083c0f58039231e066c1268df51eaa5e04b4786210c2251f4385424d83360af40a683b91452062c871420f806607ac01c84571bea3d2cbab84cf26da5e04b478f8309221884308870b0db60bf41074033849a00cc8c8402d82f200b2126c4571ee907f64498f74805b01840f5858d005907ee02681f1022211ecb6a41f188f607f402681f1007a12e40fd82c305960934088857505963e3c9fe9208849b1be480182cf1bf24da20fdc1fd009a07ec0f884b904c23b4412693fd1f1d09367c7803d01321f643f2944303524b1c17186f9051a0a7436d94f904990a76905803d01321f844e3978d24110a3601e80990fb21f94b83920684c307ec02681f104c201340889003007a14ec7cb426187b60442115d3270d9d07f623d804d03f601840f8803d0972479c0fe8f892bb204440bc93d527a643d40d481b505de47a20fed1eb097252643ed8885083e0c5c08841fb88f607ec0f8822b009a07f4130803d097205e406782451f2d09e626782ab05760952130d775009908ae02681f103f608ac0fe424d899a01245aa84108457427c01e84b902f2091485241fd82224fec80186f91e9a113411581fc83f31b6c0fc422b8df21134801822b049a37e49d2424d9faa52643ed88852aba3f42115c3311f2507f67e5840b29321f6c4428fc92a9d07ee026847b08b507c60fd804d03fa0b2c1618039022202ac115847b049a07c43a584af09110936a3d88931f2507c623d80ab0e961b747c482bd2dfe09348f481f12c31093603082c3007a12e40da93d302e213b2115c0390456276c3a5828b213108ae4ed822b0dba4264bac8e572c3108ae93097592175083e3d086d083fb276c0fd811103fa00f404c87d90fca510c9ea833503522a7c88d41fd83f60444026803d01321f6c44284b908f65d447c480cf217d07ee02681fd03f504fe36d830f0efa0af402496ff027d07f6187877d0bce442c27d86210c22008479d819f25d507ee23d841e83f30bf413593a481f71e4ca2d40758a4214f2026c47700ea013428840bb8b1657f2026c0bb00ea013407d81f903f611ec7d141fba34648ec01e84b903f604440bc849c83f748ec8d1803d0972140cae091e10546443a0fcc075009a10a407dc07503f203ec23d8f7681f701d407d81f9017609e419882e683f301d48c380bb01f601d49fe91df0662476a07dc9db0177475403ac26100ea02ec9e387db110a08acaa787d90fca269407d804d051a07e42e081fb23d6426404880f323d107ee2e085c5278e1f6c442955b0222054c60e820f213107e603a80bb01f608ac130828d278e1f6c442954f0b8a0b1425c87d90fca26943f088dd106e271c044804d0156115433d866729d6507cb4485470bfa07ec0fe81f924be42fc03184cf14be093499141f98b8a054c85f8c1d277a3b9c0fc820f819a4d1c14a82bf055a4b7c4e9820e83f702ec03a82c5278e1f844e3822b283e1814300968908aa1f6404494eb0eb612e446e86672cae03ec130828d0ace1f6c442954f007a17342c7854f08e607ec3bf428da78e1f6c442954f058a12e43ec87e5134a0a340888ed123cd0a3614e828d1102497c9de90be853b171c2e6925a841f0b8c107426181f65dc2115c0fb009a47b207dc075017603ec115889304564f1c16287e1138e11ecbb3947b1f2508ae9e382c509721f643f289a504564ff413092091da204449fe8049272a428a130c2c52f1e4f1a115c22b08f63e3c9e387db110a22049fd8fd6845711ec1988f8e83fb1b7c3e087b3063e41fc35a40fb80ea02ec02693c70fc2271c162847b007a03ec44981fd28f63f520fece171c2a12a425c8bf10b8a13ec88585fd0c42184419540fba41612e49e387db110a56f490b40bba31201d402691950176276c25c80fb022211ec0fe93fd2392464c76841fd84c215d47bf418782f257e207dc0fb2eaa11ec11540fb88f608ac9fe9093239226943f288831102474a05dc9db0cce11ec16484b90176061c0888ed11efe018c0fe91c726e25e042819323029a03ec24786550a8215143ed85a9064107f6164978b2a89061e05d975508f60b2425c84a2817702ec164908f0646425205dc6670592022425c8061134a0ba449387e70fda55c457387db123602ec41b84d301365a243af831d2b1a1ecc38b81fc80eb061c4ed8075030f02ac811407580ea11ec05380ab2eaa3cd203ac075009a02ac0c3829d20c24ff41c1429d809a02ac27480ab082e02ac14e89a50fca11ec44188811e8d0a76055847b0791))) (q (ReplayFast.packedGroup 6 0x469492092190a964922139c2c51819095e16291d684a712ec25f90c484171e3c60141c9839610120e0c2db2be10616031804506ad055e022809109a2018c54d94f7068607245b84029838239f200dc0290036095c01991e5006600a400d93e72cb500a600d97170051021636c82bd010a4c8c0a6806504ea5bdc19680fb86de0f1a014c3b7030a055c00d86710db20b54105830f0efa00cc01480fb099a53dc208842905fa5e6cad5945b0c820f441398279068d03ee019801b0ce21b64b0c82d50416094c3ef88a10fb221ec208841f0852006c019836723fe05e436c82fd05aa0c3c3be826b069613042a48b5d0b961dd407d962125c900a6019801b0ce21b64b0c82d50416055c0c282530fb21f94016802884a7094c8d3913f29b246f2129c03d229652048fe402d8abe508ca21402980c2131400d86710db2586416a820b006600a420b8253007a00b48b08079249900b603084c5067100a600d86710db2586416a820b057a00a40199161249600b49264029803619c436c9619006647f401487e70fb653648a54029803619c436c82d528864b1c0d482e3068e00a49724253a34e11e47be418580360b54105803323ca006caec811682af006c33886d905aa082c187877d0066094c0ab8185099a53dc208842905fa5e6ca2d86410f4a09e4a988254830b006c33886d92c320b54105803306f610a417e84d128b61e4c20f9613030a458488991a7249a172c1d484c1035e57220c2c793006600fc1d087d910f611e4b098f5d1ed206147e0437b803600cc208415784a6006c33886d92c320b54187877d015e1314030837b073a00f41d087d90fca21c4a2192c705c60e0c0d4826b099a1b3ca2d86310c8218f43d087a508ea143c0ab80dd06921924352878b2e11055e15e8157068e111ca7894ed073d0e0ea21814100660e0c8b9437b806645c48de83b32251094e00d86710db2586416a820b061e1df401995d90816103c20b839b04a61f641bd803b1cb6101a1cdc033003619c436c961905aa082caec830f0efa102c20b8061075e0ea43ec87e528860e6c030803307a64e7c0af4429a16a11e47a7441f8066105e92584791f7d1046067909c881f42d423c96c4867311e40af80790671102e26894f72749094e43887e500361b6433884cd29ee0c3c3be84c500c2510c96381a905c61b3ca2d86310c8218f43d284750a1e179409c8252880f444c1e9c47920063d721d1c1490619006e487801a86cf00cc8a543578686101a00dc01b076d0d060a680ef008a0d6c98781830a0a13cca3e814b038a1c2c3d594f10c7a39f464484972acd00d636b8671066e0d9c3b3876d006a1a8a12cc26d14824e020f1c043033a023c031834303c5085616f89ca83df010c9be4141836a0502014c497107a1b4200dc03304b207bc00d85e702a6307436b86711d720e8a011c3372662192415683408037006c12c81ef0066224c8f2401b84b207bc00d8033007e025416b8029227e0a2c84693d527be43aa00dc01b042a09640f780330ce21b5c011914b278e1f7c40a87d90fca0b141ab8263895e1e3c0c082630d450d5e2c68033070641d4b2e90ce80475e14145401b806647fc12c81ef095e025433884cd067e11fc19d80230036038403e878f064b154c2f09425028614ac2dd88b70b71085612c81ef00660854449921a842b00cc12c81ef00de0854192973522b50c9633884af09360cfc91886d7051642ac03092d90586272a186c2db064a00c473a4259a7f6085e019811723c907be01981ef23b100a633d8df1005107be0f78259004e00cc10b918c84b30c340f7c3d304b24f1c3ec87e5007a092420780450dae19c4019909d1d7a3ae403092c728860b8c0d48357004a019413a91ff03de43e40cb95c286af3ae475e909d008a4c8c156840b23fe07bc87c933906ae125c2fb8340881f09649e387d90fca01140a6809501c201f403283d30dae00cc84e8ebd1d72452c963802d05c609d48ff440bad1e1794266814d055a0d0431e864f0a8a150c28285210e1639f42ae83a583a2239a12cc25900c60c3601995c52319096616293c70fc2207411ec0450122018c1a186d70ce21344a7b830d029a4c8c20088ef055a08f4367945b018a193c21795eb0bd2150a11ec06311de5904022809106861b5c33884d129ee02e4a0c82592cce08f40904259807a0924022809100c61b5c33884d129ee590499188ef052a4aec12c85fd06c60e94367945b018a17dc21784e6874b018c477804501220d0c05c941901da599cab080370a520e92200c0450122018c1a1965907fb018c991961b1cf90fb603182b7008e087496743db9cfa4b3a1e1c03323b10d6e1ad85e5038e0f0a1e9c03323f90f2621c85d7040d0f0e26686d7091e302447385bb122a1e8428e8e7d1482197433182b38c820aca1dbc033204d03ee26881a9017203ec2d04165818e05921d9c03d27a90ebe7be90eb237e00ec0f743a9807a396c87c43a19cb6520486d439d806644fc0cd90ea873753f4889438380c200cc9f08f0122550dee7ae94c91f4d0de621c85d71b6d0dce16d83711ced0db6162918c86cf15942fc84dd006d0d96077979486af024c07780368683594c367418589825d92019c18500650cc616d9380806711ec23b80331f110cbe1b285dc840b0524b1c40ab899a0812019c0ab0066) (q (ReplayFast.packedGroup 6 0x404c0dc85cd05821aec39e879509763ac4afc8c0d02e20b0c0a2843f03d6377c6148c77046204546df42c18066466a054c0df182630a43d687af2d2656b4a8684092e922fbc5fc8be517722f240548355075610ec17581b91d1e4bf20b0c4bb0b9a006c0b082c1060342c45fa8fe68583006c81780410b9a09cc15ac0332459058601991b882a3054400d81db2ab2134c44287db231209c40b0902284e3384c138428b858622ccb1f427184e212bc3c7819f05aa588449b4271a00609c47c6828b04e2263a145d1e504e3112cb23827084ef00cc7c54271a046006c0ed81512ab2134c44187e523120b5401e95f902e210fc84c815103d647b48f48f891d523ab43ca89f7159630a46df8ddf03720bac116811518ed09be01991fa847b1ee46b0422f847a08bc3e187bb1bc908be11e8dbf0f6e36ea0edc61f074507069ba8483048905462e985cd24a903d61e191d68047008c8fd40a997922fe418a8be4804700cc902401b8ce21b5c0548151025219ec00d840509a253dc0119717043a184caa6861f05b60ea411780f5038104a6268830108b103d60ed80690a46513c07a8129028603920e0c61f073e09dc0e0422f80460cc4247861f0c2619ec00d84050dae0b6c05484d1075205440e5c51d06a1054633d801b080a008c30f815101525c5c36b867109a2166430994f7043a0b6c176839d07520fbc227839f13a652d407a81390735054619a80a90cf6006c20286d70ce21344a7b80232e2e55340e58151080e516c18083ec83970cd405480232e2e553416d81cb080e2654b9b41cb8046187c309867b0036101436b82db015213441d4833504e219c4a7b828b2e2e0874aa6945b0602072c0f180e50bd2304a0e5c61f0272072c15a827713a601a428f83b6839704e416d81c116fa2cac64e89d3073502a618180a90046006c160867b080a1b5c33884cd29ee1664309861f06620b6c176839d0752123c1f7844f04de52d413b852301ea072c2dd822f02510e0eb07841e86a3133c1e9401d803a0e0a195c2b706550cc630f8330849b15741264291856e0a42173ce3d05cd05461a8815084a712e4129442b89fe12da108c4cd042110a61c08c868843022c426441f834a13b220bc67b1841103e1d68516874f0e9c47d440b81161c22181c0a90582008c36b861f066a19c416d8785271a4bdc181433580461b5c17642c18152008cb0a83ef1c2102a6054810f00450a8e129926509924302054c0230cf6006c20282c10151047e08f81e881531b5c01182db0c26187c33d801b080a4e341d4968f0dae008c16d861f003619c4151954d0816037c054840f066a2654b9b84118bd2078c609440fa4d6492423e8fbc81531b5c01182ed0c3e0b6c9c682710c9e02a2138c6d70ce209c2054c0a90045102eb8b8022880f5274217842d155110162e08ef287a7073c99943c7808e2e8c5958b2f01c10ede07a8128876704448b5439b8a3e04a21c1c4db0243048429243038b320c0a09bc421026d078e0f1838307365cf48b943af875e42e48b281ad222d0ebe0a0907b035e41c21d4c67129ee1a943c58ab2873b0ef40e041e383c65e1c8bc439b8ba217248b843838bb2460c2e6917a86b7377c6ee87b51b6d0cd65fc8c250f7230a2192cc9b266d06f6aed81bd17fa2fea185c50502110c0e64d83030da109d6217842b0da108f66ef8ddb0f7236da0f1d60b061506160e887a50b790596217949c8047008c13a41578c2a5f5203cd38f2d5d008e01180790036563a03cc01b27f6478a01ac05900f1008e13a801b231619ec2e0802302ae530c17f81e3018e1344a20804302ca12cc03180910ce21b5ca7b9421030a513c01a415780460d6c33d85c102ae4f1c16287e1103a0a2c11e41578046055c08883250cf61704145833482af008c33886d702ad0dee449904a86df033c8eb43358036033c81a83350fc2207412b823c866b489ca6c9034864b006c9fe91e284b3204c40887ff0fca538a0e4c4bf036a173c2cf4085801a4f4a011c2750036426c33d85c100460214259808f0dae19c426694f7066e156c16f8258810b008c021937d0046072408886d700360cb42f4960b03c234ac0d681b52241008e00d918b0036426c00d81c902221b5c338808504ae0d6c19a84af0f1e1a8c1b784cd0aa60cec1928022866b006c12b835b007a04441bd833524e50dee8fd854b23ad021600d81c902221b5c338961906b602140bc91f2810b1b5c338961906f619ec2e086d7057a5bfc042437b807a12fc088960b2bf10dbe01e8c0d06cf17642e7927886b7006c8124341897e489c40691048673224c8f9425784ae4092196c043026107266f59735039209d600d91f08393006c8c5801b27fa400c812832d007e19ec2e086d70672430c77e922724e60b149e387e10fb2303441b87e50b8a17349368197039209d4171950113ce0c7219cc6d70cf6170419c90a91ca6432c9e385d30fb62214269825306b617948398177032e339219cc03f097e0ce416291e10682174c882835782ee57e219cc4bf0dae19ec2e095090fb21f941ab854b1e120ce48938177118649e42f28197039209d41719501016606a402b89c11ae64c8a19ccf0906710d5ea8487e1103a054c8f085d3068244142a6817729ba138402281970697041c560829507710d0676b83398cf617041a0432da166) (ReplayFast.packedGroup 6 0x3c640fa82c304c70604a44826283eb12bc3c781810326272c35281f50e624eda0efd65d26c2547a0bfc5d12cba15440d795c7102105ee0d981db02ce08c402f890f0ba205fc3ca81df061e1df4b0c86750ce605fcbac8299098e19942298273223a02240bd429983023bd44a6417b8aa206bc0bd41dfac3a17f416a8273213a077c0b8971484e70b5471a838283bf54b443784e1030243e20bfc2d500363c741c141678366076c02f85e90532006c17581670f2a17440bf843923b1059e2e8801b250a48d42a4890f20b605e413994d90eea1f7c40a965d079223e489781a90256062c07792e503be059c1ec962085d7174490d925108721e540bf429980be17a40ed85d10366006c16a82990f2a4a1492882eb121e416a175c5490f2a174401f817919ca0bac86680cf1f8a520c9ba87df0f6a20540c58207035e44ba175d52d031644ba14cc17f1bbe10c453b95ad180a5c441a34273807e54e2118c1b323c9076e02f81b32295073619b850b276d06ce48781b30b9a017c0e6811100660984aad888511121f6c435887f03b61f143ba902503e712bc01f9509298e0b0c0b886a52c42567a0edc0330976173400d905117ea076a0e6c05f003617a4088955b03e622143ca87db23da40bca6c920a8367017c01c81cd036608c414c82df04e6211c10a80c72cc50b7e0199034853306cc13281cd04fd07ce2e681f284ff00cc81242318366073402f8039046240cc76a821484e7211c0d382df1902038a118c1cd036609948114215811e12bc10a878f034e0b7c24c81f506a61a920d9c1cd0b9a017c00d85e9036609fc088823104e509fe2e68111053208c63ca81f39bbe05fc3d687af2d261e9c53b8435085e36a43ab8c0503e634aa0d9c5cd046206cc13f41f3835e07cc4af803318ea215c2988537112e373c4728dc284ff09fc139c90f207508c62e6803904e61e546ef87430f5a1ebc3d3842f1a5608c41d742998b9a08b414bc0cb182509fe019847d04fe4f9c828427f921e3d12139c90f208d073625d85cd039a09fc14c803309a622143ed8ed704e6542213fc27f039a0a5c15ac03324310a5e02f801b052e5d6416a8edf07050a5e77782d5070509fe0e684af012a12ec2e6805f003609fc3ca826109a622143ed9509058622cc61480e105170b5401f84d32bf222140b8886b052d09fe2e6801b051600fc14c90b11db609fa14cc03f0976173426995f9110a05c43ed886b2a120b0c14bd61d2b3a2f4a145d169217a3bbcbcf800104ff3034139c2c3070507362e6805f003617a40e681b38f2a377c0bf87ad0f5e1e9c53b95ad072a0e4c204842f1b521c0437f8ddd1b2234ac1aa81110a4a190c21b81b3035e373c6eb95af0e7e09fcb1e42318dfe1bd407796c6839b12ec2e6805f00360734118803f097617348a995f902f2482a118d1692446496406781791f5e00ecafc41cd80be006c11881cc84e303846094231807e12ec2e6801b08ee0444afc817924e1073625d9169217a4964aae81b502f2275a02fc05f23fe017c05ec03323e9017eb9a80bd039a09cc02f40bd8462073402f8271017a47c40e193a3092e2a6cb2d40bda3fa1e5400d85c921f247c40bb828b017a596a145ccf11bbe089c61442739c1a409a138d1e5039b098402f801b039a02f4b2341cd84c208c43ca805f08fa073413b42618066478a05ec0cd017907360668c28817b1eb4ad681cd017908c60a881ba845b00cc82841db8f1e0bb48ca405f80be47fc487805f213a017c116823104c2076c81381b985d2131c3ca8eb1058a4f1c9ec81330fc21f6414c8297106e23743f2831d0d761ae4a1f84330e7a17bc31c81b92709076e0ed918c84c3017c8f2423184e2017c8ec422d80be06ee00d920282c300cc93b405f921e017a0a8c01b015300cc8fc405f80be40ac13881db0152017c00d920f23ba428425e801b05d2464416293c717ea1f8441b831d0f821e3c1838d9480bf02a40ed82710036173425d8161045a06ec02f815082ff377cb498db680bf173425d8bf50ace07ac174803309a6222444188dd0fca1aec88492d3278217bc02f86391182201c0bf819f060e32d20ddc01b04e2076c0548161095e06ec7ee879509761734269888310f653547f685e71bbe29dcaea41bb845a006c13881db015205843ca85cd212e00f425781ba845b006c13881db01520584116823100664062118d0850976173426988830fca222446e88850fb60ba44f09109058619944e5422d82c21e542e684af23324054843803f03770a2c6064161897617348ca83010b9a0ad48178115807a09ca054c1db04e2006c0548115097a46440b090af1fca43442e98bf482c34774815854b240d045691e91cd20ce4a542a590d68153173425d82710152045484b815197ea3f6a08ac0a902a2010413881db02c21e5425d85cd022a0ba4139803309a622144448883157221ac41b88dd0fca21ec35d9109287e4b4c39e85ef090e06ec0dc805f0b3a18e446388c9113640a401988e50a32098423086ef0eea17f442886a50586563208ac0a902a2010413881db02c21e542e6801b204212ec0f595f9181a05c4161843f1bbe30a410d823101be08b46968dbf00de31dc0dd81b9075a4cf2054c1db210a09c40ed815102c21e5425d85cd03d6006c05482c109a6222444188dd0fca50fc969800100be))))) (q (q (q (ReplayFast.packedGroup 6 0x489a0e8d1d9025f04bc01180292eaa224c0e881ff1fb2407425f8417098507fe163802303a200a4baa812f053200cc26181e9897e3f820e8c02911265d5409780230592074401991b3211612fc26141d1807a301c0198338825f08c4014815308ba07ac037848110ee1fec037812f05c2315a099cb350fc100a609991d5005204cc23b91d68267008c014813304c227f40e88477213507460e882c32ac907460699347052a1d3402b8153097e06740e884d31112220c41b87e5063e02c421881a9032a08ca0e8c0330ba647ca099c02902660dec193813303a20ad401441d1805204cc16f89fd0052008c0998033215200cc01f81d1181a0b2c8cd41d1806617142e9922723360b2c303819f049504ce0998035005106ae25e8bf4826700a4130813304fe00a2099c023005200fc5f982c92a121f7443687e1138e00cc09989fd0356430c8628e511ca62ffc845832103a20b3a0d5c153059200a4a8487d90fca00cc0118133007e12fc60685c5183a06ac02389cf056e015c05881a923e6067c190824b0bfa59e20d5c2c90052008ca8487dd10da1f844e38033026647cc5ff918a833300cc8254133807e301a014d1d923ca27f40a9802901a6010c01192f5032a123c05281330e9a00940328107020a0fac1ef83572c2e503c2f2853303d210bc6f341338086034c0ca80a502a60fe49a9810481d30a549ec40a7aa121f7443687e1103a0114a2284e106950216303824a805300a48f289fd213900a690080290bca16340a981eb00de02142b39665035608c462b8d750bb604ba042d0270052008c8fe82c9032e29642f28779010a444c91f854d02ee328c67783f3014d02161648a59007e542453387e10fb220dc3f280e903520214a21911c81d3065c2f585e502a65ab411b84310892110c18f907d1579036e0a981ff268d00a60748199250603a40cc924b20aa00fc9318f0b1e1e054c0f5806f00520b24aa08133172e1f843ec82e5025e20dc3f287f12886103c06d83b1063d06660228153033100a6074802320aa492c9319281007e550403087d90fca4e7c014912881d34804109856702a6008c0f5806f0ef25c2c0b8830b172e309c09787910fe21d8c3b48751185203a45f7423d984e086ea3e879084270c9c01185670052065c2f58153061601140f5806f047a084c11883510f221bec3ab87630ed2086c08280ed07720ab41c882e107fd086e0f583f907de315c6c08d571ac204bc3dd87f11aea1d4410d83cf1a050d46118877905c235fa11ecc43025e1fc43a88567047a08c43bc8ca319de0fcc1f3879119a2331c3ab92b8847b4164896928906a2470210cc23d1b01084eb8690588053065c2f5815306160114a3e95c101de5c943c881c5299a1eac1098de70e8214cca788029046d084e10c83d704250e5e17493c725be1f6414a87e50102015c969405d9df601721c8c44908860e7a042c1770c520014042405d80ba49c21c7d1bd02ee43aa1c5d4c7278e469a053c4c500c205140cb82370352029c00293d285ab115416a430b86ea0c2a1c1d23306f700cc91543798066475a001c1790b9e12ec76895f908461a0400143578292065c11d424b849654221a9c1930ab20d4a0c8c5cf03210d560198fe083573a6c27f81aa86a70cd454f4351836e4f1c3ec87e52886499a19ad4332bae58e2036c391071e01b41a141918322553a198c03323e50c0eb81979e85d71514175854282ff114c0bf933a8603114c0bf811c85db1f9c05a42eb89ae048216ac17f134905b626c84db02d9002626480088177481401ac03323ed002601d80348007000c00480ba853300cc1bd428b832e28f213ec5c723e509d62a481790b965372139c6cf04ea4cb2132c2e11af9098e018801c84630b1c164901a842b14a432c400b9112002c44140a1858e181c05041df8bfa0b1ca23400b801620dc46e85f483b70b240d9405d8592199c17484cb17361a749698909134a50fcac686b704fa554c02e841b270906ce1708bda82ff1fbc205417b807e0b24b3f954082cf1d143a0865882c346e48288bf5245904de9fd80fd921e03f48ff801b01fa05fc90781370f1e058409388850fb621ac0f9902a82c303f48f4413780be05842f4817f0bb2006c07e816702f609c40ef81271826221407287db031603bca2b814b036640e482f8379089e18fc09b41b3a9b2481a0bdc5d920ce076c94a416780be05fc00d80fd02f647a40d9902a82c3059c13280fd02c247fa0adc03f02b5058600d80fd02ce017c08882d5042a058425e85d9051640aa10acee90705059e487816683eb04448b9416781fa47fc07e902b01fa017c0f185e902ce05fc00d920f03be00fc0ad8179240d077e821925503b705e40c58ce482ff017c07e914e82cf006c02f80fd02ce47fc0bd817f0366417c7fb88251fca033c23e8f40836700fc0ad8179226505fe8219255222e05e4412815b217200ec0678faa82f7497423b927682cf078c805918122e645ec8b290db007e12f41ab40fd80be059c0bd80fd0f1e447c10a874103b503f6118817b02ce06cc02f817f0f1e0604ac5853301fa0b0c0ed90272c06098a0edc38b072e1d0c2278de681fb562c0c085332c061e3c257801b116607d407e8de682ff06cc0ed816702f608c40ef9027098e1e548ec817f21f1077e00d905b003648d40ef912f1e3a) (q (ReplayFast.packedGroup 6 0x1e41748033028e38148c54147a6761f9444184bd0066412cade905280f300cc84d9647000600cc812803b0466187425e84ab061e133c234801900f20444072857525c2051c8d94079895600cc8c58e0505c601e2119d64704c108c6012805727d22e7a113c79517d1089600d91f882370a0c2ee40a580960624ac180a5091e046a109c0cb255907fe3a286f30dfa1d04317865a83a300cc8c541c7812203ca0e0c141229d06ee3aa8544833f12a4154416baf1605aa001c261000606564ed833082d73e9453e414580aa18b423441078abe071c0b5400386f209dc1308003006a041c01997812896414c2fe96d8820f12f401d8575006a0444bc18667006600ec02981490a065e0498785fd28d60b2c8dd81bb21d100d69fd8034800702a41308145000607040e88107022200cc3be819505fa1b6c13582251fe2414c3bc975d114622844e388872ea21214bc58684832b00cc17e84d10db609ac112904d03b256ac062801904262d5428084f10da24c2436741078efa041c088803305fa1b6c13582251fe205d40ca410780660bf436d826b044a041c0cad0530ef2108a083c2fd0db609ac268817100a6140c07794cd16aa041c0ff813d04e5000e1308145038204440e880030222104c01d8179032a00cc0cf94830fbe228440a87d9257e05e417e84d10efa1b6c13591f5224e597c2708213255e59640d4827929c2080c10380e7025610c40298286842709ac012801927ae2d5423586d10f4245ba0cfc19f03b249e20ffc2fd09a2031400c8467091e4b920fcd16f2f010746019801b23ed070605481ab8efa07e20a2c261028a02a4bc181870076006c0198a250a7647ea0c3d44b04fd05161308187289600cc0d58144837705dc0ca41b9859a5a620d5c03306aa00ec0d5817102ee284483941ab8066432c0cac5d30ef207020c3d44b032a06ac088818700664fec93d41878baa12fc0c3801b0066413a0d5c03302890656a258123032a044425f803320a200ec0bc824524fd065609184bf289603740888413032a061e01d8186833f0bbc93c4195adfa00cc7f886db2f021884829867b0ace1de411e4153aea2414a0a2d0c90036431a092c5492e55023626381af0b96023422984e109ca138cbc8850f28aa1a5c336866f115222bc3788ab90ffe205c42b8b5d02c60a8410340db80825022069c33525c9017e019922680bb0174861402980be4ff401486df00be00a40a983772f02194c32883b9088a089c51440a7856a486a02fc05f06f2029a042c2cb0109029e8ec805f814e2c8c02f40a7814e033613091e4814f029c02f819d04fe029c02f819d204d029e02f80d3019a029a069c05f01a600cc06d95e92316094c0198bf523f617348fa40db83fe017c06980332316017c069803f0066006cb1280990fba21b43f089c723ee2ffc02f40d3833e0db48c680d3003657a4901920503724272069d2010c0e179c12540a78bce054c01480ff033e4b7411d8443268e036c092882a80bf029cb55805f01a6048e019909a81a7017c05380290086034c0ca80a50586051403e8057006612fc07f8083052a193432988330246084a097c0332481029e50a80a704c2017a02ed26f2a821f643f287e111ba20dc77b805d24dd029e097805f0066412c02f8033025e0c9c053801b0376430a053c32700be00cc0978197028a4eac93780a7236504be02f81ab04fd02d609780b4835705140e8825103a2006c02f80330462432c86481ab211508c602f803304de152c8c541ff8dbe00a20e8c32700be07440198197028a431c8459625014d0746193803f0066065c0a29625181a174c93e80a7237506ee0a28045006649c41cb91b2825f0ba4817405f80be5aac0978deb00bd04be01480ff00be1b7c06993470c9a194c091c74d00ca034c9a382bf055a054cb6d93530086023c97a8195020a4efc083848b092202941f5961709e6223c2fd81230e160a749fa405fa3ca2854813805f025e187c15b82db078d04be1b6909d025e017a0dcc1b923fd04be00d95090fb21f940e8920280bf0c9c8fe920524021de402f968d1ce5017e11882c5238100a601493fd025e0de401481bb0046017c097921b244a00a49de801b246a0c448558061098a100c81b80b30fce1f6ca8494c7058607fca9d878f245d06ee014802300be04bc00d81bb0066486491695e90066466c91385e50ba62204609888501a61f6c81a82572a1106ee8ec812f80524ff4014802300be57a4014801b0046017c9de812f006608cc0dd814504a108ce069830717ca426c109c2e923f106ee0978033004600a402f93bd003606ec7f0908b218643240d5c5d3035506ee09780230052017c00d8033008a051452c9025006606ec1cb91b3234a00fc25f80330ba6152cafc817721d106ee8dc854b24e104be014814504a204bc014802300be4ef400d80d3060e427490182e917c904be81380290046017c9de909d0052008c02f8a59025e1f643f281bb03a30ba496392d32362015c55e93d8825f0e2c9e3838e805304bc1c18029112600a477581d100525d5410741d180523bac01181d1025e00a4baa8033209e431c8db854b24dd0746900812f805204bc13381d083ff05dc146910683a300a4baa820f025f00a477580291126074409782c103a204bc16f80292eaa008c0e8812f059600f401990a90a76) (ReplayFast.packedGroup 6 0xe408883030179003e007805d00f600d4001803313fa02848458607058e12ec86188532195028601c8003001e00d44fe8033218901ee007807d000602844fe909680bb003c01c807d000609fc258805d02a600cc0ca807b13fa426a03dc0330016000c0ae92472166173c03d419584fe01f4007805d02a600cc001819513fa0664aad88851236509c8454199800600e413f800f032a27f48504195800651dc0c3c00b21310576005924282a709fc03e800f0006054c4fe84772151054e258800b00061144853400f80fa000c037815300ba173c0da979f2ab600cc0078001110a220c445891b103221ac3f2887b102e54041bc803503a20b1c0ae405d80ba000a0b5c02922890576303963504be0974a228487062a07241d3820882a700e405e407d80fa000c067812280fb00e4001827f01aa010c15e80bd018e0444bcf805700fd00e601c807d006a03ac13f837900660cc40a9909b000600a40888033104a5c7487b415381d6048c0018029022200cc25f88252afe2214435918b0c0e0b1ca22885309c20884893407d800659d403e412f801604ba03ec0c70066000c0678039057a04440cc807d1fc2054c44193670fca3fc4991818b0461054e00180cf00fa04440198152818f400c001407d897207a201cc16b007201f4266827f011e12c419f8677034e154c2f08a5f09dd01f61be807c8143002c8ea407d8006028403e816b001604441168033206a40f40758ca11fc20ba496280572a0e1f94441812720a5028603e800b045a00cc81a9019207a38b407580a11fc101f6001842504fd00d6130800b8016006c019803523ed01ee03d955a806b000c01a80290072002c0888187012a00cc0ca80c700fa05740cf82d72365067e001807d006a00a401c800b030e00cc0888195018e057477e93c70fb62214aad840124d9057675a815c80fb061c0018035005204440ca80c7006601f444990c2832b00d41bc413f834a067a03ec003006a00a4088807d0066002c00d889324de175409f904f245602bc08a820f236d04fe114800280fb000c01a8029015e061c04a80e1027e12fc03e8195046508de18f81f7016108ce0198003006a489c1198101233508ce0bc8035093d06560638330827f000c01a805d8052044201ac0352f06065409f8111030e002c00d8033144a017209fc003027e002a03ec8930005002e0018893006647cc00193fd006608cc001800b019e00a42098111245a49ec063807d20a1031e164805c80fb031c256806300922bac03f807d2a5e14d43298c12846700cc0058003046e033c11d84bd005204442ba803d046508ee25e8003019e00a40888ed12c0e47da11bc00b0006320c812400b8662000c9fe800a8467462c75a82e68017002c0efc11102d7000c0a3d0030051002e01991f90066051c2ea84bd001648ac863954f03224d9c442888324ea448c3ed87e5287e4b4c0d480012902521c827400b8066051c2ea800b02d642a4256803300062a8c57581df211505ae2ea954f097a4d9c256803300062a8c57585fd288e0b0c4e1818f06820b1c874400b897a00cc0a3800b215244047f0400b83d6051c07085d52a9e220c33384bd0016049401985d500060cac0b582c300ba4132005c5d52a9e22143ed84bd0066002c76894992c4a466a005c033206a38b480c82c70646002a0b5c625280657349628aeb0a56015c2458535128a53920a3c0a9028e12f42ea84d3110a246c019800301aa4ba416184ad15d617f4a0f91f682a3111cb804147828e12f4001827f1da20b0c1484147897a175426988850fb600cc0a88147203105465128ed0828f47dca4c902480f337bc014405dab221f6c44285d509a6120c2428003009256440bc96f4800709dc001827f289608ca001d647000600cc03c82c90076026411987e10fb6271c442814700ba094c26985c502a201e4254910b09f617f4308862100421a343ba816b0b0200e479d405dac8e000c03c82c9007602643f089c7046608dc02e84a9221613ec2fe95b528490176b238003028e01e4164803b01321f643f280330cf60174603927f2676432a11bd647000601e4164803b01321f844e38233046e12a427d953527f108de1989647000601e401d8033180e47ea0a3c03b0466051cb23800300f20b2404c87db110a1f844e3803302a2442c2fe86110c421a343438775090a134c0b58367076505ae25484fb0bce00842c08eb31e750546b23800300f20b2404c87db110a00cc0a89647000601e46038bf324d9054601992732aba49e20a3c2332f0608ccb23800300f20b2401d80990fc220dc019814702a20ecc0b591b92b1210e493f416b812a591c001830f00f208cc0a3815101ca00cc1d984cf01220b2401d80990fb622143f08837138e4fe40b582e325c2006411b957f090a140ca744237a4e646cc21c958882a3024494e87e1138e05449fc824d039e1794b56803b006605ac17196af003201ac11d940b046e123c1d2813884773be46038f06846f009c00c8b55094e1844571416b807600cc70291b3180e46ea0a8c0332372381417196af0032054493884a927a1054601d8033180e49fa0a3c0792c8e000c164816b046501e60198f8b006647dc03c947b046501e603c96472722098203cc233021e006c03c885f2c8e000c0199025231600cc5fa827d23e901e60a896470006))) (q (ReplayFast.packedGroup 6 0x11bc0908540881f03540fb44098ef25bb2203c1611f22054a202d00303bd08ae248848f0916178411544039772100c5fc422b80c213143f2887128864b1c0d482e30455100e3738ba488030f4c0c9841487ff00a40ef4377836a59520e0c37703810fce187802903ed06760ce81f687df1bdcb6b43ed8dee4d321f5c19703710f66229945887a7024c2ac8336879f0d7c7ab43c7835a0f0e0ba975d113e0f22081c10304790efe164800a876f05cc11643b58486040c14343b1a886083a189c03b27a905be9b1809a82d305a40b78313077d0ebe1b78a7c87570a5430743a981c64ab40a543a782ea05e41904377835a0dda142c25305d21a4414243a3a58252621cec2df27aa08ea139c2930fce51ba0a2c26b04e504de3a3814481a7062c069402b8b1a04da00ec02b0039072e2ad81ca87371584a9b42638056098a108c26b042109562678254871b132c21040ab871a02aa1cbc2c905b902deb4b80b6871f0b1c43e438b82ee02721c3c17704850dee0d48a9f02810de6b7080cc86ef06d411840038006584a1b6c00306d90c46001831086df000cad9436780063c6a1aac003251d0d460018e0a8697000c733434180063c5219fc0031e210ce6001905a866b000c82c4331800645da196c0031d710cae0018f16864f000c79e432380064022190c0031fe50c76001905c862f000c78f431580063c72181c0031d0d0bbe00185de85cf000c7e142e58006470216fc00324cd0b76001920085af000c94442d1800645d2167c00324690b06001922e856b000c76c42ad80064152154c00325050a9600192868543000c940429d8006415a14cc00325190a460018fc0851b000c9274287800648fa13fc003249509f6001924c84ef000c929427180064582137c00324a1099e001928a84c3000c942425d80064a4a12bc0032461094e001915a8497000c8b8424580063af2121c003222508f600190f88477000c8964237800644ba119c00321d508c6001912a845b000c8944229800644c2112c0031eb9083e001911c8413000c88341f780063e320f9c00323f907be00191f083d3000c8ff41df8006452a0e8c003213907260019202834f000c75d419f800649a20ccc00324c906560018fb28323000c8d84187800641220b0c00324c50576001922482b7000c77a4153800649aa0a5c0031f7d04c60018fc6825f000c7b4412780063e72091c003234d045600191be8223000c8ce40c78006471205ec0031ef902d6001913e8153000c8c640a3800646f203dc0032035017e00191c28087000c74e4035800640fa019c003206d003e0018e348017409c001c00f003602a402f8003007e12f40ef8575006600d48f9400383be017c03d8033006a000c02180cf0052025425e800b025e17545fa82d7234901ee019800306de010a01ac05f03be01ec2e78033008612f4001803517ea59ac8c5403580be077c01a803f00f654fc01980030086033c9ef910480f7010c048800f003619ec2e080f300f6017c0ef80330006033c0148095097a0d9c5fa82d7236901ee01980030086033c048800f0cf6170400d80f32451017e001827f2c86010e0918003008601ec04a805f00fb00a416b405f80be000a03dc033204a010c007861f00060adc16e971880bf003c15782d10c3e1b74ad88243001e187c00182a500364daa02ec7610be1010e03d805f00ba077c01984bf001e006c021809502c21754938404380f6017c0ef8033001e006c001905124e2010c4128131224901ee02f805d03be003c00d807b00fa028c05a968b022902d6019800f003646e2051c033001e006c916407d80f6028c03e805f03be12fc007801b20ce06d4aad88830fca02d203dc05f00ba077c01984bf001e006c03d809502c2176493f407b80be00cc007801b06fa414202fc111018e01740ef8033097e002c02f807b017a469202fc033097e002c90c95e100bd044608881df006612fc007800304fe0cb409384d311061f94a1f81ad21ed049e063961103bd04460ef805d018e00cc0078003206a0cb41a040c780ba077c06381d100f60de2063c00f000607bc0ef80a303220ba402e80af205607ac0708033001e006c2f0968520a62f8c138843917ee16141c395d08147017416f807d801e07bc001407b822a4f1c16287e10fb220dc3f2807a80bb01740198225001d017601a81df006612fc051805d008201f42ba91f280bb028c01a81df006612fc02e80bd807e15d48d940a3806a01f40ef803300060af48fd815b02e24ad2050c78f0dba07ca03ec003001e4f9c13f405d80060ed400740398342010ca4380ef0abe50cc0ea814b2ad9003e01991f7001e000c4fe80390245003e0078095000601f4187802905ae0174005800f00fa00cc01c81871dbe000c8d293c70fb62214aad92430142100492340a1a78e1f6c44280330016049c924405d8006002c02e807d807200cc0058003014642ca01cc00f007200d458d87d90fca1f8441b84bf007e2fc40578095061e000c01480e1059204443ea957500ae0a5411b407b85d250fc0fb831c80bb0c3c014914680730de401c800f006a5b84088803f000600cc25f8575164647ca01cc003001e00cc25f8039005245648cd8317293100e60078033097e031c0888a25006a54243ed88852ea247ea007c00f000600d44fe8122801f000c007807d0052) (q (ReplayFast.packedGroup 6 0x1d62648b99034a01d205dc00903ed02ce2818053015e03bc06d80b302e205e4086814b05520dc45b083a3014502ce07781b50992140c03a80090b960b9c0c59605145202f409582cb02dd01d69af814a8003003c04a80391126027c03a8001074e0eda03ac0391126006c11d82a903360b7a000c039112601bc0da845d00ea172ca6580bb0fb2204444e83a10406081c5ae8001075a1dec05940bb8fca3f3c1d84075836a08b42a8806102c1003e01c944b00ea02bc191829d055a06d400781e1017603740c340bb86460ab400783a7064201bc2e58549036a132401c845d11860964bcb8121113a081c3ff965f16ba0eb4aa48719001a02ce2758a2c801f518400783230072140c02980ef013e0c9ca92850f073651f40c5810d06ea1c2c308846a813f0fc401c4075807250a40054065811613249dc809e80c3510c3f387ff27aa05ccac94039819a07bc03080650db6006c01c85e50292307403a40398072025403286db00c200a400d943d260600fc0af8479053e06c4b76814b2a821de42e485490fbe05ec450845f0ae50186032801b00721b6c03084cd0072019400d86db00c2025405780e1017603ec23c812701660b9a07dc2dd007e11e40d8812f2a824f543ec96fb044902ee36d801b029a01f4aba93532db61fe432686530cae579425a80fb04da195c329864d2d1e03fc2fd80bb183a088207dc01b0d7a1afc61182e1179a2e545eb8be117ba2f646359687175102ee136968f003603fc19b85fb18920d642d185410a0a543c38581bd062d018604a80af01c202ec03082dc81b74f8c09e818c80c301840af84790362046409740bb808a0534aba80ab2db61fe432b82ea80cb006c03240b1827a053c9f596f7263902963aa86472e51019603280cc810b22c4177407580720254057802901be17940a4819706ae08d421881a900ea0a7c0d88b1b0fc21f6441b87e528860654ac4819080eb065c02886131c9202ea032c039012a019405780750052037c9818149032e0c2c14f8023012a00a406f80db0ef22e9c6138177043606241124075819a01d40328039012a021425a80a5012a02bc07080b0816704bc0a58f91026102c661181b2814b00fcb4780b106823c4c16880a5073902c604a807d01622c6c3ec87e501f6510c17880b281f7101c1d940b383ee077ca15823c81635a3c7538253056a0b040ae80a5071d021603a80650072025405780e105ba02c427f85e10aa613340d28583016606c458d87d9045602140c840b389fe096cbc295751d0a04ec23740b1899a17842a98a5f2d1e014430981a5085607943c3407580ca00e404a80af01c2008c03a8271014e09f421c81b5080501d604a80af01c2104403a8095015e0384055829f012a02bc07081db036102ae3ea80252bc901d604a80af01c21044033c4ff0ace014412480af06e20d4c0d281e1038204345d98bb104c61c845da813506d501961bc81a300720194138828d02460a1c165949900c20ed43ec87e527c2510c178827c80cb00e404a81a30162019414f830f0efa01d415d82ab00ce12d4059855f03164b9419d943303aa19dc95192b30de65baa033d68f099a154c2f084ff034a10ac52f825b0f0e18f436789b500cd01d601c8095034602c4032829f2d1e0c3c3be81ff00ea12d4059855f03160cf4a1980ab0ea6593c9f540b3807e045c0ca81910766058410780590596181c0bc8409035a15349e987fd090a1a2a055d68f03160c2c19e407583fe5a3c26685e109fe0694215825b2d861e1c3aa863d0d9e26d417b8067adee4fac03a4065861e1df415e932300ca07fc0a6815100ce03ecb7b4067a646019403381ff029a0ee40228211021614140558d012d7d02c601c81a301620a7c0af81f700b211e40c883b305964b62058c1b90072068c15e932303fe015c0a683b9008a00fc187877d2bca054405887e70fb602640ef836f29b24822058c0b301620b8c0d481c1068e062c08283df1245068e1bc8039019a0ac405796ff034506e605784c50545068e158830f0efa02541b882cd2d92558c2fe80270482571406e834905f64fac0dc952302e21384437418988f2083a06dc0291662052a05dd68f003605240cb830b2cca0dc438584b5146a09b201cc0390176033401480d3a61607da05dc03901ae002a01cc0390199021e24780d28073006c04381a300164c2c1be803901b608ec1c182a905be0b440d6854d02ea131412c83c90175036e01c818903be0df406d820f02c205741e3815281b7068402581f3071e08f403084c5035a3c0440083c30fce031c40c886b0c0e0b1c06d438f84124784780942d2eb906260fb814d056e592a01cc1f7031202bca2e814d048a00e2052c0a50679068e98581a3001508865c88428814b1414b024087a616021a04fc4532649021e00d809f015e002c0d18087025e0a441d480e3036a02940f08225034205d45cc40878442070404382d705a208ec1c182a9099215440ba825906ee02ea043c08703bd0bae2f482ea810f08840e080870462095c15083c30531021e11081f30b96068405781e10bd2021c11e422185ba07a411084e1029a58e40f980f50152008c303838e834759d40fb41878bd2078c5db4121836a1f9ca218186813f002c956840f013e068c9ee8031009605347af84ff021204ecbbe948d011e0fdc1fc8dc92e4e) (ReplayFast.packedGroup 6 0x20e0528b8907e501b606680a502fe07da027c06d0022005600a88008087157c03e808f008602bc0c78ded048a012ca25948701de50cc06681d5299a07bc0278479050207dc0a694f080ef0b74487807c80db06b414982ec809f03bc0c594cd07c9010e002800b006300c406b80f480630c3c01480d3019a01dc03e84ad28e22a8c04180a5006206445c4815c806300c404180a5009e12b404780af00da026c021811105aa502c2a681070465026e5c480f4810701f49c882dc80fb00140054077819a00c40fb405780b20ba4ab84009832e0dc49cc830d03f6185a002c005001207da007c50302ad0026004930b27f60332004c00503ee4c2c0028009001e03fc066403981364af4a73402dabd61d54bdd400f83e600140fb82dd001e001400480a50076022c52c802d0fb208f42a6969703dd00b672d823c801f029433384cb000a00240ef81792e3e4d7c178823c800b00040e4803900ae003c00284cb015207cc066803d29b202f43ec81e90fca4afc48881ef005a08f201cc4050071003e00781df27f60b74333805703e65c7c1f8823c800b00140a696390479001601c82af00ae07cc0a6854d03de00141f581de80af00e415e81a52569014606c9302807301dc014805108ba00e404a80af01c21f5402b807d0322067c0ae8be7278d01f6014805100ee01f407a845d0072072404f8159020a05e4199407d8052025405780e1015501de04a807c80cf0e5c07a4051819a00a404a80af01c2019c028807704ae0534080808301d2045203bc0af005202540708049029a140c1bf93712d1e020c9a995431322042c24784910caa0f841fd85450a821d1c2d3877322dd019e000802904de0cc4449819f04c2066c1f8823680a3025405780010052038402880670d220cc43ea814d00ae0eac041406780a202bc04a802901c203343ea837f00ae05c4081802280a302bc04a802901c213240b580a7036a04043ea837f0222015c0b8807680130254057806700a2037c98181f7017607a4a8c87e70fb60254057805101be019c00481e1034a276c1af80fb04a501460f481f7017654643f3886b0fb606dc0338051014a0c3c3be84cb26be29f40b881730586028427d84a902321e3c105858906062fb2050c11901425cd413840bb801208f2033c009047a07dc0f480510076546459387e701461f6c58182a927f607a40fb803b164e014405195190fce1f6c58182a9278e0b0436e80ba80a307a400481f700a200ec11e8b2703e5014627f8095015e5a9c06e8066801307a40fb80af0012043427f837b01b627dc02887e70fb6060408cc3af05b90436a088e2f07c63a6a004c1f303ee002405284cb021a0a1405280ef012a02bc06f86af038a1eb4357830700460c44113410d815e025405286af00461e542e4810d2e860de2086c0dd0bd251f43d38c18817b520405e87d8820b1a440ac40bd90f61f9426580bc82070ddc9f293e081f707b413840bd8b9615240da81250d62518a010c4a90bce442c27d85fd0c22188401094970d1502ee07e82a4816711e406640a58002072204fce19134900be0178354812707d41339757033101e6048832e80eb187cbe540018036000416e400f805203640cb837e8003000401c800f0a0617940a4838100a6180c0dd8b550a7a148428180530292180c2f283812d1e13349b697810a8a123c8b78651074a1e84192403180520eec11c400f812601d4007800100720a2c04f80310542000c0bb802500f20a4401d81490a060a6413187790a7a17149ba4031813e06dc01c80010516009403c80ed0062140c0cb8a6b00a605243018075012a003c057936d2f02122c24882630a821d043288647014a26d406f811f1771027e007823c8127276c01c40618df21b6c8b7806105665eea030c6f90db64a8c8b7865c801f00e4ba18000800b06b4030400183be07bc00d82dd001e0014000807501260b24081409384120c4c093400f83be006c16e80750166003c00080f4800b077c00d82dd012601d40078005012601d40bc8001003600e41c1811129320b2c3ef88a101764782007cf910045001603a8095000202bc0708101007100060ef801b05ba000403a800f013e02f410781530a9a05e42eb87792d6e4dd444e8005257e5c8205ec0750002003c04f819b0479027e07d8039017a024c04f816101ff17842a981a525cd03ee01c86f9099a06a40d6834b045a12a42f0855309f650942dd878d045214741848e68817b05c40b9822d0952505204fc4c526be07da049c0930071003e03a80b300020254057809f01ba07bc04f81790abe1334262800f06a2298c0d4935e801f003c01c40bb8bae1de4a1d83611dfd02ce000803903e6157c2f0819325cd024e44981f280eb00e4a25800a801f03bc28180530abe024c37c828903164b942138f5b145204340ea96f727d60f5c1ef8281068900060ef800f000201d4148803b016608c49ea81988167000403a801b05ae003c01c850300a602bc06d82a102f202cc0d480ef012a062cb028923021a04541ef82cb043d02ce007800100ea0a44057803900a6140c06d82a129061f7c45087d90fca006c16b929f09065adc14c40758002003c01c889305420fc4118819b033100060078095003600e405781b50002037405981e1017601d40b88173079e08ec1168b610fce019c3ed94990465)))) (q (q (ReplayFast.packedGroup 6 0x1ecc123950305dd00c608d839e804f0cb42f280310f42073cb568047007e072c0134031839e5ab4023803f26fe15742ad80278062009a023c01b15aa011607580cc807f2b5400d80eb019a073c2f296ad049a072c196916f007d00de0338036807f073c0e5824d065a1794b5696592d5e0bfc09c803f099e502c253846b091e302431e85bb2b7e085201fc5e52d5a007c8b78419094d00c60348019004a073c2f296ad099e0554018832d00f100c62f287a5030a30243474027804e00648b78b5515c6129a00ec7a903ba0072014d36d2655007621680c2802b07dc01c964300720114544800b008a00a40fb801d09c200fc0668031002a0db404c87df114207a49bb93df03e500fe005802903ee00e4067889303e603d40fb801d09c20db401f404583ee007402284ff03e5011600583a703ee00742708045019a531c3ef88a1047a597c2eb8022808b07dc281801c805307dc01c8029008a0072014c1f7021e03340058049009607cc0bc801d09c221bc2fe82db008e00e4048806300ea04b4014404b964607da024c1f7003a00e400d804593fa140c066404180960c6201fc27503d100f64ed80cc80530adc19489ce80030004179401d803a00e401e8045034a00740668041008a05c401f80150072033c01481df13fa01240a6837306da02743f0883700c64c8c14a831f009710e40114049809601042fe804502e200e406781f3005221bc758818b029a01240d381c9047a02340f440498072133c4fe806301220534aa1968f2646186c32a85410a8a1d1c2d485a70b460ff452093b71e0a0da415340418082002a022c01d019a01040058039019e01140a6810903e64f6c0738a1d002a00a40248371047a077c01f803900c6033c01483a10fb24afca709401035207a41b68f0505c64c8c14a956a809700e406783fe808b00e44fe93db01e2039c50e8063012201141a18041019e00a4257809103be0914005823d007e17fc0f484cf0aa6073200ac0150071012601c80cf005259444f74041ac8600e201ec01b13fa033201bc033077e0cd200ed7531126012400e80372a8e26442338c990916124401c80cf0052308c2fe804103e6002c01e80b51e4a012a01ec03d01321f8416e89c7283e0722025c2e5283e017a020c9170092018c9f680b90182013c03f4037803a10bc3a1804b0072245c73e96690071007601c804900c6033c00e954708ce3264245848f018a00dc0208283051e293402885bb0a621b7c3304051807200740248467006e018c24580c52a8e32640208283149a0a3c29c80510cc1010601c80cf0916018c062848f2d3e0c142168c090b8614b436f802318460b8410c804080a300e406786de806f00e402480cf11260074aa38c9918460b8436f8039019e00a42f481e31ae900764c880392736033c00d82e11846018c95782ff2f4600e40318091009200dc02892af05fe2cf40258893122e119c040848f003a5bfc1ed401d8072018c26880bf255e2cf406780290ca21b1c4c38c8d0b7e00740f18cff1af635dc6af87b90531014601c8063255e0bfc2688b3d0096245c024846708d6124415f839f009f194ca7b404b912600e4067802900c626440a18a4d0caa5de40a185210a81010e3b895a88083308c132403980020742018c03f008201ea00ac0cf01e9003607c819e800b0b2401c4001800a00040f4400580fa0df40214001800a012c187801500de000400680af00620984956948d069e038a018c0770096005433380570f2a008a002c01500960c3c03780770cf60034002804f055a50f49818030809f0034002848d0559012e03e8043002a016403b800109fe2c2c0258083059e01b4104404b809609a200ac051002a140caa381f6802b0054028800d009e052cb3a82c0809f014400a84c90b1a01dc000808b015e4ab40ce81bf03ee03540b582cf0412029c333855108a621e4454804e80a30054264807700020034002808b06720ab419380330cce4f7c028889306420c8c01a855108a621e44548bab063900560068005061e005403282ad11260c9a032c503001a02bcaa3814b07820ea200ac015061e01dc000800d000a0ce41568327006a4f7c014832100ca0c8a00ac30f001a02bc00a83f307510056187800d005200540da837b0495005600a93df0085005618780290b1a02bc0f0830f00ee000433d80af0dbe0c1c00a80a4810750a4053406d8cce0f62018c0050646000419c8031063901962a88300809f2eac8f04031823a0ba40184043801a07ca018c7eb11561fb446e84cb0f2a17440da9747221100561748d0c802315743b58336801b01f401880d7006202bc025890f03420b4cbaf82d9015a035424781df001a5214a19801103ce010c006401183aa029416e81f703d203343338064801b029403b823d001a00442658015001900c60188043006202bc036804f0152021c790404f83d203d40278549011d01b6027803101ea020c10280a8809f243c16e403180ee01b4027803103d1013e05280f50cce0ba426581df009e08f2036c23d121e029407a809b0fde15242c682e9000202bc0db806d03c206841838c7913ba05d420582d080db243c07a8549289600a403682dc81370ba499d943f278208940148140801b153433384cb04e6102c00688032e41023e16380a50996022c427838d1196507c2fe88db0199) (q (ReplayFast.packedGroup 6 0x24fc0a2801f16a9005e014830f0efa0e241c287550576007401186612f7618f400b401d80520c3c3be801d004700e415d82fd088e0d1c161800f019a54243ef88a10eaa0e141c4830f0efa00a400d80cf03ee003433097bb0c7a0a7cb768479041e0eccbae81610bc20124011401d80721d541c28389099e5eec310802b003a2d54bb58af280570e141c487a12d1e018200bc03926f6118c00b4027861e06aa00ec03905fa1b42007c00b2ec200e2006c039001a070c0688149030607c2006c00f003a1b74006401d801e009c00e830f0efa00ac006c1c90072003c111801d2eb2084c006402b801200e4079947b01f9009e01c802f04b9003e01c802d0db60bf4268801d0ab2003c01a80370da219e4366863d04d60c3c3be894d004e2f7c1cd819302d9009e01c86db05fa00742ac800f006a00dc366864104d60c3c3be802d00563d2431e801b004e111c02440278072007417e86db04d615640078035006e1b34268830f0efa0114016802b03ae1904013402d80721b6c17e84d1003a15640078035006e1b4433c86cd0c7a1904135801b061e1df41ee894d008600fc024878d007215f4187877d05fa1b6c13584d1008a2bcc07b839b07a200b497c40498e5618bc32496e4807f442c324803e808700e400e86db001e156417e8035006e1344368849104d60c3c3be8400807f0f9c1a34037932a059401540358072003c187877d05fa1b6c13584d1008a00742ac8037006a00fc24886d121e6265432086470056075c013403f80720bf436d8037006a09ac268801d061e1df41e986790cee010c01c82fd0db609ac00e830f0efa14b43a9972f009100de00e8051179e033201ac039001e0bf436d826b09a20074187877d007e00d41e9867925ee1b34320804d083a111c01b404da8220072021c94d2f9100d601c800f05fa1b6c268801d092200d4368403f8db600746f38035932a5042015d6230071003e01c82fd0db600742ac81d90bc2093c4738025001d008e60280230f821ef46dd40239b7a1f0c6f1401d807200740ec803105fa1b6c95795ab004a0f44007401d803a00d436e804d0056008a01ac01d006a010a00ec039003a0c3c3be84d105fa1b6c1358045007e1b343208447009d01460238152809f0c3c3be8441073d00fe01c82fd0db609ac97b844700b100d601c830f0efa0f2c018402faeb2054a00ec0510072078c2f480cf03ee007415081f5053200bc14e803b290605e43ef88a1009a006c16b81990ef22d34a1d8047090e1384066940306de27aa017c297007100760118029003a078c2f4830f0efa00ac017822f180a29dc1f7949d0ec601241ca872d0a7d00be01c802b00520c3c3be875300ae265401787a70f5601240eb870516c900be01c89ab132a1d5401481e30bd21c042b1803f262a149402c8035005e013c3bc80cb182d013e01c802f04460c3c07c804e80b300e43b5830f0efa134487987a30c8200da02bc7530bd200ac0f1821b06b5007601c801d05ea0be4187877d00ae5d640ad93ea80af00e400e82fd0391007600e80518db600c601881c8809b024c01c4031806200e200ec0390052008c02b804d003a024c02897590391015e01c81e30bd23014117816514ee1d8c957801b0f220064396872f06c9014601c822302a600ac006404f83c617a4130833106aa0cac1b3826704ba1de46c98db91ba2067c21b840d08e2144c4178dd904f6193c6a6404d807214dc298839b00520c3c3be84d10ea62bcc02486d10f4602c2006c039001a00ba025d7930405012601c870b15e618f487940478072033c08b404580720e241ca81d30bb9010e01c8223005e03e40e4403f8072074cb22403780723d242ee403580720984bac8160805300e40ad975907aa0c5200ec039003a032c187877d069a4a8c0eb8029018500c6bac81ee805f00bc01c401d8072032c00e80298916560a013c167280d007601c806903a602fa008c03b1265003e01c81d90abe133c531835d04f205a2004c0910071001601c93bd03ee21d40138009009a133c00280110ed602442ae93b1001e4ef40fb8037001600ec04c87e1138e0b7401196e70391004600281cb0e860cb40fc400980124bc40f9400f804e133c04880c9095a004400e400980124ef402681b1014d00260f9830f008a009c19681c6800b009c2f2937f0aba0cb40e796ad0396013400286df001e07bc9de8216800b001402680f4800b009c2f28005039e067c60493bd03ee11e49b6826e800b073c2f28c09277a07dc0028031053600a40c84005ad6200fc1e685e526fe15740e785bd0396302419681372d5a01342678149001203ac13f803504ee0a343bc8004807f0f342f2937f0aba073c2de81cb18120cb409b85af2d5a01342678171007e052400480eb04fe0e1c01a403f819225a2018c027039e17942de8521007e05c401880430726011c298817c808f05c40e785e50b7a1484b56832d07223052021c03f008e073c2f285bd0a4205c401885af26fe5ab419684cf03d616342ee80430292315467d8d531a86044c02e404782e217940aa8449182900c60e785e52d5a013419693bd099e5d240188155077a305201fc1cf0bca16f429096ad009a4ef419684cf03d6163401f974900620f141de822f004500fe67d8d4b1926354c01f8d51008e02141f48d42808f1eec1fa8d44807f) (ReplayFast.packedGroup 5 0x233c0b8881b17860422000c14703ee00049fd801d05ca0a6c16293c70fc220742819781029217f4003836303f90006044814703ee0014bc097430bfa000c00480b7028e07dc00080098022028c063929d059204ca000c053028e07dc00294990fbe2284000829b0036002400c97430ef21724b138016800352643ef88a10fc22074165814703ee00ec002800d000e04ac1b197250002005c00d8009003205dc562400185964aec11f94990fc22074003814703ee00ec0068837138e1a34ac4831b0b4a1034b4e80008053392c01c400980124782013c039001203aa011d2e10071008600480e4803b00241c1401b80120b0200cc00904ad005e00482088027002407a401180120442007c009006500363f08acf0fb9002601c8009004e0032001c00305421544116400d801a003c9fd82dc801f0de4004400d801a11540f7400d8026003400881ef047a00241bc89db0aa2003c04485032f02500c2fe80c700be028cbd396d0802300e4004800f2dc2004c06781f7007600341658011041e067c14386672d6a276c3ec838b02c1004601c800f05960024b708013001a033c0fb8017046e09bc2a889db04c209740bb85c90021005e01c800f05960024b7080d1019e07dc01d800d0cce005c12193030c6609fc3ec838a802f199c0078089001a005cbc089db0bfa08b41148aad11965b4200bc039001e00240688005061e1df406781f7007618cc46587d9004202740bb828b0a064db40a4833f004a03b4131854109161f32008c7790021004e004800503d100260ef8009001a08f2004c009003600c2004c2dd006200240548039001e05cc06781f70076025c3ec92bf003a058c2ff8013035e1f7c40a87e1103a0b2c00c80cd0072014c2818017019e07dc007803b2f02276c2fe825f06c6078c106401d8072005c00e80cd019e07dc00781730076025c3ef88a113b60a84bae8298801300c400b8009003a007ebc180cc803b011c8fa4009806200e406781f7001e00ec00e80cd0a0605cc04b84d1061e1df4004824500aa1f7c40a87d9257e0dc409f820d0b9607ca00ec04703dd006601c800f019e07dc01d80970fbe20543f0881d061e0b2c30382b904be4aec3908071009608042e88868802f1b6c01c8029061e1df417e8017003204a4879864104a9006601c830f0efa00a400b801d05fa006c00c825504f20874320801f07da197200fc03905fa00a4187877d002e006412a864104f219dc33c870b0ea6198200cc03909420bf4267839507261e94b2c81dd004a006447385c30bc2261c29382110215007601c801d2cb204a400c8b54803b00e417e84cf04aa09e42ee839900d6))) (q (ReplayFast.packedGroup 2 0x17f400383630216009401182e30081000e00081df000600f2006d783000b033400081df000711e400a40018006007c00040038292000412880268003000400180cd2e6a009a001c9db000300040a382168003051c0fb800500520004007829d00f60ab414d93fb066a0b1c2819781029217f418e935b1402) (q (ReplayFast.packedGroup 1 0x5400393fb2f020b942fe8008800f00040ef801500b600ec009829b278e1f743eb807302561f8440e8837058a014c037809500424db428197810916) (ReplayFast.packedGroup 0 0x7bc002944b001600040ef80150166000c006800103be)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39848 : (runProg 6 (evenMask 217) (s39848,get4 s39848 0) p39848).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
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
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3930 := (m.poolC true [31] [4, 32] 0 1 (by decide))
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
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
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
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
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
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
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
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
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
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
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
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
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
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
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
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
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
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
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
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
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
  have Z6409 := (m.poolC false [20, 33] [24] 0 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6411 := (m.poolC false [20, 33] [58] 0 0 (by decide))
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
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6445 := (m.poolC false [20, 63] [24] 0 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6447 := (m.poolC false [20, 63] [58] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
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
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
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
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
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
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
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
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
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
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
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
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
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
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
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
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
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
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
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
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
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
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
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
  have u30 := (R u94 Z1500 94)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s39848 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3446,(R (R Z6933 u21 21) u85 85),(R u1 Z3 1)⟩,⟨(R Z798 u8 8),Z4242,(R (R (R Z7609 u21 21) u85 85) u104 104),(R Z798 u8 8)⟩,⟨(R u94 Z1548 94),(R Z4869 u8 8),(R u94 Z1548 94),(R u94 Z1548 94)⟩,⟨Z2548,Z5992,Z2548,Z2548⟩⟩,⟨⟨(R Z191 u100 100),Z3670,Z7076,(R Z191 u100 100)⟩,⟨(R u91 Z964 91),Z4394,(R Z7803 u104 104),(R u91 Z964 91)⟩,⟨(R (R (R u36 Z1844 36) u44 44) u52 52),Z5066,(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R (R u36 Z1844 36) u44 44) u52 52)⟩,⟨Z2762,Z6312,Z2762,Z2762⟩⟩,⟨⟨(R u74 Z501 74),Z3876,(R (R (R Z7331 u21 21) u85 85) u128 128),(R u74 Z501 74)⟩,⟨Z1194,Z4548,Z1194,Z1194⟩,⟨(R u108 Z2157 108),Z5215,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2940 121),(R Z6590 u99 99),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R Z697 u10 10) u30 30),Z4086,Z7481,(R (R Z697 u10 10) u30 30)⟩,⟨(R u27 Z1377 27),(R Z4714 u56 56),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2376,(R Z5505 u56 56),Z2376,Z2376⟩,⟨(R Z3183 u30 30),Z6803,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3509,(R (R Z6959 u21 21) u85 85),(R u65 Z23 65)⟩,⟨Z815,Z4278,Z7649,Z815⟩,⟨(R u91 Z1585 91),(R Z4895 u8 8),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u116 Z2581 116),Z6046,(R u116 Z2581 116),(R u116 Z2581 116)⟩⟩,⟨⟨Z287,Z3746,(R (R Z7102 u21 21) u85 85),Z287⟩,⟨(R Z1014 u52 52),Z4428,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u101 Z1901 101),Z5096,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2797,Z6392,Z2797,Z2797⟩⟩,⟨⟨(R u91 Z554 91),(R Z3984 u8 8),(R Z7365 u99 99),(R u91 Z554 91)⟩,⟨Z1229,Z4616,Z1229,Z1229⟩,⟨(R u108 Z2203 108),Z5256,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u57 Z2956 57),Z6654,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u94 (R u74 Z714 74) 94),Z4122,Z7509,(R u94 (R u74 Z714 74) 94)⟩,⟨Z1394,(R Z4759 u8 8),Z1394,Z1394⟩,⟨Z2406,Z5596,Z2406,Z2406⟩,⟨Z3251,Z6826,Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3568,Z6995,(R u1 Z45 1)⟩,⟨(R u65 Z859 65),Z4310,(R Z7735 u99 99),(R u65 Z859 65)⟩,⟨(R u94 Z1634 94),Z4916,(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨(R u116 Z2627 116),Z6092,(R u116 Z2627 116),(R u116 Z2627 116)⟩⟩,⟨⟨Z349,Z3786,(R (R Z7137 u99 99) u104 104),Z349⟩,⟨Z1036,Z4470,Z1036,Z1036⟩,⟨(R u37 Z1969 37),Z5131,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2837,(R (R Z6426 u21 21) u85 85),Z2837,Z2837⟩⟩,⟨⟨(R u108 Z598 108),(R Z4020 u8 8),Z7405,(R u108 Z598 108)⟩,⟨Z1246,Z4650,Z1246,Z1246⟩,⟨(R u108 (R Z2273 u100 100) 108),Z5358,(R u108 (R Z2273 u100 100) 108),(R u108 (R Z2273 u100 100) 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6726,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z751,Z4170,(R Z7543 u104 104),Z751⟩,⟨(R u91 Z1427 91),(R Z4784 u8 8),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2433,Z5796,Z2433,Z2433⟩,⟨Z3280,(R Z6858 u104 104),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3614,Z7024,(R u1 Z101 1)⟩,⟨Z909,(R Z4356 u56 56),Z7766,Z909⟩,⟨(R Z1737 u38 38),Z4989,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u116 (R Z2698 u100 100) 116),Z6256,(R u116 (R Z2698 u100 100) 116),(R u116 (R Z2698 u100 100) 116)⟩⟩,⟨⟨(R Z403 u104 104),Z3833,(R Z7299 u104 104),(R Z403 u104 104)⟩,⟨(R Z1144 u85 85),Z4512,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z2117,Z5171,Z2117,Z2117⟩,⟨(R u57 Z2915 57),(R Z6538 u104 104),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z640,(R Z4048 u8 8),(R Z7445 u104 104),Z640⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4682,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2320 101),(R Z5460 u56 56),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z3118 57),Z6779,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z772,Z4202,(R (R (R Z7577 u21 21) u85 85) u128 128),Z772⟩,⟨(R u94 Z1532 94),(R Z4812 u8 8),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R u108 Z2462 108),Z5850,(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3378,(R Z6892 u99 99),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3456,(R Z6938 u104 104),(R u1 Z7 1)⟩,⟨(R Z802 u8 8),Z4250,(R (R Z7620 u21 21) u85 85),(R Z802 u8 8)⟩,⟨Z1553,(R Z4876 u8 8),Z1553,Z1553⟩,⟨(R Z2562 u52 52),(R Z5998 u104 104),(R Z2562 u52 52),(R Z2562 u52 52)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3694,Z7085,(R u37 (R u1 Z201 1) 37)⟩,⟨(R u91 Z973 91),Z4402,(R Z7809 u104 104),(R u91 Z973 91)⟩,⟨(R (R u37 Z1888 37) u38 38),Z5074,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R (R Z2777 u38 38) u56 56),Z6328,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R u74 Z508 74),Z3881,Z7337,(R u74 Z508 74)⟩,⟨(R Z1198 u85 85),Z4592,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u74 Z2161 74),Z5221,(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨(R u121 Z2944 121),(R (R Z6600 u99 99) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u74 Z702 74),Z4096,(R (R Z7491 u21 21) u85 85),(R u74 Z702 74)⟩,⟨(R u91 Z1381 91),Z4722,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2380,Z5509,Z2380,Z2380⟩,⟨Z3201,(R (R Z6808 u21 21) u85 85),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3515,(R (R Z6965 u21 21) u85 85),(R u65 Z27 65)⟩,⟨Z819,Z4286,(R Z7655 u99 99),Z819⟩,⟨(R u91 Z1592 91),(R (R Z4900 u8 8) u56 56),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2585,Z6062,Z2585,Z2585⟩⟩,⟨⟨Z296,Z3752,(R Z7109 u99 99),Z296⟩,⟨Z1021,Z4442,Z1021,Z1021⟩,⟨(R u101 Z1936 101),Z5101,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2803,(R (R Z6409 u21 21) u85 85),Z2803,Z2803⟩⟩,⟨⟨Z560,(R Z3992 u8 8),(R Z7371 u104 104),Z560⟩,⟨Z1233,Z4624,Z1233,Z1233⟩,⟨(R u108 Z2252 108),Z5293,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z2976 121),(R Z6670 u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z724,Z4132,Z7525,Z724⟩,⟨(R u27 Z1398 27),(R Z4765 u8 8),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2415,(R Z5689 u56 56),Z2415,Z2415⟩,⟨(R Z3259 u128 128),Z6842,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3574,(R (R Z7001 u99 99) u104 104),(R u65 Z65 65)⟩,⟨Z883,Z4318,(R (R Z7740 u99 99) u128 128),Z883⟩,⟨(R u94 Z1644 94),Z4923,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u116 Z2677 116),Z6106,(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨Z381,Z3792,(R Z7143 u99 99),Z381⟩,⟨Z1111,Z4482,Z1111,Z1111⟩,⟨(R u37 Z1973 37),Z5135,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2850,(R (R Z6442 u21 21) u85 85),Z2850,Z2850⟩⟩,⟨⟨(R u108 (R u74 Z604 74) 108),(R Z4026 u8 8),(R (R (R Z7414 u21 21) u85 85) u99 99),(R u108 (R u74 Z604 74) 108)⟩,⟨Z1250,(R Z4658 u56 56),Z1250,Z1250⟩,⟨(R u37 Z2278 37),Z5388,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3052,Z6733,Z3052,Z3052⟩⟩,⟨⟨Z755,Z4180,Z7554,Z755⟩,⟨Z1447,(R (R Z4795 u8 8) u56 56),Z1447,Z1447⟩,⟨Z2438,Z5805,Z2438,Z2438⟩,⟨Z3327,Z6869,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3620,Z7034,(R u65 Z125 65)⟩,⟨Z924,Z4364,(R (R Z7774 u99 99) u104 104),Z924⟩,⟨(R Z1761 u100 100),Z4996,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u37 Z2706 37),Z6270,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R u1 Z417 1),Z3858,(R Z7311 u99 99),(R u1 Z417 1)⟩,⟨Z1158,Z4524,Z1158,Z1158⟩,⟨(R (R Z2140 u10 10) u44 44),Z5181,(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,⟨(R u57 Z2924 57),Z6552,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z666,Z4058,Z7451,Z666⟩,⟨(R Z1331 u10 10),Z4690,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨Z2332,Z5478,Z2332,Z2332⟩,⟨(R u121 Z3138 121),(R Z6785 u104 104),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z776,Z4212,(R (R Z7592 u21 21) u85 85),Z776⟩,⟨(R u94 Z1536 94),(R Z4825 u8 8),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R (R Z2485 u104 104) u128 128),Z5954,(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩,⟨Z3385,Z6918,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3469,(R Z6945 u128 128),(R u1 Z11 1)⟩,⟨Z807,Z4258,(R (R (R Z7626 u21 21) u85 85) u128 128),Z807⟩,⟨(R u27 Z1560 27),(R Z4883 u8 8),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u116 Z2570 116),Z6010,(R u116 Z2570 116),(R u116 Z2570 116)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3713,Z7090,(R u101 (R u65 Z233 65) 101)⟩,⟨(R u91 Z982 91),Z4410,(R (R Z7816 u104 104) u128 128),(R u91 Z982 91)⟩,⟨(R u101 Z1892 101),Z5081,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2781,Z6362,Z2781,Z2781⟩⟩,⟨⟨Z512,Z3891,(R Z7353 u99 99),Z512⟩,⟨Z1202,Z4600,Z1202,Z1202⟩,⟨Z2185,Z5239,Z2185,Z2185⟩,⟨(R u57 Z2948 57),(R Z6608 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z706,(R Z4106 u56 56),(R (R Z7496 u21 21) u85 85),Z706⟩,⟨(R u91 Z1385 91),Z4730,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2386,(R Z5568 u56 56),Z2386,Z2386⟩,⟨(R Z3205 u128 128),(R (R Z6813 u21 21) u85 85),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3540,(R (R (R Z6970 u21 21) u85 85) u128 128),(R u65 Z31 65)⟩,⟨Z823,Z4294,(R Z7662 u104 104),Z823⟩,⟨Z1606,Z4904,Z1606,Z1606⟩,⟨Z2594,(R Z6068 u99 99),Z2594,Z2594⟩⟩,⟨⟨(R Z322 u8 8),Z3758,Z7116,(R Z322 u8 8)⟩,⟨(R u116 Z1028 116),Z4450,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u101 Z1940 101),Z5107,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2821,(R (R (R Z6413 u21 21) u85 85) u99 99),Z2821,Z2821⟩⟩,⟨⟨(R (R Z588 u10 10) u44 44),(R Z4000 u8 8),(R (R Z7376 u104 104) u128 128),(R (R Z588 u10 10) u44 44)⟩,⟨Z1237,(R Z4634 u56 56),Z1237,Z1237⟩,⟨(R u108 Z2259 108),Z5318,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z2980 121),Z6716,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z729,Z4154,(R (R Z7531 u99 99) u104 104),Z729⟩,⟨(R u27 Z1402 27),(R Z4771 u8 8),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2424,Z5699,Z2424,Z2424⟩,⟨Z3265,(R Z6847 u128 128),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3579,(R Z7007 u99 99),(R u74 (R u65 Z69 65) 74)⟩,⟨Z896,Z4336,(R Z7746 u104 104),Z896⟩,⟨Z1659,Z4935,Z1659,Z1659⟩,⟨(R u116 Z2684 116),(R Z6134 u99 99),(R u116 Z2684 116),(R u116 Z2684 116)⟩⟩,⟨⟨Z387,Z3814,Z7158,Z387⟩,⟨Z1134,Z4492,Z1134,Z1134⟩,⟨(R u101 Z2000 101),(R Z5144 u56 56),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2856,(R (R (R Z6447 u21 21) u85 85) u128 128),Z2856,Z2856⟩⟩,⟨⟨Z608,(R (R Z4033 u8 8) u56 56),(R (R Z7420 u21 21) u85 85),Z608⟩,⟨Z1254,Z4666,Z1254,Z1254⟩,⟨(R u37 Z2291 37),(R Z5413 u56 56),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R (R Z3077 u44 44) u52 52),Z6742,(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨Z760,Z4188,Z7564,Z760⟩,⟨(R u94 Z1476 94),(R Z4804 u8 8),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2445,Z5821,Z2445,Z2445⟩,⟨Z3337,Z6876,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3642,Z7058,(R u36 Z161 36)⟩,⟨Z932,Z4372,(R Z7785 u99 99),Z932⟩,⟨(R u36 Z1773 36),Z5005,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u101 Z2729 101),Z6286,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3862,(R Z7319 u128 128),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1173,Z4532,Z1173,Z1173⟩,⟨(R u108 Z2145 108),(R Z5189 u56 56),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u57 Z2929 57),(R Z6566 u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z671,Z4066,(R Z7462 u104 104),Z671⟩,⟨(R u94 (R u74 Z1350 74) 94),Z4698,(R u94 (R u74 Z1350 74) 94),(R u94 (R u74 Z1350 74) 94)⟩,⟨Z2348,Z5485,Z2348,Z2348⟩,⟨(R u121 Z3150 121),Z6791,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z781,Z4224,(R (R (R (R Z7597 u21 21) u85 85) u99 99) u104 104),Z781⟩,⟨(R u94 Z1540 94),(R Z4846 u8 8),(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨(R u121 Z2516 121),Z5970,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3432,(R Z6923 u99 99),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3489,(R Z6950 u99 99),(R u65 Z19 65)⟩,⟨Z811,Z4266,(R Z7643 u99 99),Z811⟩,⟨(R u27 Z1570 27),(R Z4888 u8 8),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2577,Z6030,Z2577,Z2577⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3721,(R (R Z7097 u21 21) u85 85),(R (R Z270 u8 8) u38 38)⟩,⟨Z1000,Z4420,Z7840,Z1000⟩,⟨(R u101 Z1896 101),Z5087,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2792,(R Z6370 u104 104),Z2792,Z2792⟩⟩,⟨⟨(R u91 Z541 91),(R Z3976 u8 8),Z7360,(R u91 Z541 91)⟩,⟨(R Z1222 u8 8),(R Z4608 u56 56),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R Z2194 u44 44),Z5251,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u57 Z2952 57),(R Z6622 u104 104),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u74 Z710 74),Z4114,Z7502,(R u74 Z710 74)⟩,⟨(R u91 Z1390 91),(R Z4751 u8 8),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2398,Z5591,Z2398,Z2398⟩,⟨Z3221,Z6819,Z3221,Z3221⟩⟩⟩,⟨⟨⟨Z35,Z3551,Z6977,Z35⟩,⟨Z828,Z4302,Z7675,Z828⟩,⟨Z1626,Z4909,Z1626,Z1626⟩,⟨(R Z2618 u52 52),Z6078,(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨Z334,Z3775,Z7132,Z334⟩,⟨Z1032,Z4462,Z1032,Z1032⟩,⟨(R u37 Z1959 37),Z5113,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R Z2830 u56 56),(R (R (R Z6418 u21 21) u85 85) u104 104),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u74 Z592 74),(R Z4008 u8 8),Z7399,(R u74 Z592 74)⟩,⟨Z1242,Z4642,Z1242,Z1242⟩,⟨(R u108 Z2268 108),Z5326,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6721,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z742,Z4162,(R Z7537 u99 99),Z742⟩,⟨(R u91 Z1422 91),(R (R Z4780 u8 8) u56 56),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2429,Z5736,Z2429,Z2429⟩,⟨Z3271,(R Z6853 u99 99),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3594,(R Z7013 u104 104),(R u1 Z89 1)⟩,⟨Z904,Z4346,Z7757,Z904⟩,⟨(R u101 (R u65 Z1703 65) 101),Z4967,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u116 (R Z2694 u100 100) 116),(R Z6166 u128 128),(R u116 (R Z2694 u100 100) 116),(R u116 (R Z2694 u100 100) 116)⟩⟩,⟨⟨Z396,Z3820,(R Z7171 u128 128),Z396⟩,⟨(R u94 Z1138 94),Z4502,(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨(R u121 Z2102 121),Z5165,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2889,(R Z6464 u104 104),Z2889,Z2889⟩⟩,⟨⟨Z618,(R Z4040 u8 8),(R Z7425 u99 99),Z618⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4674,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z2311 101),Z5451,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z3106 57),Z6769,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z765,Z4196,(R (R (R Z7570 u21 21) u85 85) u104 104),Z765⟩,⟨(R u94 Z1528 94),(R Z4808 u8 8),(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨Z2455,Z5845,Z2455,Z2455⟩,⟨Z3372,Z6887,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z184,Z3661,Z7070,Z184⟩,⟨Z936,Z4380,(R (R Z7790 u99 99) u128 128),Z936⟩,⟨(R u36 Z1822 36),Z5059,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u101 Z2740 101),(R (R Z6298 u21 21) u85 85),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u74 Z488 74),Z3868,(R (R (R Z7324 u21 21) u85 85) u104 104),(R u74 Z488 74)⟩,⟨Z1182,(R Z4540 u56 56),Z1182,Z1182⟩,⟨(R u74 Z2152 74),Z5196,(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R u121 Z2934 121),(R Z6578 u99 99),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z686,Z4074,(R (R Z7467 u104 104) u128 128),Z686⟩,⟨(R u27 Z1364 27),Z4706,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R Z2355 u38 38),Z5492,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3172,Z6796,Z3172,Z3172⟩⟩,⟨⟨Z789,Z4232,(R (R (R Z7603 u21 21) u85 85) u99 99),Z789⟩,⟨(R u94 Z1544 94),(R (R Z4855 u8 8) u56 56),(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨(R u121 Z2532 121),(R (R Z5980 u21 21) u85 85),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3437,Z6929,Z3437,Z3437⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3449,Z6934,(R u1 Z4 1)⟩,⟨(R Z799 u8 8),Z4244,(R (R (R Z7610 u21 21) u85 85) u104 104),(R Z799 u8 8)⟩,⟨(R u94 Z1549 94),(R Z4870 u8 8),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨Z2558,(R Z5993 u99 99),Z2558,Z2558⟩⟩,⟨⟨(R Z192 u100 100),Z3689,Z7079,(R Z192 u100 100)⟩,⟨(R u91 Z967 91),Z4396,(R Z7805 u104 104),(R u91 Z967 91)⟩,⟨(R u37 Z1879 37),(R Z5069 u56 56),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2771,(R Z6314 u99 99),Z2771,Z2771⟩⟩,⟨⟨(R u74 Z504 74),Z3877,Z7333,(R u74 Z504 74)⟩,⟨(R Z1195 u85 85),Z4550,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u108 (R u74 Z2158 74) 108),(R Z5218 u56 56),(R u108 (R u74 Z2158 74) 108),(R u108 (R u74 Z2158 74) 108)⟩,⟨(R u121 Z2941 121),(R Z6592 u99 99),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u74 Z698 74),Z4088,(R Z7482 u128 128),(R u74 Z698 74)⟩,⟨(R u91 Z1378 91),(R Z4716 u56 56),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2377,Z5506,Z2377,Z2377⟩,⟨Z3192,Z6804,Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3510,(R (R Z6961 u21 21) u85 85),(R u65 Z24 65)⟩,⟨Z816,Z4280,Z7650,Z816⟩,⟨(R u91 Z1586 91),(R Z4896 u8 8),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u116 Z2582 116),Z6048,(R u116 Z2582 116),(R u116 Z2582 116)⟩⟩,⟨⟨Z289,Z3747,(R (R Z7104 u21 21) u85 85),Z289⟩,⟨(R Z1015 u52 52),Z4434,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u101 Z1902 101),(R Z5098 u56 56),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2800,(R Z6398 u128 128),Z2800,Z2800⟩⟩,⟨⟨(R u91 Z555 91),(R Z3986 u8 8),(R Z7367 u99 99),(R u91 Z555 91)⟩,⟨Z1230,Z4618,Z1230,Z1230⟩,⟨Z2209,Z5285,Z2209,Z2209⟩,⟨(R u121 Z2973 121),Z6656,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u74 Z715 74),Z4124,Z7510,(R u74 Z715 74)⟩,⟨(R u27 Z1395 27),(R Z4761 u8 8),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2409,Z5630,Z2409,Z2409⟩,⟨Z3252,Z6827,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3569,Z6996,(R u65 Z62 65)⟩,⟨(R u65 Z866 65),Z4312,(R Z7736 u99 99),(R u65 Z866 65)⟩,⟨(R u94 Z1635 94),(R Z4917 u56 56),(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨(R Z2646 u99 99),Z6096,(R Z2646 u99 99),(R Z2646 u99 99)⟩⟩,⟨⟨Z350,Z3787,(R Z7139 u99 99),Z350⟩,⟨Z1095,Z4472,Z1095,Z1095⟩,⟨(R u37 Z1970 37),Z5132,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2839,(R (R Z6428 u21 21) u85 85),Z2839,Z2839⟩⟩,⟨⟨(R u108 Z600 108),(R Z4022 u8 8),(R Z7410 u128 128),(R u108 Z600 108)⟩,⟨Z1247,Z4652,Z1247,Z1247⟩,⟨(R u108 (R Z2274 u100 100) 108),(R Z5359 u56 56),(R u108 (R Z2274 u100 100) 108),(R u108 (R Z2274 u100 100) 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6728,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z752,(R Z4174 u56 56),(R Z7544 u104 104),Z752⟩,⟨(R u91 Z1428 91),(R Z4787 u8 8),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2434,(R Z5798 u56 56),Z2434,Z2434⟩,⟨Z3283,(R Z6860 u104 104),Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3615,Z7025,(R u65 Z115 65)⟩,⟨Z918,Z4358,(R (R Z7770 u99 99) u104 104),Z918⟩,⟨Z1755,Z4993,Z1755,Z1755⟩,⟨(R u116 (R Z2699 u100 100) 116),(R Z6258 u99 99),(R u116 (R Z2699 u100 100) 116),(R u116 (R Z2699 u100 100) 116)⟩⟩,⟨⟨(R Z404 u104 104),Z3835,(R (R Z7307 u21 21) u85 85),(R Z404 u104 104)⟩,⟨Z1148,Z4518,Z1148,Z1148⟩,⟨Z2122,Z5172,Z2122,Z2122⟩,⟨(R u57 Z2916 57),Z6546,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z642,Z4050,Z7447,Z642⟩,⟨Z1307,Z4684,Z1307,Z1307⟩,⟨(R u101 Z2322 101),Z5463,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z3132 121),(R (R Z6780 u21 21) u85 85),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z773,Z4206,(R (R (R Z7588 u21 21) u85 85) u99 99),Z773⟩,⟨(R u94 Z1533 94),(R Z4819 u8 8),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2465,(R Z5869 u56 56),Z2465,Z2465⟩,⟨Z3380,Z6895,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3460,Z6941,(R u1 Z8 1)⟩,⟨(R Z803 u8 8),Z4252,(R (R Z7621 u21 21) u85 85),(R Z803 u8 8)⟩,⟨(R u27 Z1554 27),(R (R Z4879 u8 8) u56 56),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2563 u52 52),(R Z6000 u104 104),(R Z2563 u52 52),(R Z2563 u52 52)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3696,(R Z7086 u99 99),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u91 Z977 91),Z4404,(R Z7810 u104 104),(R u91 Z977 91)⟩,⟨(R u101 Z1889 101),Z5075,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R Z2778 u38 38),Z6340,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u74 Z509 74),Z3882,Z7338,(R u74 Z509 74)⟩,⟨Z1199,Z4594,Z1199,Z1199⟩,⟨(R u74 Z2162 74),Z5227,(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u121 Z2945 121),(R Z6605 u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u94 (R u74 Z703 74) 94),Z4098,(R (R (R Z7492 u21 21) u85 85) u99 99),(R u94 (R u74 Z703 74) 94)⟩,⟨(R u91 Z1382 91),Z4724,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2381,Z5529,Z2381,Z2381⟩,⟨(R u94 Z3202 94),(R (R (R Z6809 u21 21) u85 85) u99 99),(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3536,(R (R Z6966 u21 21) u85 85),(R u65 Z28 65)⟩,⟨Z820,Z4288,(R Z7657 u99 99),Z820⟩,⟨(R u91 Z1596 91),(R Z4901 u8 8),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2586,Z6064,Z2586,Z2586⟩⟩,⟨⟨Z297,Z3754,(R Z7110 u104 104),Z297⟩,⟨(R u116 Z1022 116),Z4444,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u101 Z1937 101),Z5102,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2804,(R (R Z6410 u21 21) u85 85),Z2804,Z2804⟩⟩,⟨⟨Z565,(R Z3994 u8 8),(R Z7372 u104 104),Z565⟩,⟨Z1234,Z4626,Z1234,Z1234⟩,⟨(R u108 Z2253 108),(R Z5294 u56 56),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z2977 121),(R Z6672 u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z725,Z4140,Z7526,Z725⟩,⟨(R u27 Z1399 27),(R Z4766 u8 8),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2416,Z5690,Z2416,Z2416⟩,⟨(R Z3260 u128 128),Z6843,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3575,(R Z7003 u99 99),(R u74 (R u65 Z66 65) 74)⟩,⟨Z885,Z4320,(R Z7742 u104 104),Z885⟩,⟨(R u94 Z1646 94),Z4924,(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨(R u116 Z2678 116),Z6110,(R u116 Z2678 116),(R u116 Z2678 116)⟩⟩,⟨⟨Z382,Z3810,(R (R Z7144 u99 99) u128 128),Z382⟩,⟨Z1114,Z4486,Z1114,Z1114⟩,⟨(R u37 Z1974 37),Z5136,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2853,(R (R Z6444 u21 21) u85 85),Z2853,Z2853⟩⟩,⟨⟨(R u74 Z605 74),(R Z4028 u8 8),(R (R (R Z7415 u21 21) u85 85) u104 104),(R u74 Z605 74)⟩,⟨Z1251,(R Z4660 u56 56),Z1251,Z1251⟩,⟨(R u37 Z2284 37),(R Z5399 u56 56),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R (R Z3073 u44 44) u52 52),Z6734,(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨Z757,Z4182,Z7558,Z757⟩,⟨(R (R Z1468 u21 21) u30 30),(R Z4796 u8 8),(R (R Z1468 u21 21) u30 30),(R (R Z1468 u21 21) u30 30)⟩,⟨Z2439,(R Z5812 u56 56),Z2439,Z2439⟩,⟨Z3331,Z6871,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3633,Z7054,(R u65 Z126 65)⟩,⟨Z929,Z4366,(R (R (R Z7775 u99 99) u104 104) u128 128),Z929⟩,⟨(R Z1762 u100 100),Z4997,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u37 Z2708 37),Z6272,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u1 Z424 1),Z3859,(R Z7312 u104 104),(R u1 Z424 1)⟩,⟨Z1167,Z4526,Z1167,Z1167⟩,⟨(R (R Z2141 u10 10) u44 44),(R Z5183 u56 56),(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,⟨(R u57 Z2925 57),Z6558,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z668,Z4060,(R (R Z7453 u99 99) u104 104),Z668⟩,⟨(R (R Z1332 u10 10) u30 30),Z4692,(R (R Z1332 u10 10) u30 30),(R (R Z1332 u10 10) u30 30)⟩,⟨Z2341,Z5479,Z2341,Z2341⟩,⟨(R u121 Z3142 121),Z6787,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z777,Z4218,(R (R Z7594 u21 21) u85 85),Z777⟩,⟨(R u94 Z1537 94),(R Z4842 u8 8),(R u94 Z1537 94),(R u94 Z1537 94)⟩,⟨Z2488,Z5958,Z2488,Z2488⟩,⟨Z3386,(R (R Z6919 u21 21) u85 85),Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3470,(R (R Z6946 u21 21) u85 85),(R u1 Z15 1)⟩,⟨Z808,Z4260,(R (R Z7630 u21 21) u85 85),Z808⟩,⟨(R u27 Z1564 27),(R (R Z4885 u8 8) u56 56),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u116 Z2571 116),Z6018,(R u116 Z2571 116),(R u116 Z2571 116)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3716,Z7092,(R u101 (R u65 Z238 65) 101)⟩,⟨Z985,Z4412,(R (R Z7817 u104 104) u128 128),Z985⟩,⟨(R u101 Z1893 101),(R Z5084 u56 56),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2784,Z6364,Z2784,Z2784⟩⟩,⟨⟨(R u27 Z518 27),Z3930,(R Z7354 u104 104),(R u27 Z518 27)⟩,⟨Z1203,Z4602,Z1203,Z1203⟩,⟨Z2188,Z5240,Z2188,Z2188⟩,⟨(R u57 Z2949 57),(R Z6618 u104 104),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u94 Z707 94),(R Z4108 u56 56),(R (R Z7498 u21 21) u85 85),(R u94 Z707 94)⟩,⟨(R u91 Z1387 91),Z4732,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2388,Z5570,Z2388,Z2388⟩,⟨Z3211,(R (R Z6815 u21 21) u85 85),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3545,Z6972,(R u65 Z32 65)⟩,⟨Z824,Z4296,(R Z7664 u104 104),Z824⟩,⟨Z1615,Z4905,Z1615,Z1615⟩,⟨Z2613,(R Z6070 u104 104),Z2613,Z2613⟩⟩,⟨⟨(R Z323 u8 8),Z3760,(R Z7128 u99 99),(R Z323 u8 8)⟩,⟨Z1029,(R Z4454 u56 56),Z1029,Z1029⟩,⟨(R u101 Z1941 101),Z5110,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2824,(R (R (R Z6414 u21 21) u85 85) u99 99),Z2824,Z2824⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),(R Z4002 u8 8),Z7383,(R (R Z589 u10 10) u44 44)⟩,⟨Z1239,(R Z4636 u56 56),Z1239,Z1239⟩,⟨(R u108 Z2261 108),Z5321,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 Z2981 121),Z6717,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z731,Z4156,(R Z7533 u99 99),Z731⟩,⟨(R u27 Z1403 27),(R Z4775 u8 8),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2425,Z5700,Z2425,Z2425⟩,⟨Z3267,(R (R Z6848 u99 99) u104 104),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3589,(R (R Z7008 u99 99) u128 128),(R u74 (R u65 Z70 65) 74)⟩,⟨Z898,Z4340,(R (R Z7747 u104 104) u128 128),Z898⟩,⟨(R u37 (R u1 Z1666 1) 37),Z4940,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u116 Z2686 116),(R Z6136 u99 99),(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨Z390,Z3816,Z7160,Z390⟩,⟨(R u94 Z1135 94),Z4494,(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z5159,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨Z2857,Z6454,Z2857,Z2857⟩⟩,⟨⟨(R u108 Z609 108),(R (R Z4034 u8 8) u56 56),(R (R Z7421 u21 21) u85 85),(R u108 Z609 108)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4668,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2304 101),(R Z5414 u56 56),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u116 (R u108 Z3092 108) 116),Z6764,(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨Z761,Z4190,(R Z7565 u128 128),Z761⟩,⟨(R u94 Z1483 94),(R Z4805 u8 8),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2449,Z5829,Z2449,Z2449⟩,⟨Z3339,(R Z6877 u128 128),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3645,(R Z7059 u99 99),(R Z162 u8 8)⟩,⟨Z933,Z4374,(R (R Z7786 u99 99) u128 128),Z933⟩,⟨(R u36 Z1775 36),Z5034,(R u36 Z1775 36),(R u36 Z1775 36)⟩,⟨(R u101 Z2732 101),Z6288,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u65 Z443 65),Z3863,(R (R Z7320 u21 21) u85 85),(R u65 Z443 65)⟩,⟨(R Z1174 u21 21),Z4534,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u108 (R u74 Z2147 74) 108),Z5190,(R u108 (R u74 Z2147 74) 108),(R u108 (R u74 Z2147 74) 108)⟩,⟨(R u121 Z2930 121),(R (R Z6570 u99 99) u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z673,Z4068,(R Z7463 u104 104),Z673⟩,⟨(R u94 Z1351 94),Z4700,(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨(R Z2350 u38 38),Z5487,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3155,(R Z6792 u128 128),Z3155,Z3155⟩⟩,⟨⟨Z783,Z4226,(R (R (R Z7599 u21 21) u85 85) u99 99),Z783⟩,⟨(R u94 Z1541 94),(R Z4847 u8 8),(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨(R u121 Z2519 121),Z5974,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3433,(R Z6924 u104 104),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3491,(R Z6951 u104 104),(R u65 Z20 65)⟩,⟨Z812,Z4268,(R Z7644 u104 104),Z812⟩,⟨(R u27 Z1572 27),(R Z4891 u8 8),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u116 Z2578 116),Z6038,(R u116 Z2578 116),(R u116 Z2578 116)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3722,(R (R (R Z7098 u21 21) u85 85) u99 99),(R (R Z271 u8 8) u38 38)⟩,⟨Z1001,Z4422,Z1001,Z1001⟩,⟨(R u101 Z1897 101),Z5090,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2794,(R Z6371 u104 104),Z2794,Z2794⟩⟩,⟨⟨(R u91 Z544 91),(R Z3978 u8 8),(R Z7361 u128 128),(R u91 Z544 91)⟩,⟨(R (R Z1224 u8 8) u56 56),Z4610,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R Z2195 u44 44),Z5252,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u57 Z2953 57),(R Z6623 u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u94 Z711 94),Z4116,(R Z7503 u99 99),(R u94 Z711 94)⟩,⟨(R u91 Z1391 91),(R Z4752 u8 8),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2401,Z5592,Z2401,Z2401⟩,⟨Z3233,(R Z6820 u99 99),Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3563,Z6980,(R u1 Z36 1)⟩,⟨Z829,Z4304,Z7676,Z829⟩,⟨(R Z1627 u30 30),Z4910,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R Z2619 u52 52),Z6080,(R Z2619 u52 52),(R Z2619 u52 52)⟩⟩,⟨⟨Z335,Z3776,Z7134,Z335⟩,⟨(R u116 Z1033 116),Z4464,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u37 Z1960 37),Z5114,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R Z2831 u56 56),(R (R (R Z6419 u21 21) u85 85) u104 104),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u74 Z593 74),(R Z4014 u8 8),Z7401,(R u74 Z593 74)⟩,⟨Z1243,Z4644,Z1243,Z1243⟩,⟨(R u108 (R Z2270 u100 100) 108),Z5340,(R u108 (R Z2270 u100 100) 108),(R u108 (R Z2270 u100 100) 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z6722 u99 99),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z744,Z4164,(R (R Z7538 u99 99) u128 128),Z744⟩,⟨(R u91 Z1423 91),(R Z4781 u8 8),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2430,(R Z5747 u56 56),Z2430,Z2430⟩,⟨Z3274,(R Z6854 u99 99),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3595,(R Z7014 u104 104),(R u1 Z92 1)⟩,⟨Z905,Z4348,(R Z7758 u128 128),Z905⟩,⟨(R u101 (R u65 Z1704 65) 101),Z4979,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u116 Z2695 116),Z6238,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨Z400,Z3823,(R (R Z7294 u21 21) u85 85),Z400⟩,⟨(R u94 Z1139 94),Z4504,(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨(R u121 Z2106 121),Z5167,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u116 Z2892 116),Z6488,(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨Z621,(R Z4042 u8 8),(R Z7426 u104 104),Z621⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4676,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2313 101),Z5452,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z3111 57),(R Z6770 u99 99),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z768,Z4198,(R (R Z7572 u21 21) u85 85),Z768⟩,⟨(R u94 Z1529 94),(R (R Z4809 u8 8) u56 56),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R Z2457 u44 44),(R Z5847 u56 56),(R Z2457 u44 44),(R Z2457 u44 44)⟩,⟨Z3373,(R (R Z6888 u21 21) u85 85),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z188,Z3663,Z7072,Z188⟩,⟨(R u27 Z941 27),Z4388,(R Z7794 u99 99),(R u27 Z941 27)⟩,⟨(R u36 Z1825 36),Z5060,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2753,(R (R Z6300 u21 21) u85 85),Z2753,Z2753⟩⟩,⟨⟨(R u74 Z497 74),Z3873,(R (R Z7326 u21 21) u85 85),(R u74 Z497 74)⟩,⟨Z1183,Z4542,Z1183,Z1183⟩,⟨(R u108 Z2154 108),(R Z5204 u56 56),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u121 Z2935 121),(R Z6579 u99 99),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R Z692 u10 10) u30 30),Z4076,Z7474,(R (R Z692 u10 10) u30 30)⟩,⟨(R u27 Z1365 27),Z4708,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2367,Z5493,Z2367,Z2367⟩,⟨Z3175,(R Z6797 u99 99),Z3175,Z3175⟩⟩,⟨⟨Z790,Z4234,(R (R (R (R Z7604 u21 21) u85 85) u99 99) u128 128),Z790⟩,⟨(R u94 Z1545 94),(R Z4856 u8 8),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨Z2537,Z5982,Z2537,Z2537⟩,⟨Z3439,Z6930,Z3439,Z3439⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3451,Z6936,(R u1 Z5 1)⟩,⟨Z800,Z4246,(R (R (R (R Z7611 u21 21) u85 85) u104 104) u128 128),Z800⟩,⟨(R u94 Z1550 94),(R Z4873 u8 8),(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨Z2559,(R Z5994 u99 99),Z2559,Z2559⟩⟩,⟨⟨(R Z193 u100 100),Z3690,(R (R Z7082 u21 21) u85 85),(R Z193 u100 100)⟩,⟨(R u91 Z970 91),Z4398,(R Z7806 u104 104),(R u91 Z970 91)⟩,⟨(R u37 Z1880 37),Z5072,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R (R Z2774 u38 38) u56 56),(R Z6316 u99 99),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R u74 Z506 74),Z3879,(R Z7334 u99 99),(R u74 Z506 74)⟩,⟨(R Z1196 u85 85),Z4552,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u108 (R u74 Z2159 74) 108),Z5219,(R u108 (R u74 Z2159 74) 108),(R u108 (R u74 Z2159 74) 108)⟩,⟨(R u121 Z2942 121),(R Z6594 u99 99),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u94 Z700 94),Z4090,Z7486,(R u94 Z700 94)⟩,⟨(R u91 Z1379 91),(R Z4718 u56 56),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2378,Z5507,Z2378,Z2378⟩,⟨(R u94 Z3193 94),(R Z6805 u128 128),(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3512,(R (R (R Z6962 u21 21) u85 85) u99 99),(R u65 Z25 65)⟩,⟨Z817,Z4282,(R (R Z7652 u99 99) u104 104),Z817⟩,⟨(R u91 Z1590 91),(R (R Z4898 u8 8) u56 56),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u116 Z2583 116),(R (R Z6050 u21 21) u85 85),(R u116 Z2583 116),(R u116 Z2583 116)⟩⟩,⟨⟨Z294,Z3749,(R (R (R Z7106 u21 21) u85 85) u128 128),Z294⟩,⟨Z1018,Z4436,Z1018,Z1018⟩,⟨(R u101 Z1903 101),Z5099,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2801,(R Z6400 u128 128),Z2801,Z2801⟩⟩,⟨⟨(R u91 Z557 91),(R Z3988 u8 8),(R Z7368 u99 99),(R u91 Z557 91)⟩,⟨Z1231,Z4620,Z1231,Z1231⟩,⟨(R Z2222 u99 99),Z5289,(R Z2222 u99 99),(R Z2222 u99 99)⟩,⟨(R u121 Z2974 121),Z6666,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u94 (R u74 Z716 74) 94),Z4126,(R Z7522 u99 99),(R u94 (R u74 Z716 74) 94)⟩,⟨(R u27 Z1396 27),(R Z4762 u8 8),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2411,Z5636,Z2411,Z2411⟩,⟨Z3257,(R Z6839 u99 99),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3570,Z6998,(R u74 (R u65 Z63 65) 74)⟩,⟨(R u65 Z872 65),Z4314,(R Z7738 u99 99),(R u65 Z872 65)⟩,⟨Z1640,Z4919,Z1640,Z1640⟩,⟨(R u116 Z2674 116),(R Z6098 u128 128),(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z352,Z3789,(R Z7140 u99 99),Z352⟩,⟨Z1107,Z4478,Z1107,Z1107⟩,⟨(R u37 Z1971 37),Z5133,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2840,(R (R Z6430 u21 21) u85 85),Z2840,Z2840⟩⟩,⟨⟨(R u74 Z602 74),(R Z4023 u8 8),(R (R Z7411 u21 21) u85 85),(R u74 Z602 74)⟩,⟨Z1248,Z4654,Z1248,Z1248⟩,⟨(R u108 (R Z2275 u100 100) 108),(R Z5369 u56 56),(R u108 (R Z2275 u100 100) 108),(R u108 (R Z2275 u100 100) 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6729,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z753,(R Z4176 u56 56),(R (R Z7545 u104 104) u128 128),Z753⟩,⟨(R u91 Z1429 91),(R Z4791 u8 8),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2435,Z5799,Z2435,Z2435⟩,⟨(R Z3288 u56 56),(R Z6861 u104 104),(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3616,(R Z7026 u128 128),(R u65 Z116 65)⟩,⟨Z920,Z4360,(R (R Z7771 u99 99) u104 104),Z920⟩,⟨(R Z1759 u100 100),Z4994,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2700,(R Z6260 u99 99),Z2700,Z2700⟩⟩,⟨⟨(R Z405 u104 104),Z3837,Z7308,(R Z405 u104 104)⟩,⟨Z1154,Z4520,Z1154,Z1154⟩,⟨Z2134,(R Z5174 u56 56),Z2134,Z2134⟩,⟨(R u57 Z2917 57),Z6548,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z648,Z4052,Z7448,Z648⟩,⟨(R Z1329 u30 30),Z4686,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨Z2325,Z5473,Z2325,Z2325⟩,⟨(R u121 Z3136 121),Z6781,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z774,Z4208,(R (R (R Z7589 u21 21) u85 85) u104 104),Z774⟩,⟨(R u94 Z1534 94),(R (R Z4822 u8 8) u56 56),(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨(R u108 Z2468 108),(R Z5870 u56 56),(R u108 Z2468 108),(R u108 Z2468 108)⟩,⟨Z3382,Z6896,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3463,Z6943,(R u1 Z9 1)⟩,⟨Z804,Z4254,(R (R (R Z7622 u21 21) u85 85) u128 128),Z804⟩,⟨(R u27 Z1558 27),(R Z4881 u8 8),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2565 u52 52),Z6006,(R Z2565 u52 52),(R Z2565 u52 52)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3707,(R Z7087 u104 104),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u91 Z979 91),(R Z4406 u56 56),(R (R Z7811 u104 104) u128 128),(R u91 Z979 91)⟩,⟨(R u101 Z1890 101),Z5076,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R (R Z2779 u38 38) u56 56),(R (R Z6350 u21 21) u85 85),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R u74 Z510 74),Z3883,Z7340,(R u74 Z510 74)⟩,⟨(R Z1200 u85 85),Z4596,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u74 Z2163 74),(R Z5231 u56 56),(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨Z2946,(R Z6606 u104 104),Z2946,Z2946⟩⟩,⟨⟨(R u74 Z704 74),Z4100,(R (R (R Z7493 u21 21) u85 85) u104 104),(R u74 Z704 74)⟩,⟨(R u91 Z1383 91),Z4726,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2382,Z5552,Z2382,Z2382⟩,⟨(R u94 Z3203 94),(R (R (R Z6810 u21 21) u85 85) u104 104),(R u94 Z3203 94),(R u94 Z3203 94)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3538,(R (R Z6968 u21 21) u85 85),(R u65 Z29 65)⟩,⟨Z821,Z4290,(R Z7658 u99 99),Z821⟩,⟨(R u91 Z1597 91),(R Z4902 u8 8),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2587,(R Z6065 u99 99),Z2587,Z2587⟩⟩,⟨⟨Z298,Z3756,Z7112,Z298⟩,⟨(R u116 Z1025 116),Z4446,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u101 Z1938 101),Z5103,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2805,(R (R Z6411 u21 21) u85 85),Z2805,Z2805⟩⟩,⟨⟨(R Z586 u10 10),(R Z3996 u8 8),(R Z7374 u104 104),(R Z586 u10 10)⟩,⟨Z1235,Z4628,Z1235,Z1235⟩,⟨(R u108 Z2255 108),(R Z5309 u56 56),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z2978 121),(R Z6688 u128 128),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z726,Z4146,Z7528,Z726⟩,⟨(R u27 Z1400 27),(R Z4768 u8 8),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2418,Z5693,Z2418,Z2418⟩,⟨(R Z3262 u128 128),Z6845,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3577,(R Z7004 u99 99),(R u65 Z67 65)⟩,⟨Z892,Z4326,(R Z7743 u104 104),Z892⟩,⟨Z1649,Z4925,Z1649,Z1649⟩,⟨(R u116 Z2680 116),(R (R Z6118 u21 21) u85 85),(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨Z384,Z3811,(R Z7150 u104 104),Z384⟩,⟨(R u94 Z1132 94),Z4488,(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨(R u101 Z1998 101),Z5137,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2854,(R (R (R Z6445 u21 21) u85 85) u128 128),Z2854,Z2854⟩⟩,⟨⟨(R u108 (R u74 Z606 74) 108),(R Z4030 u8 8),(R (R Z7417 u21 21) u85 85),(R u108 (R u74 Z606 74) 108)⟩,⟨Z1252,Z4662,Z1252,Z1252⟩,⟨(R u37 Z2285 37),Z5401,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R Z3074 u52 52),(R (R Z6735 u21 21) u85 85),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z758,Z4184,Z7559,Z758⟩,⟨(R (R Z1469 u21 21) u30 30),(R Z4799 u8 8),(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,⟨Z2443,Z5814,Z2443,Z2443⟩,⟨Z3333,Z6872,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3635,(R (R Z7055 u21 21) u85 85),(R Z139 u99 99)⟩,⟨Z930,Z4368,(R Z7782 u99 99),Z930⟩,⟨Z1763,Z4999,Z1763,Z1763⟩,⟨(R u37 Z2712 37),Z6276,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3860,Z7314,(R u74 (R u65 Z434 65) 74)⟩,⟨(R Z1169 u21 21),Z4528,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R (R Z2143 u10 10) u44 44),(R Z5187 u56 56),(R (R Z2143 u10 10) u44 44),(R (R Z2143 u10 10) u44 44)⟩,⟨(R u57 Z2926 57),Z6560,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z669,Z4062,(R Z7455 u99 99),Z669⟩,⟨(R u94 Z1344 94),(R Z4694 u56 56),(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨Z2342,Z5480,Z2342,Z2342⟩,⟨(R u121 Z3143 121),Z6788,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z778,Z4220,(R (R Z7595 u21 21) u85 85),Z778⟩,⟨(R u94 Z1538 94),(R Z4843 u8 8),(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R u57 Z2490 57),Z5966,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3388,Z6920,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3472,Z6947,(R u1 Z16 1)⟩,⟨Z809,Z4262,(R (R (R Z7631 u21 21) u85 85) u128 128),Z809⟩,⟨(R u27 Z1565 27),(R Z4886 u8 8),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2573,Z6022,Z2573,Z2573⟩⟩,⟨⟨Z247,Z3718,(R Z7094 u128 128),Z247⟩,⟨Z989,Z4414,Z7835,Z989⟩,⟨(R u101 Z1894 101),Z5085,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2790,(R Z6366 u99 99),Z2790,Z2790⟩⟩,⟨⟨(R u27 Z522 27),Z3951,Z7356,(R u27 Z522 27)⟩,⟨Z1206,Z4604,Z1206,Z1206⟩,⟨(R Z2191 u44 44),Z5242,(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨(R u57 Z2950 57),(R Z6620 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u74 Z708 74),Z4110,(R (R Z7499 u21 21) u85 85),(R u74 Z708 74)⟩,⟨(R u91 Z1388 91),(R Z4736 u8 8),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2389,(R Z5582 u56 56),Z2389,Z2389⟩,⟨Z3219,(R (R Z6816 u21 21) u85 85),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3546,(R Z6973 u99 99),(R u65 Z33 65)⟩,⟨Z825,(R Z4298 u56 56),(R Z7665 u104 104),Z825⟩,⟨Z1616,Z4907,Z1616,Z1616⟩,⟨(R Z2615 u52 52),(R Z6072 u104 104),(R Z2615 u52 52),(R Z2615 u52 52)⟩⟩,⟨⟨(R Z324 u8 8),Z3763,(R Z7129 u104 104),(R Z324 u8 8)⟩,⟨(R u116 Z1030 116),(R Z4456 u56 56),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R Z1957 u104 104),(R Z5111 u56 56),(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨(R Z2827 u56 56),(R (R (R Z6416 u21 21) u85 85) u99 99),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4004 u8 8),Z7386,(R Z590 u44 44)⟩,⟨Z1240,Z4638,Z1240,Z1240⟩,⟨(R u108 Z2262 108),(R Z5323 u56 56),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z2982 121),(R (R Z6718 u21 21) u85 85),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z733,Z4158,(R Z7534 u99 99),Z733⟩,⟨(R u27 Z1404 27),(R Z4776 u8 8),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2427,Z5705,Z2427,Z2427⟩,⟨Z3268,(R Z6850 u99 99),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3591,(R Z7010 u104 104),(R u65 Z71 65)⟩,⟨Z901,Z4342,Z7754,Z901⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z4948 u56 56),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u116 Z2688 116),Z6146,(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨Z391,Z3817,(R Z7162 u128 128),Z391⟩,⟨(R u94 Z1136 94),(R Z4498 u56 56),(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨(R u57 Z2067 57),(R Z5161 u56 56),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2858,Z6456,Z2858,Z2858⟩⟩,⟨⟨(R u108 Z610 108),(R (R Z4036 u8 8) u56 56),(R (R (R Z7422 u21 21) u85 85) u128 128),(R u108 Z610 108)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4670,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2307 101),Z5445,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u116 (R u108 Z3098 108) 116),Z6765,(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨Z763,Z4192,(R (R Z7568 u21 21) u85 85),Z763⟩,⟨(R Z1499 u85 85),(R Z4806 u8 8),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2450,Z5841,Z2450,Z2450⟩,⟨Z3341,Z6881,Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z172,Z3658,(R Z7060 u104 104),Z172⟩,⟨Z934,Z4376,(R Z7788 u99 99),Z934⟩,⟨Z1791,(R Z5038 u56 56),Z1791,Z1791⟩,⟨(R u101 Z2734 101),Z6294,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u65 Z447 65),Z3864,(R (R Z7322 u21 21) u85 85),(R u65 Z447 65)⟩,⟨Z1180,Z4536,Z1180,Z1180⟩,⟨Z2148,Z5192,Z2148,Z2148⟩,⟨(R u121 Z2931 121),(R (R Z6572 u99 99) u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z675,Z4070,(R Z7465 u104 104),Z675⟩,⟨(R u94 (R u74 Z1352 74) 94),Z4702,(R u94 (R u74 Z1352 74) 94),(R u94 (R u74 Z1352 74) 94)⟩,⟨(R Z2351 u38 38),(R Z5490 u56 56),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3158,(R (R Z6793 u21 21) u85 85),Z3158,Z3158⟩⟩,⟨⟨Z784,Z4228,(R (R (R Z7600 u21 21) u85 85) u99 99),Z784⟩,⟨(R u94 Z1542 94),(R Z4848 u8 8),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u121 Z2523 121),Z5976,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3434,Z6926,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3495,Z6953,(R u65 Z21 65)⟩,⟨Z813,Z4270,Z7646,Z813⟩,⟨(R u91 Z1580 91),(R Z4892 u8 8),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u116 Z2579 116),Z6040,(R u116 Z2579 116),(R u116 Z2579 116)⟩⟩,⟨⟨(R Z272 u38 38),Z3742,(R (R (R Z7099 u21 21) u85 85) u104 104),(R Z272 u38 38)⟩,⟨(R Z1011 u52 52),Z4424,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u101 Z1898 101),Z5093,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2795,(R Z6372 u104 104),Z2795,Z2795⟩⟩,⟨⟨(R u91 Z546 91),(R Z3980 u8 8),(R (R Z7362 u99 99) u104 104),(R u91 Z546 91)⟩,⟨(R (R Z1225 u8 8) u56 56),Z4612,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u108 Z2197 108),Z5253,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 Z2954 57),(R Z6624 u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z712,Z4118,(R Z7504 u104 104),Z712⟩,⟨(R u91 Z1392 91),(R Z4753 u8 8),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2403,Z5593,Z2403,Z2403⟩,⟨Z3234,(R Z6821 u104 104),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3564,(R Z6992 u99 99),(R u1 Z41 1)⟩,⟨Z830,Z4306,Z7680,Z830⟩,⟨(R Z1628 u30 30),Z4913,(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨(R u116 Z2621 116),Z6082,(R u116 Z2621 116),(R u116 Z2621 116)⟩⟩,⟨⟨Z347,Z3780,Z7135,Z347⟩,⟨(R u116 Z1034 116),Z4466,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u37 Z1961 37),Z5115,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2834,(R (R (R Z6420 u21 21) u85 85) u104 104),Z2834,Z2834⟩⟩,⟨⟨(R u108 (R u74 Z595 74) 108),(R Z4016 u8 8),(R Z7402 u99 99),(R u108 (R u74 Z595 74) 108)⟩,⟨Z1244,Z4646,Z1244,Z1244⟩,⟨(R u108 (R Z2271 u100 100) 108),Z5341,(R u108 (R Z2271 u100 100) 108),(R u108 (R Z2271 u100 100) 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z6723 u104 104),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z747,Z4166,(R Z7540 u104 104),Z747⟩,⟨(R u91 Z1425 91),(R Z4782 u8 8),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2431,(R Z5748 u56 56),Z2431,Z2431⟩,⟨Z3276,(R (R Z6855 u99 99) u128 128),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3596,(R (R Z7015 u104 104) u128 128),(R u1 Z99 1)⟩,⟨Z906,Z4352,Z7761,Z906⟩,⟨Z1712,Z4983,Z1712,Z1712⟩,⟨(R u116 (R Z2696 u100 100) 116),(R (R Z6242 u21 21) u85 85),(R u116 (R Z2696 u100 100) 116),(R u116 (R Z2696 u100 100) 116)⟩⟩,⟨⟨(R Z401 u104 104),Z3824,Z7297,(R Z401 u104 104)⟩,⟨Z1140,Z4506,Z1140,Z1140⟩,⟨(R u121 Z2109 121),(R Z5168 u56 56),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u116 Z2898 116),(R Z6534 u99 99),(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨Z630,(R Z4044 u8 8),Z7428,Z630⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4678 u56 56),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2316 101),Z5453,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z3112 57),(R Z6771 u104 104),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z770,Z4199,(R (R Z7573 u21 21) u85 85),Z770⟩,⟨(R u94 Z1530 94),(R Z4810 u8 8),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R Z2458 u44 44),(R Z5848 u56 56),(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨Z3375,Z6889,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3666,(R Z7073 u99 99),(R Z189 u100 100)⟩,⟨(R u27 Z945 27),Z4390,(R (R Z7795 u99 99) u128 128),(R u27 Z945 27)⟩,⟨(R u36 Z1831 36),Z5061,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2758,Z6301,Z2758,Z2758⟩⟩,⟨⟨(R u74 Z498 74),Z3874,(R (R Z7327 u21 21) u85 85),(R u74 Z498 74)⟩,⟨Z1184,Z4544,Z1184,Z1184⟩,⟨(R u108 Z2155 108),Z5213,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2936 121),(R Z6580 u99 99),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R Z694 u10 10) u30 30),Z4078,Z7477,(R (R Z694 u10 10) u30 30)⟩,⟨(R u27 Z1369 27),(R Z4710 u56 56),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2371,(R Z5503 u56 56),Z2371,Z2371⟩,⟨(R Z3180 u30 30),(R Z6798 u104 104),(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩,⟨⟨Z793,(R Z4238 u56 56),(R (R (R Z7606 u21 21) u85 85) u104 104),Z793⟩,⟨(R u94 Z1546 94),(R Z4857 u8 8),(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨Z2541,Z5989,Z2541,Z2541⟩,⟨Z3441,(R Z6931 u128 128),Z3441,Z3441⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3452,(R Z6937 u99 99),(R u1 Z6 1)⟩,⟨(R Z801 u8 8),Z4248,(R (R Z7618 u21 21) u85 85),(R Z801 u8 8)⟩,⟨(R u94 Z1551 94),(R Z4874 u8 8),(R u94 Z1551 94),(R u94 Z1551 94)⟩,⟨Z2560,(R Z5996 u99 99),Z2560,Z2560⟩⟩,⟨⟨Z194,Z3692,Z7083,Z194⟩,⟨(R u91 Z971 91),Z4400,(R (R Z7807 u104 104) u128 128),(R u91 Z971 91)⟩,⟨(R u37 Z1885 37),Z5073,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R (R Z2776 u38 38) u56 56),(R Z6320 u104 104),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R u74 Z507 74),Z3880,(R Z7335 u104 104),(R u74 Z507 74)⟩,⟨(R Z1197 u85 85),Z4590,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2160,Z5220,Z2160,Z2160⟩,⟨(R u121 Z2943 121),(R (R Z6598 u99 99) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z701,Z4094,(R (R Z7489 u21 21) u85 85),Z701⟩,⟨(R u91 Z1380 91),(R Z4720 u56 56),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2379,Z5508,Z2379,Z2379⟩,⟨(R u94 Z3194 94),(R (R Z6806 u21 21) u85 85),(R u94 Z3194 94),(R u94 Z3194 94)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3514,(R (R (R Z6963 u21 21) u85 85) u104 104),(R u65 Z26 65)⟩,⟨Z818,Z4284,(R Z7654 u99 99),Z818⟩,⟨(R u91 Z1591 91),(R (R Z4899 u8 8) u56 56),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2584,(R (R Z6052 u21 21) u85 85),Z2584,Z2584⟩⟩,⟨⟨Z295,Z3750,Z7108,Z295⟩,⟨(R u116 Z1019 116),Z4438,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u101 Z1904 101),Z5100,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2802,(R (R Z6402 u21 21) u85 85),Z2802,Z2802⟩⟩,⟨⟨(R u91 Z558 91),(R Z3990 u8 8),(R (R Z7369 u99 99) u128 128),(R u91 Z558 91)⟩,⟨Z1232,Z4622,Z1232,Z1232⟩,⟨(R u108 Z2250 108),Z5290,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z2975 121),Z6668,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u94 Z717 94),Z4128,(R Z7523 u104 104),(R u94 Z717 94)⟩,⟨(R u27 Z1397 27),(R (R Z4764 u8 8) u56 56),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2414,Z5684,Z2414,Z2414⟩,⟨(R Z3258 u128 128),(R Z6840 u104 104),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3572,Z6999,(R u65 Z64 65)⟩,⟨(R Z878 u85 85),Z4316,(R Z7739 u99 99),(R Z878 u85 85)⟩,⟨(R u94 Z1643 94),Z4921,(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨(R u116 Z2675 116),(R Z6100 u128 128),(R u116 Z2675 116),(R u116 Z2675 116)⟩⟩,⟨⟨Z380,Z3791,(R Z7142 u99 99),Z380⟩,⟨Z1108,Z4480,Z1108,Z1108⟩,⟨(R u37 Z1972 37),(R Z5134 u56 56),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2841,(R (R Z6438 u21 21) u85 85),Z2841,Z2841⟩⟩,⟨⟨(R u74 Z603 74),(R Z4024 u8 8),(R (R Z7413 u21 21) u85 85),(R u74 Z603 74)⟩,⟨Z1249,Z4656,Z1249,Z1249⟩,⟨Z2276,Z5383,Z2276,Z2276⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z6730 u128 128),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z754,Z4178,Z7552,Z754⟩,⟨Z1446,(R Z4794 u8 8),Z1446,Z1446⟩,⟨Z2437,Z5800,Z2437,Z2437⟩,⟨Z3317,(R (R Z6862 u104 104) u128 128),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3619,Z7029,(R u65 Z117 65)⟩,⟨Z922,Z4362,(R (R Z7773 u99 99) u104 104),Z922⟩,⟨(R Z1760 u100 100),Z4995,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u37 Z2703 37),(R Z6264 u104 104),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z406,Z3854,Z7310,Z406⟩,⟨Z1156,Z4522,Z1156,Z1156⟩,⟨(R Z2138 u44 44),Z5177,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u57 Z2923 57),Z6550,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z665,Z4054,Z7450,Z665⟩,⟨(R (R Z1330 u10 10) u30 30),Z4688,(R (R Z1330 u10 10) u30 30),(R (R Z1330 u10 10) u30 30)⟩,⟨Z2329,Z5474,Z2329,Z2329⟩,⟨(R u121 Z3137 121),(R Z6784 u99 99),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z775,Z4210,(R (R Z7591 u21 21) u85 85),Z775⟩,⟨(R u94 Z1535 94),(R Z4823 u8 8),(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R u108 Z2474 108),(R Z5871 u56 56),(R u108 Z2474 108),(R u108 Z2474 108)⟩,⟨Z3384,Z6899,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3465,Z6944,(R u1 Z10 1)⟩,⟨Z805,Z4256,(R (R Z7625 u21 21) u85 85),Z805⟩,⟨(R u27 Z1559 27),(R Z4882 u8 8),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u116 Z2568 116),Z6008,(R u116 Z2568 116),(R u116 Z2568 116)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3708,Z7089,(R u101 (R u65 Z227 65) 101)⟩,⟨(R u91 Z980 91),(R Z4408 u56 56),(R Z7815 u104 104),(R u91 Z980 91)⟩,⟨(R u101 Z1891 101),Z5079,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2780,Z6355,Z2780,Z2780⟩⟩,⟨⟨(R u74 Z511 74),Z3886,Z7341,(R u74 Z511 74)⟩,⟨Z1201,Z4598,Z1201,Z1201⟩,⟨Z2170,Z5235,Z2170,Z2170⟩,⟨(R u57 Z2947 57),(R Z6607 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u94 Z705 94),Z4102,(R (R Z7495 u21 21) u85 85),(R u94 Z705 94)⟩,⟨(R u91 Z1384 91),Z4728,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2385,Z5557,Z2385,Z2385⟩,⟨(R u94 Z3204 94),(R (R Z6812 u21 21) u85 85),(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3539,(R (R Z6969 u21 21) u85 85),(R u65 Z30 65)⟩,⟨Z822,Z4292,(R Z7661 u104 104),Z822⟩,⟨(R u91 Z1598 91),(R Z4903 u8 8),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2592,(R Z6066 u99 99),Z2592,Z2592⟩⟩,⟨⟨Z300,Z3757,Z7113,Z300⟩,⟨Z1027,Z4448,Z1027,Z1027⟩,⟨(R u101 Z1939 101),Z5106,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2806,(R (R Z6412 u21 21) u85 85),Z2806,Z2806⟩⟩,⟨⟨(R (R Z587 u10 10) u44 44),(R Z3998 u8 8),(R Z7375 u104 104),(R (R Z587 u10 10) u44 44)⟩,⟨Z1236,Z4630,Z1236,Z1236⟩,⟨(R u108 Z2256 108),Z5315,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 Z2979 121),Z6713,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z728,Z4148,(R Z7530 u128 128),Z728⟩,⟨(R u27 Z1401 27),(R Z4769 u8 8),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2420,Z5696,Z2420,Z2420⟩,⟨Z3263,Z6846,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3578,(R Z7006 u99 99),(R u65 Z68 65)⟩,⟨Z894,Z4328,(R Z7745 u104 104),Z894⟩,⟨(R Z1657 u128 128),Z4934,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u116 Z2682 116),Z6130,(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨Z385,Z3813,(R (R Z7151 u104 104) u128 128),Z385⟩,⟨Z1133,Z4490,Z1133,Z1133⟩,⟨(R u101 Z1999 101),Z5141,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2855,(R (R (R Z6446 u21 21) u85 85) u128 128),Z2855,Z2855⟩⟩,⟨⟨(R u108 (R u74 Z607 74) 108),(R Z4032 u8 8),(R (R Z7418 u21 21) u85 85),(R u108 (R u74 Z607 74) 108)⟩,⟨Z1253,Z4664,Z1253,Z1253⟩,⟨(R u37 Z2287 37),(R Z5412 u56 56),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R (R Z3076 u44 44) u52 52),(R Z6740 u104 104),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨Z759,Z4186,(R Z7560 u128 128),Z759⟩,⟨(R Z1470 u30 30),(R Z4801 u8 8),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2444,(R Z5819 u56 56),Z2444,Z2444⟩,⟨Z3335,(R Z6873 u128 128),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z141,Z3641,Z7056,Z141⟩,⟨Z931,Z4370,(R Z7784 u99 99),Z931⟩,⟨(R u36 Z1771 36),Z5000,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u37 Z2714 37),Z6282,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3861,Z7317,(R u74 (R u65 Z437 65) 74)⟩,⟨(R Z1170 u21 21),Z4530,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u108 Z2144 108),(R Z5188 u56 56),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u57 Z2928 57),Z6564,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z670,Z4064,(R Z7456 u99 99),Z670⟩,⟨(R u94 (R u74 Z1345 74) 94),(R Z4696 u56 56),(R u94 (R u74 Z1345 74) 94),(R u94 (R u74 Z1345 74) 94)⟩,⟨Z2345,Z5481,Z2345,Z2345⟩,⟨(R u121 Z3144 121),Z6790,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z780,Z4222,(R (R (R Z7596 u21 21) u85 85) u128 128),Z780⟩,⟨(R u94 Z1539 94),(R (R Z4845 u8 8) u56 56),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R u57 Z2499 57),Z5969,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3390,Z6922,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3475,Z6949,(R u1 Z18 1)⟩,⟨Z810,Z4264,(R (R (R Z7632 u21 21) u85 85) u128 128),Z810⟩,⟨(R u27 Z1566 27),(R Z4887 u8 8),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2574,Z6024,Z2574,Z2574⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3719,(R (R Z7095 u21 21) u85 85),(R (R Z269 u8 8) u38 38)⟩,⟨Z990,Z4416,(R Z7836 u128 128),Z990⟩,⟨(R u101 Z1895 101),Z5086,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2791,(R Z6369 u104 104),Z2791,Z2791⟩⟩,⟨⟨(R u27 Z531 27),(R Z3974 u8 8),Z7357,(R u27 Z531 27)⟩,⟨Z1212,(R Z4606 u56 56),Z1212,Z1212⟩,⟨(R Z2193 u44 44),Z5245,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 Z2951 57),(R Z6621 u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u94 (R u74 Z709 74) 94),Z4112,(R (R (R Z7500 u21 21) u85 85) u128 128),(R u94 (R u74 Z709 74) 94)⟩,⟨(R u91 Z1389 91),(R (R Z4747 u8 8) u56 56),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2392,Z5590,Z2392,Z2392⟩,⟨Z3220,(R (R (R Z6817 u21 21) u85 85) u128 128),Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3550,(R Z6974 u104 104),(R u65 Z34 65)⟩,⟨Z826,(R Z4300 u56 56),Z7673,Z826⟩,⟨Z1625,Z4908,Z1625,Z1625⟩,⟨(R Z2616 u52 52),Z6077,(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨Z331,Z3764,Z7131,Z331⟩,⟨(R u116 Z1031 116),Z4460,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1958,Z5112,Z1958,Z1958⟩,⟨(R Z2829 u56 56),(R (R (R Z6417 u21 21) u85 85) u104 104),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R (R Z591 u10 10) u44 44),(R Z4006 u8 8),(R (R Z7398 u21 21) u85 85),(R (R Z591 u10 10) u44 44)⟩,⟨Z1241,Z4640,Z1241,Z1241⟩,⟨(R u108 Z2265 108),Z5325,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z2998,Z6719,Z2998,Z2998⟩⟩,⟨⟨Z739,Z4160,(R Z7536 u99 99),Z739⟩,⟨(R u91 Z1421 91),(R Z4777 u8 8),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2428,(R Z5734 u56 56),Z2428,Z2428⟩,⟨Z3270,(R Z6851 u99 99),Z3270,Z3270⟩⟩⟩,⟨⟨⟨Z88,Z3593,(R Z7011 u104 104),Z88⟩,⟨Z903,Z4344,Z7756,Z903⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z4962 u56 56),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u116 Z2691 116),Z6158,(R u116 Z2691 116),(R u116 Z2691 116)⟩⟩,⟨⟨Z393,Z3818,Z7165,Z393⟩,⟨Z1137,(R Z4500 u56 56),Z1137,Z1137⟩,⟨(R u121 Z2093 121),Z5163,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u116 Z2886 116),(R Z6460 u99 99),(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R u108 Z611 108),(R Z4038 u8 8),Z7424,(R u108 Z611 108)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4672,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u101 Z2310 101),(R Z5450 u56 56),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3105,(R (R Z6766 u21 21) u85 85),Z3105,Z3105⟩⟩,⟨⟨Z764,Z4194,(R (R (R Z7569 u21 21) u85 85) u99 99),Z764⟩,⟨(R u94 Z1527 94),(R Z4807 u8 8),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨Z2451,(R Z5843 u56 56),Z2451,Z2451⟩,⟨Z3353,(R Z6882 u128 128),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z178,Z3660,(R (R Z7069 u21 21) u85 85),Z178⟩,⟨Z935,Z4378,(R Z7789 u99 99),Z935⟩,⟨(R u36 Z1819 36),(R Z5053 u56 56),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u101 Z2738 101),(R (R Z6297 u21 21) u85 85),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u65 Z450 65),Z3866,(R (R (R Z7323 u21 21) u85 85) u99 99),(R u65 Z450 65)⟩,⟨Z1181,(R Z4538 u56 56),Z1181,Z1181⟩,⟨(R u74 Z2150 74),Z5193,(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u121 Z2933 121),(R Z6577 u99 99),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z680,Z4072,(R Z7466 u104 104),Z680⟩,⟨(R u27 Z1363 27),Z4704,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R Z2353 u38 38),Z5491,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3160,Z6794,Z3160,Z3160⟩⟩,⟨⟨Z787,Z4230,(R (R (R Z7602 u21 21) u85 85) u99 99),Z787⟩,⟨(R u94 Z1543 94),(R Z4852 u8 8),(R u94 Z1543 94),(R u94 Z1543 94)⟩,⟨(R u121 Z2529 121),(R (R Z5978 u21 21) u85 85),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3436,Z6927,Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3508,(R Z6958 u128 128),(R u65 Z22 65)⟩,⟨Z814,Z4272,Z7647,Z814⟩,⟨(R u91 Z1584 91),(R (R Z4894 u8 8) u56 56),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u116 Z2580 116),Z6044,(R u116 Z2580 116),(R u116 Z2580 116)⟩⟩,⟨⟨Z285,Z3743,(R (R Z7101 u21 21) u85 85),Z285⟩,⟨(R Z1013 u52 52),Z4426,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u101 Z1899 101),Z5095,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2796,Z6378,Z2796,Z2796⟩⟩,⟨⟨(R u91 Z550 91),(R Z3982 u8 8),(R Z7364 u99 99),(R u91 Z550 91)⟩,⟨(R (R Z1227 u8 8) u56 56),Z4614,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u108 Z2200 108),Z5255,(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R u57 Z2955 57),(R (R Z6628 u104 104) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u94 Z713 94),Z4120,Z7506,(R u94 Z713 94)⟩,⟨(R u91 Z1393 91),(R Z4756 u8 8),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2404,Z5595,Z2404,Z2404⟩,⟨Z3237,Z6823,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3566,(R Z6993 u104 104),(R u1 Z42 1)⟩,⟨(R u1 Z833 1),Z4308,(R (R Z7733 u99 99) u104 104),(R u1 Z833 1)⟩,⟨(R Z1629 u30 30),Z4914,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u116 Z2624 116),Z6090,(R u116 Z2624 116),(R u116 Z2624 116)⟩⟩,⟨⟨Z348,Z3784,(R Z7136 u128 128),Z348⟩,⟨(R u116 Z1035 116),Z4468,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u37 Z1962 37),Z5125,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2836,(R (R Z6425 u21 21) u85 85),Z2836,Z2836⟩⟩,⟨⟨Z596,(R Z4018 u8 8),(R Z7403 u104 104),Z596⟩,⟨Z1245,Z4648,Z1245,Z1245⟩,⟨(R u108 Z2272 108),Z5357,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6725,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z749,Z4168,(R Z7541 u104 104),Z749⟩,⟨(R u91 Z1426 91),(R Z4783 u8 8),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2432,(R Z5749 u56 56),Z2432,Z2432⟩,⟨Z3277,(R Z6857 u104 104),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3613,Z7022,(R u1 Z100 1)⟩,⟨Z908,(R Z4354 u56 56),(R Z7762 u128 128),Z908⟩,⟨(R u36 Z1726 36),Z4988,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u116 (R Z2697 u100 100) 116),Z6254,(R u116 (R Z2697 u100 100) 116),(R u116 (R Z2697 u100 100) 116)⟩⟩,⟨⟨(R Z402 u104 104),Z3830,(R Z7298 u99 99),(R Z402 u104 104)⟩,⟨(R u94 Z1141 94),Z4508,(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨Z2112,Z5170,Z2112,Z2112⟩,⟨(R (R Z2909 u104 104) u128 128),(R Z6536 u99 99),(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨Z634,(R Z4046 u8 8),Z7431,Z634⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z4680 u56 56),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2317 101),Z5457,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z3117 57),Z6773,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z771,Z4200,(R (R Z7575 u21 21) u85 85),Z771⟩,⟨(R u94 Z1531 94),(R Z4811 u8 8),(R u94 Z1531 94),(R u94 Z1531 94)⟩,⟨(R Z2460 u44 44),(R Z5849 u56 56),(R Z2460 u44 44),(R Z2460 u44 44)⟩,⟨Z3376,Z6891,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3668,(R Z7074 u104 104),(R Z190 u100 100)⟩,⟨(R u27 Z954 27),Z4392,(R (R Z7796 u99 99) u128 128),(R u27 Z954 27)⟩,⟨(R (R (R u36 Z1843 36) u44 44) u52 52),Z5065,(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R (R u36 Z1843 36) u44 44) u52 52)⟩,⟨Z2760,Z6310,Z2760,Z2760⟩⟩,⟨⟨(R u74 Z499 74),Z3875,(R (R Z7330 u21 21) u85 85),(R u74 Z499 74)⟩,⟨Z1193,Z4546,Z1193,Z1193⟩,⟨(R u108 (R u74 Z2156 74) 108),Z5214,(R u108 (R u74 Z2156 74) 108),(R u108 (R u74 Z2156 74) 108)⟩,⟨(R u121 Z2939 121),(R Z6582 u99 99),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z695 u30 30),Z4080,(R Z7478 u128 128),(R Z695 u30 30)⟩,⟨(R u27 Z1374 27),(R Z4712 u56 56),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2374,(R Z5504 u56 56),Z2374,Z2374⟩,⟨(R Z3181 u30 30),Z6800,(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩,⟨⟨Z796,(R Z4240 u56 56),(R (R (R Z7607 u21 21) u85 85) u104 104),Z796⟩,⟨(R u94 Z1547 94),(R Z4858 u8 8),(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨Z2547,Z5990,Z2547,Z2547⟩,⟨Z3443,Z6932,Z3443,Z3443⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39848 ok39848)
